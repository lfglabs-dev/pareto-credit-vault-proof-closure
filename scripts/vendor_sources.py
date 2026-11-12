#!/usr/bin/env python3
"""Materialize/check the three pinned Solidity roots and their import closure.

Reads immutable Git objects and integrity-checked package archives. Does not run
package lifecycle scripts, a compiler, or an EVM. --check requires no network.
"""
import argparse
import base64
import hashlib
import io
import json
import posixpath
import re
import subprocess
import tarfile
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ROOTS = [
    "contracts/IdleCDOCreditVault.sol",
    "contracts/IdleCDOEpochVariant.sol",
    "contracts/strategies/idle/IdleCreditVault.sol",
]
LOCAL_FILES = {
    "remappings.txt": (
        b"@openzeppelin/contracts/=packages/openzeppelin/contracts/\n"
        b"@openzeppelin/contracts-upgradeable/=packages/openzeppelin/contracts-upgradeable/\n"
    ),
}
PACKAGES = {
    "@openzeppelin/contracts": "4.9.6",
    "@openzeppelin/contracts-upgradeable": "4.9.6",
    "@uniswap/v2-periphery": "^1.1.0-beta.0",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def transport_path(source_unit):
    # The registered build transport permits portable alphanumeric path parts.
    # Solidity's original @scope import names are preserved via remappings.
    return "packages/" + source_unit[1:] if source_unit.startswith("@") else source_unit


def git(checkout, *args):
    return subprocess.check_output(["git", "-C", str(checkout), *args])


def validate_local_files(destination):
    for name, contents in LOCAL_FILES.items():
        path = destination / name
        assert not path.is_symlink(), f"Local configuration symlink: {path}"
        assert path.read_bytes() == contents, f"Local configuration drift: {path}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-checkout", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    lock = json.loads((ROOT / "audit/artifacts.lock.json").read_text())
    pin = next(p for p in lock["repositories"] if p["repository"] == "Idle-Labs/idle-tranches")
    manifest_path = ROOT / "reference/source-provenance.json"
    destination = ROOT / "reference/solidity"
    if args.check:
        manifest = json.loads(manifest_path.read_text())
        assert manifest["commit"] == pin["commit"]
        assert manifest["roots"] == ROOTS
        expected = {item["path"] for item in manifest["files"]}
        actual = {str(p.relative_to(destination)) for p in destination.rglob("*") if p.is_file()}
        assert not expected & LOCAL_FILES.keys(), "Local configuration must not claim upstream provenance"
        assert actual == expected | LOCAL_FILES.keys(), "Missing or unregistered source files"
        validate_local_files(destination)
        for item in manifest["files"]:
            path = destination / item["path"]
            assert not path.is_symlink(), f"Source symlink: {path}"
            assert digest(path.read_bytes()) == item["sha256"], f"Source drift: {path}"
        print(f"Checked {len(expected)} pinned source/license files and {len(LOCAL_FILES)} locally maintained configuration file; no compiler was run.")
        return
    if not args.source_checkout:
        parser.error("--source-checkout is required when materializing")
    checkout = args.source_checkout.resolve()
    commit = pin["commit"]
    yarn = git(checkout, "show", f"{commit}:yarn.lock").decode()
    archives = {}
    package_meta = []
    for package, requested in PACKAGES.items():
        key = f'"{package}@{requested}":'
        block = yarn.split(key + "\n", 1)[1].split("\n\n", 1)[0]
        url = re.search(r'  resolved "([^"]+)"', block)[1]
        integrity = re.search(r"  integrity (\S+)", block)[1]
        algorithm, encoded = integrity.split("-", 1)
        assert algorithm == "sha512"
        with urllib.request.urlopen(url.split("#")[0], timeout=60) as response:
            archive = response.read(16 * 1024 * 1024 + 1)
        assert len(archive) <= 16 * 1024 * 1024, "Package exceeds source bound"
        assert hashlib.sha512(archive).digest() == base64.b64decode(encoded), package
        if "#" in url:
            assert hashlib.sha1(archive).hexdigest() == url.split("#")[1], package
        files = {}
        with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as tar:
            for member in tar.getmembers():
                if not member.isfile():
                    continue
                assert member.name.startswith("package/")
                name = member.name.removeprefix("package/")
                assert not name.startswith("/") and ".." not in name.split("/")
                if name.endswith(".sol") or name in {"LICENSE", "LICENSE.md"}:
                    files[name] = tar.extractfile(member).read()
        archives[package] = files
        package_meta.append({"name": package, "requested": requested,
                             "resolved": url, "integrity": integrity,
                             "archive_sha256": digest(archive)})
    pending = list(ROOTS)
    sources = {}
    provenance = {}
    imports = {}
    while pending:
        path = pending.pop()
        if path in sources:
            continue
        if path.startswith("contracts/"):
            data = git(checkout, "show", f"{commit}:{path}")
            origin = {"git_blob": git(checkout, "rev-parse", f"{commit}:{path}").decode().strip()}
        else:
            package = "/".join(path.split("/")[:2])
            assert package in archives, f"Unpinned package: {package}"
            data = archives[package][path[len(package) + 1:]]
            origin = {"package": package}
        sources[path] = data
        provenance[path] = origin
        # The pinned closure uses ordinary string/from import declarations.
        declarations = re.findall(r'\bimport\s+[^;]*?[\'\"]([^\'\"]+)[\'\"]\s*;', data.decode())
        children = []
        for child in declarations:
            resolved = posixpath.normpath(posixpath.join(posixpath.dirname(path), child)) if child.startswith(".") else child
            assert not resolved.startswith(("/", "../")), resolved
            children.append(resolved)
        imports[path] = children
        pending.extend(children)
    for package, files in archives.items():
        for name in ("LICENSE", "LICENSE.md"):
            if name in files:
                path = package + "/" + name
                sources[path] = files[name]
                provenance[path] = {"package": package}
    if destination.exists():
        existing = {str(p.relative_to(destination)) for p in destination.rglob("*") if p.is_file()}
        assert existing <= {transport_path(p) for p in sources} | LOCAL_FILES.keys(), "Unregistered files would remain; inspect before regenerating"
        validate_local_files(destination)
    for path, data in sources.items():
        output = destination / transport_path(path)
        output.parent.mkdir(parents=True, exist_ok=True)
        assert not output.is_symlink()
        output.write_bytes(data)
    manifest = {"schema_version": 1, "repository": pin["repository"], "commit": commit,
                "roots": ROOTS, "yarn_lock_sha256": digest(yarn.encode()),
                "packages": package_meta, "imports": dict(sorted(imports.items())),
                "files": [{"path": transport_path(path), "source_unit": path,
                           "sha256": digest(data), **provenance[path]}
                          for path, data in sorted(sources.items())],
                "boundary": "Exact build import closure. Inclusion does not claim modeled behavior."}
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Materialized {len(sources)} source/license files from pinned Git and Yarn integrity records.")


if __name__ == "__main__":
    main()
