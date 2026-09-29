#!/usr/bin/env python3
"""Add `allow_post_interaction_writes` where Verity's fail-closed CEI validator
(`Compiler/CompilationModel/Validation.lean`, `stmtListCEIViolation`) would
reject a faithful translation (gap G22, audit/VERITY-GAPS.md).

Verity treats every internal helper call (statement or `let x ← helper`) as a
possible interaction AND as a possible storage write, so any function in which
a helper call, interface call, `tryExternalCall`, `tryCall (selfCall ..)` or an
inlined modifier (`with m`) precedes a later storage write, helper call or external call fails
`#check_contract` unless the function carries the opt-out.  This script applies
the same (over-approximate) rule textually and inserts the flag; it never
changes bodies.  Usage: annotate_cei_optout.py [--dry-run]
"""
import os, re, sys, glob

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "ParetoCreditVault/Audit/Verity/Source")
FILES = sorted(glob.glob(os.path.join(SRC, "*/*.lean")))
HEADER = re.compile(r"^  function (?P<flags>(?:[a-z_]+(?:\([^)]*\))? )*)(?P<name>[A-Za-z_][A-Za-z0-9_]*) *\(")
WRITE = re.compile(r"^\s*(setStorage|setStorageAddr|setMapping2?|setMappingN|setStructMember2?|setPackedStorage)\b")
BIND = re.compile(r"^\s*let (?:mut )?(?:\(?[A-Za-z_][A-Za-z0-9_, ]*\)?) ← (?P<callee>[A-Za-z_][A-Za-z0-9_.]*)(?P<rest>.*)$")
STMT = re.compile(r"^\s*(?P<callee>[A-Za-z_][A-Za-z0-9_.]*)(?P<rest>(?:\(| .*|$))")
EXT = re.compile(r"tryExternalCall|tryCall \(selfCall|callExternal")

def all_function_names():
    names = set()
    for f in FILES:
        for line in open(f):
            m = HEADER.match(line)
            if m:
                names.add(m.group("name"))
    return names

def classify(line, fnames):
    """-> 'write' | 'call' | 'ext' | None (calls are also interaction barriers)."""
    if WRITE.match(line):
        return "write"
    if EXT.search(line):
        return "ext"
    m = BIND.match(line) or STMT.match(line)
    if m:
        callee = m.group("callee")
        if "." in callee and not callee.startswith("_root_"):
            head = callee.split(".")[0]
            if head.startswith("_") or head[0].islower():
                return "ext"          # `_s.method ..` typed interface call
        if callee in fnames:
            return "call"
    return None

def needs_optout(body, fnames, has_modifier):
    seen = has_modifier
    for line in body:
        k = classify(line, fnames)
        if k is None:
            continue
        # An interface/external call after a barrier is also rejected (build 4:
        # `transferToken`: `_checkOnlyOwner` then `_token.transfer` + `require`).
        if seen and k in ("write", "call", "ext"):
            return True
        if k in ("call", "ext"):
            seen = True
    return False

def process(path, fnames, dry):
    lines = open(path).read().split("\n")
    out, i, changed = [], 0, []
    while i < len(lines):
        line = lines[i]
        m = HEADER.match(line)
        if not m:
            out.append(line); i += 1; continue
        # header may span several lines until `:= do`
        hdr = [line]; j = i
        while ":= do" not in lines[j] and j + 1 < len(lines):
            j += 1; hdr.append(lines[j])
        flags = m.group("flags").split()
        body = []
        k = j + 1
        while k < len(lines) and (lines[k].startswith("    ") or lines[k].strip() == ""):
            body.append(lines[k]); k += 1
        header_text = " ".join(hdr)
        is_view = "view" in flags or "pure" in flags
        has_modifier = " with " in header_text
        if (not is_view and "allow_post_interaction_writes" not in flags
                and needs_optout(body, fnames, has_modifier)):
            hdr[0] = hdr[0].replace("  function ", "  function allow_post_interaction_writes ", 1)
            changed.append(m.group("name"))
        out.extend(hdr); out.extend(body)
        i = k
    if changed and not dry:
        open(path, "w").write("\n".join(out))
    return changed

def main():
    dry = "--dry-run" in sys.argv
    fnames = all_function_names()
    total = 0
    for f in FILES:
        ch = process(f, fnames, dry)
        total += len(ch)
        if ch:
            print(f"{os.path.relpath(f, ROOT)}: {len(ch)} -> {', '.join(ch)}")
    print(f"{'would annotate' if dry else 'annotated'} {total} functions")

if __name__ == "__main__":
    main()
