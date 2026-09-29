#!/usr/bin/env python3
r"""Refresh audit/source-map.yaml (JSON) from the verity_contract sources.

For every Solidity function of the three in-scope contracts (plus the parents),
find the translated Lean function under ParetoCreditVault/Audit/Verity/Source/
by its `-- L<a>-<b>: \`name(...)\`` provenance comment and record:
  disposition TRANSLATED_UNPROVED, model = <Lean namespace>.<Contract>.<fn>,
  lean_file, lean_line.
Functions without a translation keep their previous disposition and get
`translation: NOT_TRANSLATED (<reason>)` when a reason is known.
Also records the physical storage layout (from out/*.json produced by
`forge build`) next to the Lean field declarations, including the logical
slots used for packed members.
"""
import json, os, re, sys, glob

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "ParetoCreditVault/Audit/Verity/Source")
SM = os.path.join(ROOT, "audit/source-map.yaml")

FILE_OF = {
    "contracts/IdleCDOCreditVault.sol": "Cdo/IdleCDOCreditVault.lean",
    "contracts/IdleCDOEpochVariant.sol": "Cdo/IdleCDOEpochVariant.lean",
    "contracts/strategies/idle/IdleCreditVault.sol": "Strategy/IdleCreditVault.lean",
    "contracts/IdleCDOStorage.sol": "Cdo/IdleCDOStorage.lean",
    "contracts/GuardedLaunchUpgradable.sol": "Cdo/GuardedLaunchUpgradable.lean",
    "contracts/IdleCDOTranche.sol": "Tokens/IdleCDOTranche.lean",
}
NOT_TRANSLATED = {
    "initialize": "initialization-only (assumption A1); deploys tranches, reads symbol()/decimals(), string params",
    "_additionalInit": "initialization-only (assumption A1)",
    "_deployTranche": "contract creation (new IdleCDOTranche) not modelable; initialization-only",
    "_concat": "string concatenation; initialization-only",
    "_allowUnlimitedSpend": "initialization-only (safeIncreaseAllowance in initialize)",
    "decimals": "uint8 narrowing cast unavailable in the DSL; not accounting-relevant",
    "getRewardTokens": "unused IIdleCDOStrategy stub returning address[]",
    "redeemRewards": "unused IIdleCDOStrategy stub with bytes calldata / uint256[]",
}

def lean_functions(path):
    """Map Solidity function name -> (lean line, provenance line range, lean fn name, contract)."""
    out = {}
    contract = None
    prov = None
    with open(path) as f:
        for i, line in enumerate(f, 1):
            m = re.match(r"verity_contract (\w+)", line)
            if m:
                contract = m.group(1)
            m = re.match(r"\s*-- L(\d+)(?:-(\d+))?: `(\w+)\(", line)
            if m:
                prov = (int(m.group(1)), int(m.group(2) or m.group(1)), m.group(3))
                continue
            m = re.match(r"\s*function (?:[\w()]+ )*?(\w+) \(", line)
            if m and contract:
                name = m.group(1)
                if prov and prov[2] == name:
                    out[name] = {"lean_line": i, "lines": [prov[0], prov[1]], "fn": name, "contract": contract}
                elif name not in out:
                    out.setdefault(name, {"lean_line": i, "lines": None, "fn": name, "contract": contract})
                prov = None
    return out

def main():
    sm = json.load(open(SM))
    ns = "ParetoCreditVault.Audit.Verity.Source"
    per_file = {}
    for sol, lean in FILE_OF.items():
        p = os.path.join(SRC, lean)
        if os.path.exists(p):
            per_file[sol] = (lean, lean_functions(p))
    counts = {}
    for entry in sm["functions"]:
        sol = entry["source"]; fn = entry["function"]
        entry.pop("translation", None)
        if sol in per_file:
            lean, fns = per_file[sol]
            sub = lean.split("/")[0]
            if fn in fns and fns[fn]["lines"] is not None:
                info = fns[fn]
                entry["disposition"] = "TRANSLATED_UNPROVED"
                entry["model"] = f"{ns}.{sub}.{info['contract']}.{fn}"
                entry["lean_file"] = f"ParetoCreditVault/Audit/Verity/Source/{lean}"
                entry["lean_line"] = info["lean_line"]
                entry["source_lines"] = info["lines"]
            elif fn in NOT_TRANSLATED:
                entry["translation"] = f"NOT_TRANSLATED ({NOT_TRANSLATED[fn]})"
            else:
                entry["translation"] = "NOT_TRANSLATED (no provenance comment found; check)"
        counts[entry["disposition"]] = counts.get(entry["disposition"], 0) + 1
    sm["status"] = ("OPEN; verity_contract source translation under ParetoCreditVault/Audit/Verity/Source/ "
                    "(TRANSLATED_UNPROVED = translated one-to-one, no property closed); independent predicates "
                    "remain declared/unproved; Gate-1 hand-written slice deleted, its 16 lemmas re-proved on the generated model (audit/briefs/closure-gate1-parity.md)")
    sm["translation_summary"] = counts
    # storage layout
    layouts = {}
    for name in ["IdleCDOEpochVariant", "IdleCreditVault", "IdleCDOTranche"]:
        p = os.path.join(ROOT, f"out/{name}.sol/{name}.json")
        if not os.path.exists(p):
            continue
        j = json.load(open(p))
        rows = []
        for v in j.get("storageLayout", {}).get("storage", []):
            slot = int(v["slot"]); off = int(v["offset"])
            logical = slot if off == 0 else 1000000 + slot * 1000 + off
            rows.append({"slot": slot, "offset": off, "label": v["label"], "type": v["type"],
                         "declared_in": v["contract"].split(":")[0], "lean_logical_slot": logical})
        layouts[name] = rows
    sm["storage_layout"] = {
        "compiler": "solc 0.8.10 (forge build, evm london, optimizer runs 1)",
        "logical_slot_rule": "members at byte offset o>0 of physical slot p are declared at logical slot 1000000+p*1000+o (Verity cannot pack bool/address members: verity#2417)",
        "contracts": layouts,
    }
    json.dump(sm, open(SM, "w"), indent=2)
    open(SM, "a").write("\n")
    print(json.dumps(counts, indent=1))

if __name__ == "__main__":
    main()
