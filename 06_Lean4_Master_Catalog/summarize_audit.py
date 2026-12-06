r"""
Compute exact summary tables from audit_all_lean4_results.json plus our new PiPlusEDeliverables
package so LEAN4_AUDIT_AND_DELIVERY_CATALOG.md contains 100% verified, zero-drift numbers.
"""
import json
from pathlib import Path
from audit_all_lean4 import scan_lean_file

out_dir = Path(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\06_Lean4_Master_Catalog")
data = json.loads((out_dir / "audit_all_lean4_results.json").read_text(encoding="utf-8"))

# 1. Exact imported vs unimported breakdown for pi_plus_e_lean
pi_root_file = Path(r"E:\gemini\codex\pi_plus_e_lean\PiPlusE.lean")
imported_order = [
    ln.strip().split("import PiPlusE.")[1] + ".lean"
    for ln in pi_root_file.read_text(encoding="utf-8").splitlines()
    if ln.strip().startswith("import PiPlusE.")
]
imported_set = set(imported_order)
mod_by_name = {m["file"]: m for m in data["pi_plus_e_lean"]["modules"]}

imp_mods = [mod_by_name[name] for name in imported_order]
unimp_mods = [m for m in data["pi_plus_e_lean"]["modules"] if m["file"] not in imported_set]

print("=== PI_PLUS_E_LEAN IMPORTED (40) vs UNIMPORTED (2) ===")
print(
    f"Imported ({len(imp_mods)}): lines={sum(m['lines'] for m in imp_mods)}, "
    f"pub={sum(m['public_theorems'] for m in imp_mods)}, "
    f"priv={sum(m['private_theorems'] for m in imp_mods)}, "
    f"tot={sum(m['total_theorems'] for m in imp_mods)}"
)
print(
    f"Unimported ({len(unimp_mods)}): {[m['file'] for m in unimp_mods]}, "
    f"lines={sum(m['lines'] for m in unimp_mods)}, "
    f"pub={sum(m['public_theorems'] for m in unimp_mods)}, "
    f"tot={sum(m['total_theorems'] for m in unimp_mods)}"
)

# 2. Exact deepwater standalone breakdown by group
print("\n=== DEEPWATER STANDALONE BY GROUP ===")
groups = {}
for f in data["deepwater_standalone"]["files"]:
    g = f["group"]
    groups.setdefault(g, []).append(f)

for g, lst in groups.items():
    cc_files = [(x["file"], x["classical_choice_axioms"]) for x in lst if x["classical_choice_axioms"] > 0]
    print(
        f"{g:26s}: files={len(lst):2d} pass={sum(1 for x in lst if x['compile_exit']==0):2d} "
        f"lines={sum(x['lines'] for x in lst):5d} "
        f"pub={sum(x['public_theorems'] for x in lst):3d} "
        f"tot={sum(x['total_theorems'] for x in lst):3d} "
        f"printed_ax={sum(x['printed_axiom_lines'] for x in lst):3d} "
        f"cc_hits={sum(x['classical_choice_axioms'] for x in lst):2d} cc_files={cc_files}"
    )

# 3. Scan new PiPlusEDeliverables package
deliv_root = Path(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\06_Lean4_Standalone_Deliverables")
deliv_files = sorted(
    p for p in deliv_root.rglob("*.lean")
    if ".lake" not in p.parts
)
print("\n=== PIPLUSEDELIVERABLES (NEW) ===")
tot_l = tot_p = tot_pr = 0
for p in deliv_files:
    s = scan_lean_file(p)
    tot_l += s["lines"]
    tot_p += s["public_theorems"]
    tot_pr += s["private_theorems"]
    print(
        f"{str(p.relative_to(deliv_root)):48s}: lines={s['lines']:4d} "
        f"pub={s['public_theorems']:2d} priv={s['private_theorems']:2d} "
        f"tot={s['total_theorems']:2d} sorry={s['sorry_count']} "
        f"axiom={s['axiom_decl_count']} nd={s['native_decide_count']}"
    )
print(f"TOTAL PiPlusEDeliverables: {len(deliv_files)} files, {tot_l} lines, {tot_p} public / {tot_p+tot_pr} total user theorems")

# 4. Print imported 40 modules in exact PiPlusE.lean order
print("\n=== 40 IMPORTED MODULES OF PIPLUSE ===")
for idx, m in enumerate(imp_mods, 1):
    print(
        f"{idx:2d}. {m['file']:48s} lines={m['lines']:5d} pub={m['public_theorems']:3d} "
        f"tot={m['total_theorems']:3d} farkas_named={m['farkas_or_barrier_named_pub']:2d} "
        f"ind={m['induction_hits']:2d} dec={m['by_decide_hits']:3d}"
    )
