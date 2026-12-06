r"""
Comprehensive Independent Audit Script for all existing Lean 4 codebases in the pi + e project:
  1. E:\gemini\codex\pi_plus_e_lean\ (40-module PiPlusE library)
  2. C:\Users\Administrator\Documents\Codex\2026-12-01\gemma-revision\ (S1 paper repo)
  3. E:\gemini\codex\pi_plus_e_deepwater\ (45 standalone Lean 4 files across 4 subdirectories)

Read-only with respect to all original repositories. Outputs a machine-readable JSON summary
and prints detailed tables.
"""

import concurrent.futures
import json
import os
import re
import subprocess
import time
from pathlib import Path

ELAN_BIN = Path(r"C:\Users\Administrator\.elan\bin")
LEAN_EXE = str(ELAN_BIN / "lean.exe")

ENV = os.environ.copy()
ENV["PATH"] = str(ELAN_BIN) + ";" + ENV.get("PATH", "")
ENV["ELAN_TOOLCHAIN"] = "lean-4.16.0"


def strip_lean_comments(src: str) -> str:
    """Remove Lean 4 nested block comments /- ... -/ and line comments -- ..."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0:
            if in_str:
                out.append(ch)
                if ch == "\\" and i + 1 < n:
                    out.append(nxt)
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
                continue
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
                continue
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
                continue
            out.append(ch)
            i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


DECL_RE = re.compile(
    r"^\s*((?:private\s+|protected\s+)?)(theorem|lemma)\s+([A-Za-z0-9_'.]+)",
    re.MULTILINE,
)
AXIOM_DECL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+([A-Za-z0-9_'.]+)", re.MULTILINE)
SORRY_RE = re.compile(r"\bsorry\b")
NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")
FARKAS_NAME_RE = re.compile(
    r"(farkas|lp\d|_lp_|wall|ceiling|barrier|lockout|obstruction|collapse|deficit|threshold|bracket|cert)",
    re.IGNORECASE,
)


def scan_lean_file(path: Path) -> dict:
    raw = path.read_text(encoding="utf-8", errors="replace")
    lines = raw.splitlines()
    code = strip_lean_comments(raw)

    pub_thms = []
    priv_thms = []
    for m in DECL_RE.finditer(code):
        vis, kind, name = m.group(1).strip(), m.group(2), m.group(3)
        if vis == "private":
            priv_thms.append(name)
        else:
            pub_thms.append(name)

    axioms = AXIOM_DECL_RE.findall(code)
    sorries = SORRY_RE.findall(code)
    native_decides = NATIVE_DECIDE_RE.findall(code)

    # Rough heuristic breakdown of public theorems: Farkas/LP/wall/cert vs other
    farkas_like = [t for t in pub_thms if FARKAS_NAME_RE.search(t)]
    decide_proofs = len(re.findall(r"\bby\s+decide\b", code))
    omega_proofs = len(re.findall(r"\bomega\b", code))
    induction_proofs = len(re.findall(r"\binduction\b|\bstrongRecOn\b", code))

    return {
        "file": path.name,
        "path": str(path),
        "lines": len(lines),
        "public_theorems": len(pub_thms),
        "private_theorems": len(priv_thms),
        "total_theorems": len(pub_thms) + len(priv_thms),
        "public_theorem_names": pub_thms,
        "sorry_count": len(sorries),
        "axiom_decl_count": len(axioms),
        "native_decide_count": len(native_decides),
        "farkas_or_barrier_named_pub": len(farkas_like),
        "by_decide_hits": decide_proofs,
        "omega_hits": omega_proofs,
        "induction_hits": induction_proofs,
    }


def compile_standalone_lean(path: Path) -> dict:
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [LEAN_EXE, str(path)],
            capture_output=True,
            text=True,
            env=ENV,
            timeout=180,
        )
        dt = time.perf_counter() - t0
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        err_lines = [ln for ln in combined.splitlines() if "error:" in ln]
        warn_lines = [ln for ln in combined.splitlines() if "warning:" in ln]
        axiom_lines = [
            ln for ln in combined.splitlines()
            if "depends on axioms:" in ln or "does not depend on any axioms" in ln
        ]
        forb_nonstd = [
            ln for ln in axiom_lines
            if any(tok in ln for tok in ("sorryAx", "ofReduceBool", "trustCompiler"))
        ]
        cc_lines = [ln for ln in axiom_lines if "Classical.choice" in ln]
        return {
            "file": path.name,
            "exit_code": proc.returncode,
            "elapsed_s": round(dt, 2),
            "error_count": len(err_lines),
            "warning_count": len(warn_lines),
            "printed_axiom_lines": len(axiom_lines),
            "forbidden_nonstd_axioms": len(forb_nonstd),
            "classical_choice_axioms": len(cc_lines),
            "sample_errors": err_lines[:5],
            "sample_warnings": warn_lines[:5],
        }
    except subprocess.TimeoutExpired:
        return {
            "file": path.name,
            "exit_code": -1,
            "elapsed_s": 180.0,
            "error_count": 1,
            "warning_count": 0,
            "printed_axiom_lines": 0,
            "forbidden_nonstd_axioms": 0,
            "classical_choice_axioms": 0,
            "sample_errors": ["TIMEOUT after 180s"],
            "sample_warnings": [],
        }


def main():
    report = {}

    # 1. Scan pi_plus_e_lean
    pi_root = Path(r"E:\gemini\codex\pi_plus_e_lean")
    pi_files = sorted((pi_root / "PiPlusE").glob("*.lean"))
    pi_modules = [scan_lean_file(p) for p in pi_files if p.name != "VerifyAxioms.lean"]
    pi_verify = scan_lean_file(pi_root / "PiPlusE" / "VerifyAxioms.lean")
    report["pi_plus_e_lean"] = {
        "module_count": len(pi_modules),
        "total_lines": sum(m["lines"] for m in pi_modules),
        "total_public_theorems": sum(m["public_theorems"] for m in pi_modules),
        "total_private_theorems": sum(m["private_theorems"] for m in pi_modules),
        "total_theorems": sum(m["total_theorems"] for m in pi_modules),
        "total_sorry": sum(m["sorry_count"] for m in pi_modules),
        "total_axiom_decls": sum(m["axiom_decl_count"] for m in pi_modules),
        "total_native_decide": sum(m["native_decide_count"] for m in pi_modules),
        "verify_axioms_lines": pi_verify["lines"],
        "modules": [
            {k: v for k, v in m.items() if k != "public_theorem_names"}
            for m in pi_modules
        ],
    }

    # 2. Scan gemma-revision
    gemma_root = Path(r"C:\Users\Administrator\Documents\Codex\2026-12-01\gemma-revision")
    gemma_files = sorted(
        p for p in gemma_root.rglob("*.lean")
        if ".lake" not in p.parts
    )
    gemma_scans = [scan_lean_file(p) for p in gemma_files]
    report["gemma_revision"] = {
        "file_count": len(gemma_scans),
        "total_lines": sum(m["lines"] for m in gemma_scans),
        "total_public_theorems": sum(m["public_theorems"] for m in gemma_scans),
        "total_private_theorems": sum(m["private_theorems"] for m in gemma_scans),
        "total_theorems": sum(m["total_theorems"] for m in gemma_scans),
        "total_sorry": sum(m["sorry_count"] for m in gemma_scans),
        "total_axiom_decls": sum(m["axiom_decl_count"] for m in gemma_scans),
        "total_native_decide": sum(m["native_decide_count"] for m in gemma_scans),
        "files": [
            {
                "relpath": str(Path(m["path"]).relative_to(gemma_root)),
                **{k: v for k, v in m.items() if k not in ("public_theorem_names", "path")},
            }
            for m in gemma_scans
        ],
    }

    # 3. Scan and compile-verify all 45 deepwater standalone files
    dw_dirs = [
        ("route1_work", Path(r"E:\gemini\codex\pi_plus_e_deepwater\route1_work")),
        ("route1_dirA_work", Path(r"E:\gemini\codex\pi_plus_e_deepwater\route1_dirA_work")),
        ("route1_dirB_work", Path(r"E:\gemini\codex\pi_plus_e_deepwater\route1_dirB_work")),
        ("route1_cdt_holonomy_work", Path(r"E:\gemini\codex\pi_plus_e_deepwater\route1_cdt_holonomy_work")),
    ]
    dw_all_paths = []
    for group_name, d in dw_dirs:
        for p in sorted(d.glob("*.lean")):
            dw_all_paths.append((group_name, p))

    print(f"Scanning & compile-verifying {len(dw_all_paths)} deepwater standalone Lean files...", flush=True)
    dw_scans = {}
    for group_name, p in dw_all_paths:
        s = scan_lean_file(p)
        s["group"] = group_name
        dw_scans[str(p)] = s

    compile_results = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
        fut_map = {ex.submit(compile_standalone_lean, p): (g, p) for g, p in dw_all_paths}
        for fut in concurrent.futures.as_completed(fut_map):
            g, p = fut_map[fut]
            res = fut.result()
            compile_results[str(p)] = res
            status = "PASS" if res["exit_code"] == 0 else f"FAIL({res['exit_code']})"
            print(
                f"  [{g}] {p.name:28s} -> {status:8s} ({res['elapsed_s']:5.2f}s) "
                f"thms={dw_scans[str(p)]['total_theorems']:3d} "
                f"warn={res['warning_count']} err={res['error_count']} "
                f"forb={res['forbidden_nonstd_axioms']} cc={res['classical_choice_axioms']}",
                flush=True,
            )

    dw_entries = []
    for g, p in dw_all_paths:
        sc = dw_scans[str(p)]
        cr = compile_results[str(p)]
        dw_entries.append({
            "group": g,
            "file": p.name,
            "lines": sc["lines"],
            "public_theorems": sc["public_theorems"],
            "private_theorems": sc["private_theorems"],
            "total_theorems": sc["total_theorems"],
            "sorry_count": sc["sorry_count"],
            "axiom_decl_count": sc["axiom_decl_count"],
            "native_decide_count": sc["native_decide_count"],
            "compile_exit": cr["exit_code"],
            "elapsed_s": cr["elapsed_s"],
            "error_count": cr["error_count"],
            "warning_count": cr["warning_count"],
            "printed_axiom_lines": cr["printed_axiom_lines"],
            "forbidden_nonstd_axioms": cr["forbidden_nonstd_axioms"],
            "classical_choice_axioms": cr["classical_choice_axioms"],
            "sample_errors": cr["sample_errors"],
            "sample_warnings": cr["sample_warnings"],
        })

    report["deepwater_standalone"] = {
        "file_count": len(dw_entries),
        "compile_pass_count": sum(1 for e in dw_entries if e["compile_exit"] == 0),
        "compile_fail_count": sum(1 for e in dw_entries if e["compile_exit"] != 0),
        "zero_warning_count": sum(1 for e in dw_entries if e["compile_exit"] == 0 and e["warning_count"] == 0),
        "total_lines": sum(e["lines"] for e in dw_entries),
        "total_public_theorems": sum(e["public_theorems"] for e in dw_entries),
        "total_private_theorems": sum(e["private_theorems"] for e in dw_entries),
        "total_theorems": sum(e["total_theorems"] for e in dw_entries),
        "total_sorry": sum(e["sorry_count"] for e in dw_entries),
        "total_axiom_decls": sum(e["axiom_decl_count"] for e in dw_entries),
        "total_native_decide": sum(e["native_decide_count"] for e in dw_entries),
        "files": dw_entries,
    }

    out_json = Path(__file__).parent / "audit_all_lean4_results.json"
    out_json.write_text(json.dumps(report, indent=2), encoding="utf-8")

    print("\n=== SUMMARY ===")
    print(
        f"pi_plus_e_lean: {report['pi_plus_e_lean']['module_count']} modules, "
        f"{report['pi_plus_e_lean']['total_lines']} lines, "
        f"{report['pi_plus_e_lean']['total_public_theorems']} public / "
        f"{report['pi_plus_e_lean']['total_theorems']} total thms, "
        f"sorry={report['pi_plus_e_lean']['total_sorry']}, "
        f"axiom={report['pi_plus_e_lean']['total_axiom_decls']}, "
        f"native_decide={report['pi_plus_e_lean']['total_native_decide']}"
    )
    print(
        f"gemma-revision: {report['gemma_revision']['file_count']} files, "
        f"{report['gemma_revision']['total_lines']} lines, "
        f"{report['gemma_revision']['total_public_theorems']} public / "
        f"{report['gemma_revision']['total_theorems']} total thms, "
        f"sorry={report['gemma_revision']['total_sorry']}, "
        f"axiom={report['gemma_revision']['total_axiom_decls']}, "
        f"native_decide={report['gemma_revision']['total_native_decide']}"
    )
    dw = report["deepwater_standalone"]
    print(
        f"deepwater_standalone: {dw['compile_pass_count']}/{dw['file_count']} compiled PASS "
        f"({dw['zero_warning_count']} zero-warning), "
        f"{dw['total_lines']} lines, "
        f"{dw['total_public_theorems']} public / {dw['total_theorems']} total thms, "
        f"sorry={dw['total_sorry']}, axiom={dw['total_axiom_decls']}, native_decide={dw['total_native_decide']}"
    )
    print(f"Saved full JSON report to: {out_json}")


if __name__ == "__main__":
    main()
