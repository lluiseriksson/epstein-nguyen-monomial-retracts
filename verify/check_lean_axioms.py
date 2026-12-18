"""
Run `lake env lean AuditAxioms.lean` inside lean/ and verify programmatically that:
- all 18 audited declarations appear in order,
- every declaration depends ONLY on standard axioms subset of {propext, Quot.sound},
- zero Classical.choice, zero sorryAx, zero Lean.ofReduceBool, zero Lean.trustCompiler,
- every per-row axiom set printed in Table 3 of paper/main.tex matches the exact Lean compiler output.
"""

import re
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
TEX_PATH = REPO_ROOT / "paper" / "main.tex"
ALLOWED_AXIOMS = {"propext", "Quot.sound"}


def run_lean_axiom_audit() -> list[tuple[str, list[str]]]:
    proc = subprocess.run(
        ["lake", "env", "lean", "AuditAxioms.lean"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        check=True,
    )
    out = proc.stdout + "\n" + proc.stderr
    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]

    found = []
    for ln in lines:
        m_dep = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", ln)
        m_none = re.fullmatch(r"'([^']+)' does not depend on any axioms", ln)
        if m_dep:
            name = m_dep.group(1).split(".")[-1]
            axioms = sorted({a.strip() for a in m_dep.group(2).split(",") if a.strip()})
            unexpected = set(axioms) - ALLOWED_AXIOMS
            assert not unexpected, f"Unexpected axioms for {name}: {unexpected}"
            found.append((name, axioms))
        elif m_none:
            name = m_none.group(1).split(".")[-1]
            found.append((name, []))
        else:
            raise AssertionError(f"Unexpected output from AuditAxioms.lean: {ln}")

    assert len(found) == 18, f"Expected 18 audited declarations, got {len(found)}"
    return found


def parse_table3_axioms(tex: str) -> list[tuple[str, list[str]]]:
    m = re.search(r"\\label\{tab:lean\}.*?\\midrule(.*?)\\bottomrule", tex, flags=re.DOTALL)
    assert m is not None, "Could not find tab:lean in paper/main.tex"
    rows = []
    for raw_line in m.group(1).strip().splitlines():
        line = raw_line.strip()
        if not line or line.startswith("%"):
            continue
        assert line.endswith(r"\\"), f"Bad row ending: {line}"
        cells = [c.strip() for c in line[:-2].strip().split("&")]
        assert len(cells) == 3, f"Expected 3 columns in tab:lean: {cells}"
        m_decl = re.fullmatch(r"\\texttt\{([^}]+)\}", cells[0])
        assert m_decl is not None, f"Bad decl cell: {cells[0]}"
        decl = m_decl.group(1).replace(r"\_", "_")
        ax_cell = cells[2]
        if ax_cell == r"$\emptyset$":
            axioms = []
        else:
            axioms = sorted(re.findall(r"\\texttt\{([^}]+)\}", ax_cell))
            assert axioms, f"Could not parse axioms from {ax_cell}"
        rows.append((decl, axioms))
    return rows


def main() -> None:
    compiler_rows = run_lean_axiom_audit()
    tex_rows = parse_table3_axioms(TEX_PATH.read_text(encoding="utf-8"))
    assert compiler_rows == tex_rows, (
        f"Exact per-row Table 3 axiom mismatch against Lean compiler!\n"
        f"Compiler: {compiler_rows}\nTable 3:  {tex_rows}"
    )
    print(f"LEAN_AXIOM_AUDIT_PASS: {len(compiler_rows)}/18 exact per-row match subset of {sorted(ALLOWED_AXIOMS)}")


if __name__ == "__main__":
    main()
