"""
Run `lake env lean AuditAxioms.lean` inside lean/ and verify programmatically that:
- all 18 audited declarations appear,
- every declaration depends ONLY on standard axioms subset of {propext, Quot.sound},
- zero Classical.choice, zero sorryAx, zero Lean.ofReduceBool, zero Lean.trustCompiler.
"""

import re
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
ALLOWED_AXIOMS = {"propext", "Quot.sound"}


def main() -> None:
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
            name = m_dep.group(1)
            axioms = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
            unexpected = axioms - ALLOWED_AXIOMS
            assert not unexpected, f"Unexpected axioms for {name}: {unexpected}"
            found.append((name, sorted(axioms)))
        elif m_none:
            found.append((m_none.group(1), []))
        else:
            raise AssertionError(f"Unexpected output from AuditAxioms.lean: {ln}")

    assert len(found) == 18, f"Expected 18 audited declarations, got {len(found)}"
    print(f"LEAN_AXIOM_AUDIT_PASS: {len(found)}/18 declarations subset of {sorted(ALLOWED_AXIOMS)}")


if __name__ == "__main__":
    main()
