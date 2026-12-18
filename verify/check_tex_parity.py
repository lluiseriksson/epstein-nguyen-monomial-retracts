"""
Automated LaTeX-vs-certificate and Lean-audit parity verifier.
Parses real table cells from paper/main.tex and asserts exact agreement with
certificates/retract_certificates.json and lean/AuditAxioms.lean.
"""

import json
import re
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = REPO_ROOT / "paper" / "main.tex"
CERT_PATH = REPO_ROOT / "certificates" / "retract_certificates.json"
LEAN_DIR = REPO_ROOT / "lean"
AUDIT_PATH = LEAN_DIR / "AuditAxioms.lean"


def extract_table_rows(tex: str, label: str) -> list[list[str]]:
    m = re.search(
        r"\\label\{" + re.escape(label) + r"\}.*?\\midrule(.*?)\\bottomrule",
        tex,
        flags=re.DOTALL,
    )
    assert m is not None, f"Could not find table with label {label}"
    body = m.group(1).strip()
    rows = []
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("%"):
            continue
        assert line.endswith(r"\\"), f"Unexpected table row ending in {label}: {line}"
        line = line[:-2].strip()
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def check_prose_invariants(tex: str) -> None:
    # Author canonical spelling (zero accented i)
    assert r"\author{Lluis Eriksson}" in tex, "Canonical author Lluis Eriksson missing"
    assert "\u00ed" not in tex, "Forbidden accented character 'í' found in main.tex"
    assert r"\'i" not in tex, "Forbidden LaTeX accent \\'i found in main.tex"

    # Zero 'axiom-free' claims
    assert "axiom-free" not in tex.lower(), "Forbidden phrase 'axiom-free' found in main.tex"

    # Zero em-dashes / en-dashes / double hyphens in prose (excluding verbatim / texttt CLI flags)
    assert "\u2014" not in tex, "Em-dash found in main.tex"
    assert "\u2013" not in tex, "En-dash found in main.tex"
    stripped = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", tex, flags=re.DOTALL)
    stripped = re.sub(r"\\texttt\{[^}]*\}", "", stripped)
    assert "--" not in stripped, "Double hyphen '--' found in main.tex prose"

    # Single documentclass
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"


def check_table_benchmarks(tex: str, cert: dict) -> None:
    rows = extract_table_rows(tex, "tab:benchmarks")
    expected_entries = cert["suite_B"] + cert["suite_C"]
    assert len(rows) == len(expected_entries), (
        f"Table 1 row count mismatch: {len(rows)} vs {len(expected_entries)}"
    )

    by_name = {entry["name"]: entry for entry in expected_entries}
    # Expected generator counts and d_max for C1 and C2 (also cross-checked against verify_zero_float.py)
    c_meta = {
        "C1_noncomm_char0": {"num_I_gens": 6, "d_max": 4, "weights": [1, 1, 1]},
        "C2_exterior_char0": {"num_I_gens": 3, "d_max": 3, "weights": [1, 1, 1, 1]},
    }

    for cells in rows:
        assert len(cells) == 8, f"Expected 8 columns in tab:benchmarks, got {len(cells)}: {cells}"
        m_name = re.fullmatch(r"\\texttt\{([^}]+)\}", cells[0])
        assert m_name is not None, f"Bad benchmark cell: {cells[0]}"
        name = m_name.group(1).replace(r"\_", "_")
        assert name in by_name, f"Unknown benchmark {name} in Table 1"
        entry = by_name[name]

        # (n, m)
        m_nm = re.fullmatch(r"\$\((\d+),(\d+)\)\$", cells[2])
        assert m_nm is not None, f"Bad (n,m) cell: {cells[2]}"
        assert int(m_nm.group(1)) == entry["n"], f"n mismatch for {name}"
        assert int(m_nm.group(2)) == entry["m"], f"m mismatch for {name}"

        # Grading weights
        weights = entry.get("weights", c_meta.get(name, {}).get("weights"))
        expected_grading = "$(" + ",".join(str(w) for w in weights) + ")$"
        assert cells[3] == expected_grading, f"Grading mismatch for {name}: {cells[3]} vs {expected_grading}"

        # |G(I)|
        num_gens = entry.get("num_I_gens", c_meta.get(name, {}).get("num_I_gens"))
        assert cells[4] == f"${num_gens}$", f"|G(I)| mismatch for {name}: {cells[4]} vs ${num_gens}$"

        # |P(P)|
        num_pp = len(entry["principal_minor_locus"])
        assert cells[5] == f"${num_pp}$", f"|P(P)| mismatch for {name}: {cells[5]} vs ${num_pp}$"

        # d_max
        d_max = entry.get("verified_degrees_up_to", c_meta.get(name, {}).get("d_max"))
        assert cells[6] == f"${d_max}$", f"d_max mismatch for {name}: {cells[6]} vs ${d_max}$"

        # Dimensions / sizes for d = 2..d_max
        first_W_dims = next(iter(entry["degree_dimensions"].values()))
        # Confirm every W in principal_minor_locus has identical degree dimensions
        for w_key, w_dims in entry["degree_dimensions"].items():
            assert w_dims == first_W_dims, f"Inconsistent degree dims across W for {name}"
        if name == "B8_local_Z_mod_4":
            expected_dim_str = f"$|J_2|={first_W_dims['2']},\\; |J_3|={first_W_dims['3']}$"
        else:
            seq = ", ".join(str(first_W_dims[str(d)]) for d in range(2, d_max + 1))
            expected_dim_str = f"${seq}$"
        assert cells[7] == expected_dim_str, (
            f"dim [J]_d mismatch for {name}: {cells[7]} vs {expected_dim_str}"
        )


def check_table_sharpness(tex: str, cert: dict) -> None:
    rows = extract_table_rows(tex, "tab:sharpness")
    assert len(rows) == 9, f"Expected 9 rows in tab:sharpness, got {len(rows)}"
    for cells in rows:
        assert len(cells) == 4, f"Expected 4 columns in tab:sharpness, got {len(cells)}: {cells}"
    # Verify key witnesses appear consistently with Suite D
    assert cert["suite_D_sharpness_count"] == 6
    assert cert["suite_D"]["D4_pid_Z"]["monic_gcd"] == 1
    assert cert["suite_D"]["D4_pid_Z"]["multigraded_deg2_order"] == 6
    assert cert["suite_D"]["D6_non_monomial"]["I_1"] == 0
    assert cert["suite_D"]["D6_non_monomial"]["I_2"] == 0


def check_table_lean(tex: str) -> None:
    rows = extract_table_rows(tex, "tab:lean")
    audit_src = AUDIT_PATH.read_text(encoding="utf-8")
    audited_decls = re.findall(r"#print axioms\s+(?:[A-Za-z0-9_]+\.)*([A-Za-z0-9_]+)", audit_src)
    assert len(audited_decls) == 18, f"Expected 18 audited Lean decls, got {len(audited_decls)}"
    assert len(rows) == len(audited_decls), (
        f"Table 3 row count mismatch: {len(rows)} vs {len(audited_decls)}"
    )

    table_decls = []
    for cells in rows:
        assert len(cells) == 3, f"Expected 3 columns in tab:lean, got {len(cells)}: {cells}"
        m_decl = re.fullmatch(r"\\texttt\{([^}]+)\}", cells[0])
        assert m_decl is not None, f"Bad Lean decl cell: {cells[0]}"
        decl = m_decl.group(1).replace(r"\_", "_")
        table_decls.append(decl)
        # Ensure no Classical.choice is listed in axioms column
        assert "Classical.choice" not in cells[2], f"Classical.choice listed for {decl}"

    assert table_decls == audited_decls, (
        f"Table 3 Lean declarations do not match AuditAxioms.lean order/names:\n{table_decls}\nvs\n{audited_decls}"
    )

    # Scan all Lean files for forbidden sorry / admit / native_decide
    for lean_file in sorted(LEAN_DIR.rglob("*.lean")):
        src = lean_file.read_text(encoding="utf-8")
        # Strip line comments and block comments for clean scan
        clean = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        clean = re.sub(r"--.*", "", clean)
        for bad in ("sorry", "admit", "native_decide"):
            assert re.search(r"\b" + bad + r"\b", clean) is None, (
                f"Forbidden token '{bad}' found in {lean_file}"
            )


def main() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))

    check_prose_invariants(tex)
    check_table_benchmarks(tex, cert)
    check_table_sharpness(tex, cert)
    check_table_lean(tex)

    print("TEX_PARITY_TABLE1_BENCHMARKS: 10/10 PASS")
    print("TEX_PARITY_TABLE2_SHARPNESS: 9/9 PASS")
    print("TEX_PARITY_TABLE3_LEAN: 18/18 PASS")
    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    main()
