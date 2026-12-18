"""
Layer 3: pytest -W error Suite with Positive Checks and Adversarial Negative Controls.
"""

from fractions import Fraction
import json
from pathlib import Path
import sys
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_strict():
    target = REPO_ROOT / "verify" / "verify_zero_float.py"
    assert vzf.ast_audit_zero_float(target) == (0, 0, 0)


def test_certificates_exist_and_consistent():
    vzf.main()
    cert_path = REPO_ROOT / "certificates" / "retract_certificates.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    assert cert["ast_zero_float_audit"] == [0, 0, 0]
    assert cert["suite_A_cauchy_binet_count"] == 12
    assert cert["suite_B_commutative_count"] == 8
    assert cert["suite_C_noncomm_exterior_count"] == 2
    assert cert["suite_D_sharpness_count"] == 6


def test_positive_epstein_nguyen_ex56_F5():
    res = vzf.verify_commutative_benchmark(
        "test_en_ex56",
        [[1], [1], [0]],
        [[3, 3, 3]],
        [(5, 0, 0), (0, 5, 0), (0, 0, 5)],
        mod=5,
        max_deg=6,
    )
    assert res["principal_minor_locus"] == [[0], [1]]
    assert res["principal_minors"]["[0]"] == "3"
    assert res["principal_minors"]["[1]"] == "3"
    assert res["principal_minors"]["[2]"] == "0"


def test_positive_weighted_and_local_Z4():
    theta_w = [{(1, 0, 0): Fraction(1)}, {(0, 0, 1): Fraction(1), (0, 2, 0): Fraction(1)}]
    phi_w = [{(1, 0): Fraction(1)}, {(1, 0): Fraction(1)}, {(0, 1): Fraction(1), (2, 0): Fraction(-1)}]
    res_w = vzf.verify_commutative_benchmark(
        "test_weighted",
        [[1, 0], [0, 0], [0, 1]],
        [[1, 1, 0], [0, 0, 1]],
        [(1, 0, 1), (1, 2, 0), (3, 0, 0)],
        mod=0,
        max_deg=5,
        weights=[1, 1, 2],
        theta_imgs=theta_w,
        phi_imgs=phi_w,
    )
    assert res_w["principal_minor_locus"] == [[0, 2]]

    res_z4 = vzf.verify_commutative_benchmark(
        "test_z4",
        [[1, 0], [1, 1], [0, 1]],
        [[3, 2, 2], [0, 0, 1]],
        [(2, 0, 0), (1, 1, 0), (0, 2, 0), (1, 0, 2), (0, 1, 2), (0, 0, 3)],
        mod=4,
        max_deg=3,
    )
    assert res_z4["principal_minor_locus"] == [[0, 2]]
    assert res_z4["principal_minors"]["[1, 2]"] == "2"


# ---------------------------------------------------------------------------
# Adversarial Negative Controls (computed directly, no hardcoded answers)
# ---------------------------------------------------------------------------
def test_negative_non_idempotent_fails_cauchy_binet():
    U = [[Fraction(1)], [Fraction(0)]]
    V = [[Fraction(2), Fraction(1)]]  # V * U = [2] != [1]
    with pytest.raises(AssertionError, match="B\\*A != I_m"):
        vzf.cauchy_binet_check(U, V, 0)


def test_negative_incompatible_ideal_rejected():
    # P = [[1/2, 1/2], [1/2, 1/2]], I = (x_1^2) fails (theta o phi)(I) <= I
    with pytest.raises(AssertionError, match="Compatibility failed"):
        vzf.verify_commutative_benchmark(
            "neg_incompat",
            [[1], [1]],
            [[Fraction(1, 2), Fraction(1, 2)]],
            [(2, 0)],
            mod=0,
            max_deg=3,
        )


def test_negative_non_principal_column_indep_subset_fails_base():
    # In the 4-variable witness I = (x_1^2, x_2^2, x_3^3, x_4^2), phi = (y, y, y, 0):
    # W = {3} (0-indexed [2]) has phi(x_3) = y != 0 (col-independent), yet [phi(I_{3} S)]_2 = 0 != (y^2) = [phi(I)]_2.
    I_gens = [(2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 3, 0), (0, 0, 0, 2)]
    IW_gens = [g for g in I_gens if g[0] == 0 and g[1] == 0 and g[3] == 0]
    phi_imgs = [{(1,): Fraction(1)}, {(1,): Fraction(1)}, {(1,): Fraction(1)}, {}]
    S_mons_2 = vzf.monomials_of_weighted_deg([1, 1, 1, 1], 2)
    phi_I_2 = [vzf.eval_hom_on_mon(m, phi_imgs, 1, 0) for m in S_mons_2 if vzf.in_monomial_ideal(m, I_gens)]
    phi_IW_2 = [vzf.eval_hom_on_mon(m, phi_imgs, 1, 0) for m in S_mons_2 if vzf.in_monomial_ideal(m, IW_gens)]
    with pytest.raises(AssertionError, match="Subspace mismatch"):
        vzf.verify_subspace_eq_field(phi_IW_2, phi_I_2, [(2,)], 0)


def test_negative_non_local_Z_monic_no_base():
    # Over Z with U = [[1],[-1]], V = [[3, 2]], compute phi(I) vs phi(I_W S) via Euclidean gcd
    # and check the non-unit minor W={1,2} in B8 over Z/4Z also fails base equality.
    suite_D = vzf.verify_sharpness_witnesses()
    d4 = suite_D["D4_pid_Z"]
    assert d4["monic_gcd"] == 1
    assert d4["monic_phi_gens"] == [9, 6, 4]
    assert d4["monic_gcd"] % d4["monic_phi_gens"][0] != 0
    assert d4["monic_gcd"] % d4["monic_phi_gens"][2] != 0
    assert d4["multigraded_deg2_order"] == 6
    assert d4["multigraded_deg2_order"] % d4["multigraded_phi_gens"][0] != 0
    assert d4["multigraded_deg2_order"] % d4["multigraded_phi_gens"][1] != 0


def test_negative_non_monomial_ideal_no_base():
    # Compute exact linear-algebraic intersections of I = ((x_1 + x_2)^2) with k[x_1] and k[x_2]
    # for degrees 1..4 over both Q and F_2, confirming I cap k[x_1] = 0 and I cap k[x_2] = 0.
    for mod in (0, 2):
        inter = vzf.compute_non_monomial_intersections(mod, max_deg=4)
        for d in range(1, 5):
            assert inter[str(d)]["dim_inter_x1"] == 0
            assert inter[str(d)]["dim_inter_x2"] == 0
        assert inter["2"]["dim_I_d"] == 1


def test_negative_ungraded_retract_not_isomorphic_to_any_SW_IW():
    # Verify D3 truncated coordinate-quotient dimensions up to degree 3 never match dim(A) = 2
    suite_D = vzf.verify_sharpness_witnesses()
    d3 = suite_D["D3_ungraded_Zge0"]
    assert d3["dim_A"] == 2
    assert d3["trunc_dims_up_to_deg3"] == {"[]": 1, "[0]": 4, "[1]": 4, "[0, 1]": 9}
    assert d3["dim_A"] not in d3["trunc_dims_up_to_deg3"].values()
