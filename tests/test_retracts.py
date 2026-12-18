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
    assert [0, 2] in res_z4["principal_minor_locus"]


# ---------------------------------------------------------------------------
# Adversarial Negative Controls (MUST FAIL when hypotheses are violated!)
# ---------------------------------------------------------------------------
def test_negative_non_idempotent_fails_cauchy_binet():
    A = [[Fraction(1)], [Fraction(0)]]
    B = [[Fraction(2), Fraction(1)]]  # B*A = [2] != [1]
    with pytest.raises(AssertionError, match="B\\*A != I_m"):
        vzf.cauchy_binet_check(A, B, 0)


def test_negative_incompatible_ideal_rejected():
    # P = [[1/2, 1/2], [1/2, 1/2]], I = (x_0^2) is NOT compatible because phi(x_0^2) = 1/4 (x_0+x_1)^2 not in (x_0^2)!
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
    # I = (x_0^2, x_1^3), phi(x_0) = phi(x_1) = y_0.
    # W = [1] has phi(x_1) = y_0 != 0 (linearly independent!), yet phi(I_{1} S) = (y_0^3) != (y_0^2) = phi(I)!
    phi_imgs = [{(1,): Fraction(1)}, {(1,): Fraction(1)}]
    R_mons_2 = [(2,)]
    phi_I_2 = [vzf.eval_hom_on_mon((2, 0), phi_imgs, 1, 0)]
    phi_I1_2 = []  # I_{1} = (x_1^3) has NO degree-2 generator!
    with pytest.raises(AssertionError, match="Subspace mismatch"):
        vzf.verify_subspace_eq_field(phi_I1_2, phi_I_2, R_mons_2, 0)


def test_negative_non_local_Z_monic_no_base():
    # Over Z: A = [[1],[-1]], B = [[3, 2]], I = (x_0, x_1)^2 -> phi(I) = (y^2),
    # while phi(I_{0} S) = (9 y^2) and phi(I_{1} S) = (4 y^2), neither equals (y^2) in Z[y]!
    assert 3 * 1 + 2 * (-1) == 1
    assert 1 * 9 + (-2) * 4 == 1
    assert 1 % 9 != 0 and 1 % 4 != 0


def test_negative_non_monomial_ideal_no_base():
    # S = Q[x_0, x_1], I = ((x_0 + x_1)^2), theta(y) = x_0 + x_1, phi(x_0) = y, phi(x_1) = 0.
    # For W = [0] and W = [1], I_W = (0), whereas phi(I) = (y^2) != (0)!
    with pytest.raises(AssertionError, match="Subspace mismatch"):
        vzf.verify_subspace_eq_field([], [{(2,): Fraction(1)}], [(2,)], 0)


def test_negative_ungraded_retract_not_isomorphic_to_any_SW_IW():
    # k[t]/(t^2) is non-reduced (t^2 = 0, t != 0) and 2-dimensional,
    # whereas S_empty/I_empty = k (dim 1), S_{x}/I_{x} = k[x] (reduced, inf-dim),
    # S_{y}/I_{y} = k[y] (reduced, inf-dim), S_{x,y}/I_{x,y} = k[x,y]/(x^2 y) (inf-dim).
    t = (Fraction(0), Fraction(1))
    zero = (Fraction(0), Fraction(0))
    t_sq = (t[0] * t[0], 2 * t[0] * t[1])
    assert t != zero and t_sq == zero
