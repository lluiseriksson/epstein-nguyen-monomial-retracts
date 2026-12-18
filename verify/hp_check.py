"""
Layer 2: 60-Digit High-Precision (mpmath, dps=60) Verification.

Independently checks all 12 characteristic-0 retract matrices across Suites A-D in 60-digit mpmath:
  - ||V U - I_m||_F < 1e-55
  - ||P^2 - P||_F < 1e-55
  - |det(P_{W,W}) - det(U_{W,*}) det(V_{*,W})| < 1e-55 for all W of size m
  - |sum_{|W|=m} det(P_{W,W}) - 1| < 1e-55
Reports the maximum residual across ALL four checks and prints HP_ALL_PASS on success.
"""

import itertools
import json
from pathlib import Path
from mpmath import mp

mp.dps = 60
TOL = mp.mpf("1e-55")


def mp_mat(M):
    return mp.matrix([[mp.mpf(x) for x in row] for row in M])


def frob_norm(M):
    s = mp.mpf(0)
    for i in range(M.rows):
        for j in range(M.cols):
            s += M[i, j] ** 2
    return mp.sqrt(s)


def mp_det(M):
    m = M.rows
    if m == 0:
        return mp.mpf(1)
    total = mp.mpf(0)
    for perm in itertools.permutations(range(m)):
        invs = sum(1 for i in range(m) for j in range(i + 1, m) if perm[i] > perm[j])
        prod = mp.mpf(1)
        for i in range(m):
            prod *= M[i, perm[i]]
        total += (-prod if invs % 2 == 1 else prod)
    return total


def check_cb_hp(name, U_raw, V_raw):
    U = mp_mat(U_raw)
    V = mp_mat(V_raw)
    m, n = V.rows, U.rows
    VU = V * U
    err_VU = frob_norm(VU - mp.eye(m))
    assert err_VU < TOL, f"{name}: ||VU - I|| = {err_VU}"
    P = U * V
    err_P = frob_norm(P * P - P)
    assert err_P < TOL, f"{name}: ||P^2 - P|| = {err_P}"

    s = mp.mpf(0)
    nz = 0
    max_factor_err = mp.mpf(0)
    for W in itertools.combinations(range(n), m):
        VW = mp.matrix([[V[i, w] for w in W] for i in range(m)])
        UW = mp.matrix([[U[w, j] for j in range(m)] for w in W])
        PW = mp.matrix([[P[wi, wj] for wj in W] for wi in W])
        dV = mp_det(VW)
        dU = mp_det(UW)
        dP = mp_det(PW)
        ferr = abs(dP - dU * dV)
        assert ferr < TOL, f"{name} W={W}: det factor mismatch {ferr}"
        max_factor_err = max(max_factor_err, ferr)
        s += dP
        if abs(dP) > mp.mpf("1e-30"):
            nz += 1
    err_cb = abs(s - mp.mpf(1))
    assert err_cb < TOL, f"{name}: Cauchy-Binet err = {err_cb}"
    assert nz >= 1, f"{name}: no nonzero principal minor"
    return err_VU, err_P, max_factor_err, err_cb, nz


def main():
    char0_cases = [
        ("A1_n2m1_Q", [[1], [1]], [[mp.mpf(1) / 2, mp.mpf(1) / 2]]),
        ("A3_n3m2_Q", [[1, 0], [1, 1], [0, 1]], [[1, 0, 0], [0, 0, 1]]),
        ("A5_n4m2_Q_dense", [[1, 0], [0, 1], [1, 1], [1, -1]],
         [[mp.mpf(1) / 3, 0, mp.mpf(1) / 3, mp.mpf(1) / 3],
          [0, mp.mpf(1) / 3, mp.mpf(1) / 3, mp.mpf(-1) / 3]]),
        ("A8_n4m3_Q", [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0]],
         [[mp.mpf(1) / 2, mp.mpf(-1) / 2, 0, mp.mpf(1) / 2],
          [mp.mpf(-1) / 2, mp.mpf(1) / 2, 0, mp.mpf(1) / 2],
          [0, 0, 1, 0]]),
        ("B1_non_sqfree_char0", [[1, 0], [0, 1], [1, 0]],
         [[mp.mpf(1) / 2, 0, mp.mpf(1) / 2], [0, 1, 0]]),
        ("B2_mixed_deg_char0", [[1, 0], [1, 0], [0, 1], [0, 1]],
         [[mp.mpf(1) / 3, mp.mpf(2) / 3, 0, 0], [0, 0, mp.mpf(1) / 2, mp.mpf(1) / 2]]),
        ("B7_weighted_pos_char0", [[1, 0], [0, 0], [0, 1]], [[1, 1, 0], [0, 0, 1]]),
        ("C1_noncomm_char0", [[1, 0], [0, 1], [1, 0]],
         [[mp.mpf(1) / 2, 0, mp.mpf(1) / 2], [0, 1, 0]]),
        ("C2_exterior_char0", [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0]],
         [[mp.mpf(1) / 2, mp.mpf(-1) / 2, 0, mp.mpf(1) / 2],
          [mp.mpf(-1) / 2, mp.mpf(1) / 2, 0, mp.mpf(1) / 2],
          [0, 0, 1, 0]]),
        ("D1_simultaneous_strictness", [[1], [0], [0], [0]], [[1, 1, 1, 0]]),
        ("D4_pid_Z", [[1], [-1]], [[3, 2]]),
        ("D6_non_monomial_Q", [[1], [1]], [[1, 0]]),
    ]

    max_err = mp.mpf(0)
    for name, U_r, V_r in char0_cases:
        e1, e2, e3, e4, _ = check_cb_hp(name, U_r, V_r)
        max_err = max(max_err, e1, e2, e3, e4)

    cert_path = Path(__file__).resolve().parent.parent / "certificates" / "retract_certificates.json"
    if cert_path.exists():
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        a5 = [x for x in cert["suite_A"] if x["name"] == "A5_n4m2_Q_dense"][0]
        s_cert = mp.mpf(0)
        for v in a5["minors"].values():
            if "/" in v:
                num, den = v.split("/")
                s_cert += mp.mpf(int(num)) / mp.mpf(int(den))
            else:
                s_cert += mp.mpf(int(v))
        assert abs(s_cert - 1) < TOL

    print(f"HP_CASES_VERIFIED: {len(char0_cases)}/{len(char0_cases)} (dps={mp.dps})")
    print(f"HP_MAX_RESIDUAL: {mp.nstr(max_err, 6)}")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
