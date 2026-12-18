# Complete Resolution of the Epstein-Nguyen Conjecture on Graded Algebra Retracts of Monomial Quotient Rings

**Author:** Lluis Eriksson

This repository contains the complete manuscript, Pure-Init Lean 4.36.0 formalization, exact zero-float Python verification suite, 60-digit `mpmath` checks, adversarial `pytest` test suite, LaTeX-vs-certificate parity checker, live Lean axiom verifier, and deterministic figure generation scripts resolving **Conjecture 6.1** (and **Remark 6.2**) of Neil Epstein and Hop D. Nguyen, *"Algebra retracts and Stanley-Reisner rings"*, *J. Pure Appl. Algebra* **218** (2014), no. 9, 1665-1682 (`arXiv:1301.3967`).

## Main Results

1. **Theorem 3.2 (Unconditional Resolution of Conjecture 6.1):** For every field $k$ (arbitrary characteristic), every $n \ge 1$, every monomial ideal $I \subseteq (S_+)^2$ in $S = k[x_1,\dots,x_n]$, and every $\mathbb{Z}$-graded algebra retract $(\theta, \bar{\phi})$ of $S/I$ with degree-$1$ retraction matrix $P = UV$ ($VU = I_m$), the Cauchy-Binet identity $\sum_{|W|=m}\det(P_{W,W}) = 1$ guarantees that the principal-minor locus $\mathcal{P}(P) = \{W \subseteq [n] : |W| = m,\; \det(P_{W,W}) \neq 0\}$ is nonempty, and **every** $W \in \mathcal{P}(P)$ is a base of $(\theta, \bar{\phi})$ yielding a $\mathbb{Z}$-graded isomorphism $S_W / I_W \xrightarrow{\sim} A$ and $\psi_W \in \operatorname{Aut}_{\mathrm{gr}}(S_W, I_W)$.
2. **Theorem 4.3 (Positive $\mathbb{Z}_{>0}$-Weighted Gradings):** Extends the theorem to arbitrary positive integer weights $\deg(x_i) = w_i \ge 1$ via degree-block Cauchy-Binet on $S_+/(S_+)^2$ and a positive-grading inverse-function lemma.
3. **Theorem 4.4 (Four Structural Extensions):** Extends the same mechanism to (i) noncommutative free monomial quotients $k\langle x_1,\dots,x_n\rangle/I$, (ii) exterior monomial quotients $\Lambda_k(x_1,\dots,x_n)/I$ (including $\operatorname{char} k = 2$), (iii) arbitrary commutative local base rings $(K,\mathfrak{m}_K)$ (not necessarily Noetherian) for arbitrary $\mathbb{Z}^n$-graded ideals $I \subseteq (S_+)^2$ via Cayley-Hamilton, and (iv) abstract homogeneous ideals satisfying $\iota_W(\pi_W(I)) \subseteq I$ for some $W \in \mathcal{P}(P)$.
4. **Theorem 5.1 (Base Hierarchy and Obstructions):** Exhibits explicit witnesses showing simultaneous strictness of $\emptyset \neq \mathcal{P}(P) \subsetneq \mathcal{B}_m(\theta, \bar{\phi}) \subsetneq \mathcal{I}_m(\phi) \subsetneq \binom{[n]}{m}$ and obstructions when dropping positive grading ($\mathbb{Z}_{\ge 0}$-graded / ungraded), base-ring locality ($\mathbb{Z}$ and $k \times k$), or coordinate compatibility ($I = ((x_1+x_2)^2)$).

## Verification Components

| Component | Location | Scope |
|---|---|---|
| Exact zero-float Python | `verify/verify_zero_float.py` | AST audit `(0, 0, 0)`; Suites A (12 Cauchy-Binet), B (8 commutative/weighted/local), C (2 noncommutative/exterior over $\mathbb{Q}$), D (6 computed witness families D1-D6) -> `certificates/retract_certificates.json` |
| 60-digit `mpmath` | `verify/hp_check.py` | Independent 60-digit verification of all 12 characteristic-0 retract matrices across all 4 matrix checks (`HP_MAX_RESIDUAL: 0.0`) |
| Adversarial `pytest` | `tests/test_retracts.py` | 10 tests (`pytest -W error`, importing `verify_zero_float.py`) including 6 computational negative controls |
| Pure-Init Lean 4.36.0 | `lean/` | 18 audited declarations (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, standard axioms subset of `{propext, Quot.sound}`, zero `Classical.choice` across all 18 audited declarations; exact scope documented in Appendix A and Table 3) |
| LaTeX & Live Axiom Parity | `paper/main.tex`, `verify/check_tex_parity.py`, `verify/check_lean_axioms.py` | Clean PDF (`0` warnings/overfull/underfull) with automated parity checks for all 8 columns of Table 1, all 10 verdict rows of Table 2, and exact per-row live Lean compiler axioms in Table 3 |

## Reproduction (Matching CI)

```bash
sha256sum --check SHA256SUMS
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v tests/
python verify/make_figures.py
python verify/check_tex_parity.py
(cd lean && lake build)
python verify/check_lean_axioms.py
```

## License

MIT License (see `LICENSE`).
