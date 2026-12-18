# Complete Resolution of the Epstein-Nguyen Conjecture on Graded Algebra Retracts of Monomial Quotient Rings

**Author:** Lluis Eriksson

This repository contains the complete manuscript, Pure-Init Lean 4.36.0 formalization, exact zero-float Python verification suite, 60-digit `mpmath` checks, adversarial `pytest` test suite, LaTeX-vs-certificate parity checker, and figure generation scripts resolving **Conjecture 6.1** (and **Remark 6.2**) of Neil Epstein and Hop D. Nguyen, *"Algebra retracts and Stanley-Reisner rings"*, *J. Pure Appl. Algebra* **218** (2014), no. 9, 1665-1682 (`arXiv:1301.3967`).

## Main Results

1. **Theorem 3.2 (Unconditional Resolution of Conjecture 6.1):** For every field $k$ (arbitrary characteristic), every $n \ge 1$, every monomial ideal $I \subseteq (S_+)^2$ in $S = k[x_1,\dots,x_n]$, and every $\mathbb{Z}$-graded algebra retract $\theta : A \hookrightarrow S/I$ with degree-$1$ retraction matrix $P = UV$ ($VU = I_m$), the Cauchy-Binet identity $\sum_{|W|=m}\det(P_{W,W}) = 1$ guarantees that the principal-minor locus $\mathcal{P}(P) = \{W \subseteq [n] : |W| = m,\; \det(P_{W,W}) \neq 0\}$ is nonempty, and **every** $W \in \mathcal{P}(P)$ is a base of $\theta$ yielding a $\mathbb{Z}$-graded isomorphism $S_W / I_W \xrightarrow{\sim} A$ and $\psi_W \in \operatorname{Aut}_{\mathrm{gr}}(S_W, I_W)$.
2. **Theorem 4.2 (Positive $\mathbb{Z}_{>0}$-Weighted Gradings):** Extends the theorem to arbitrary positive integer weights $\deg(x_i) = w_i \ge 1$ via degree-block Cauchy-Binet on $S_+/(S_+)^2$ and a positive-grading inverse-function lemma.
3. **Theorem 4.3 (Four Structural Extensions):** Extends the same mechanism to (i) noncommutative free monomial quotients $k\langle x_1,\dots,x_n\rangle/I$, (ii) exterior monomial quotients $\Lambda_k(x_1,\dots,x_n)/I$ (including $\operatorname{char} k = 2$), (iii) arbitrary commutative local base rings $(K,\mathfrak{m}_K)$ for monic monomial ideals and Noetherian local base rings for arbitrary $\mathbb{Z}^n$-graded ideals, and (iv) abstract homogeneous ideals satisfying $\pi_W(I) \subseteq I$ for some $W \in \mathcal{P}(P)$.
4. **Theorem 5.1 (Complete Sharpness):** Exhibits explicit witnesses showing strictness of $\emptyset \neq \mathcal{P}(P) \subsetneq \mathcal{B}_m(\theta) \subsetneq \mathcal{I}_m(\phi)$ and failure when dropping positive grading ($\mathbb{Z}_{\ge 0}$-graded / ungraded), base-ring locality ($\mathbb{Z}$ and $k \times k$), or coordinate compatibility ($I = ((x_1+x_2)^2)$).

## Verification Layers

| Layer | Location | Scope |
|---|---|---|
| Layer 1 (Exact zero-float Python) | `verify/verify_zero_float.py` | AST audit `(0, 0, 0)`; Suites A (12 Cauchy-Binet), B (8 commutative/weighted/local), C (2 noncommutative/exterior), D (6 sharpness) -> `certificates/retract_certificates.json` |
| Layer 2 (60-digit `mpmath`) | `verify/hp_check.py` | Independent 60-digit verification of all 12 characteristic-0 retract matrices (`HP_MAX_RESIDUAL: 0.0`) |
| Layer 3 (Adversarial `pytest`) | `tests/test_retracts.py` | 10 tests (`pytest -W error`) including 6 adversarial negative controls |
| Layer 4 (Pure-Init Lean 4.36.0) | `lean/` | 18 formally audited theorems (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, standard axioms subset of `{propext, Quot.sound}`, zero `Classical.choice`) |
| Layer 5 (LaTeX & Parity) | `paper/main.tex`, `verify/check_tex_parity.py` | Clean 15-page PDF (`0` warnings/overfull/underfull) with automated table-cell parity against certificates and `lean/AuditAxioms.lean` |

## Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v tests/
python verify/make_figures.py
python verify/check_tex_parity.py
(cd lean && lake build)
python verify/check_lean_axioms.py
sha256sum --check SHA256SUMS
```

## License

MIT License (see `LICENSE`).
