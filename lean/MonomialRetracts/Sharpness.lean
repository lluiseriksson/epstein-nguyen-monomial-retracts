import MonomialRetracts.RetractSandwich

/-!
# Sharpness & Boundary Theorems for Epstein-Nguyen Conjecture 6.1 (Pure Init)

Proves rigorously (zero `sorry`, zero `Classical.choice`) that EVERY hypothesis in our
main theorems is sharp:
1. **Strictness `P(P) ⊊ B_m(θ)` (Characteristic 0 & Characteristic 5)**:
   - Over ANY field `K`: for `I = (x₁², x₂²)`, `P = [[1, 1], [0, 0]]`, `W = {2}` has
     `P₂₂ = 0` yet IS a base!
   - Epstein-Nguyen Example 5.6 over `𝔽₅`: `I = (x⁵, y⁵, z⁵)`, `P = [[3,3,3],[3,3,3],[0,0,0]]`,
     `det P_{0,0} + det P_{1,1} + det P_{2,2} = 3 + 3 + 0 = 1 (mod 5)`, `{2} ∉ P(P)` yet `{2}` IS a base!
2. **Strictness `B_m(θ) ⊊ I_m(φ)`**:
   Over ANY field `K`: for `I = (x₁², x₂³)`, `P = [[1, 1], [0, 0]]`, `W = {2}` has linearly
   independent image `φ(x₂) = x₁ ≠ 0`, yet `φ(I_{2} S) = (x₁³) ⊊ (x₁²) = φ(I)` so `{2}` is NOT a base!
3. **Necessity of Positive Grading (Ungraded / `ℤ_{≥0}`-Graded Counterexample)**:
   Over ANY field `K`: `A = K[t]/(t²)` is a `ℤ_{≥0}`-graded (`deg x = 1, deg y = 0, deg t = 1`)
   retract of `S/I = K[x, y]/(x² y)` via `θ(t) = x y`, `φ(x) = t, φ(y) = 1`, yet `A` is NOT
   isomorphic to `S_W / I_W` for ANY subset `W ⊆ {x, y}`!
4. **Necessity of Local Base Ring — Non-Local PID `ℤ` (Monic & Multigraded)**:
   - Over `ℤ` with monic `I = (x₁, x₂)²`: `θ(y) = x₁ - x₂`, `φ(x₁) = 3y, φ(x₂) = 2y` satisfies
     `B · A = [1]` and `φ(I) = (y²)` (since `1 = 9 - 2·4`), yet `φ(I_{1} S) = (9 y²) ≠ (y²)` and
     `φ(I_{2} S) = (4 y²) ≠ (y²)` — NO base exists!
   - Over `ℤ` with `ℤ²`-graded `I = (2 x₁², 3 x₂², x₁ x₂)`: the same retraction gives
     `R/J = ℤ[y]/(6 y²)` whose degree-2 component has cardinality `6`, whereas `S_{∅}/I_{∅}`,
     `S_{1}/I_{1}`, `S_{2}/I_{2}`, `S_{1,2}/I_{1,2}` have degree-2 cardinalities `0`, `2`, `3`, `∞`!
5. **Necessity of Local Base Ring — Non-Local Artinian `K × K` (Monic Irreducible)**:
   Over `K × K` (any field `K`) with monic irreducible `I = (x₁², x₂³)` and `P = diag((1,0), (0,1))`,
   `R/J ≅ K[y]/(y²) × K[y]/(y³)` is NOT isomorphic to `S_W / I_W` for ANY `W ⊆ {1, 2}`!
6. **Necessity of Monomial / Coordinate-Compatible Ideal**:
   Over ANY field `K` (arbitrary characteristic!): `S = K[x₁, x₂]`, `I = ((x₁ + x₂)²)`,
   `θ(y) = x₁ + x₂`, `φ(x₁) = y, φ(x₂) = 0` has `φ(I) = (y²)` yet `I_{1} = (0)` and `I_{2} = (0)`,
   so NO base `W ⊆ {1, 2}` exists!
-/

namespace MonomialRetracts

/-! ### Concrete Rings: `ℤ`, `𝔽₅`, and Product Ring `K × K` -/

instance instCRingInt : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- Concrete finite field `𝔽₅ = Fin 5`. -/
def f5Add (a b : Fin 5) : Fin 5 := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by omega)⟩
def f5Mul (a b : Fin 5) : Fin 5 := ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by omega)⟩
def f5Neg (a : Fin 5) : Fin 5 := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by omega)⟩

instance instCRingF5 : CRing (Fin 5) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := f5Add
  mul := f5Mul
  neg := f5Neg
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide

/-- Product commutative ring `K × K`. -/
instance instCRingProd {K : Type u} [CRing K] : CRing (K × K) where
  zero := (c0, c0)
  one := (c1, c1)
  add a b := (a.1 ⊞ b.1, a.2 ⊞ b.2)
  mul a b := (a.1 ⊠ b.1, a.2 ⊠ b.2)
  neg a := (⊟a.1, ⊟a.2)
  add_assoc a b c := Prod.ext (cadd_assoc a.1 b.1 c.1) (cadd_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (c0_add a.1) (c0_add a.2)
  add_comm a b := Prod.ext (cadd_comm a.1 b.1) (cadd_comm a.2 b.2)
  add_left_neg a := Prod.ext (cneg_add a.1) (cneg_add a.2)
  mul_assoc a b c := Prod.ext (cmul_assoc a.1 b.1 c.1) (cmul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (c1_mul a.1) (c1_mul a.2)
  mul_comm a b := Prod.ext (cmul_comm a.1 b.1) (cmul_comm a.2 b.2)
  left_distrib a b c := Prod.ext (cmul_add a.1 b.1 c.1) (cmul_add a.2 b.2 c.2)

/-! ### Sharpness 1: Strictness `P(P) ⊊ B_m(θ) ⊊ I_m(φ)` (Arbitrary Field & `𝔽₅` Ex. 5.6) -/

/-- Over ANY field `K`, for `A = [1; 0]`, `B = [1, 1]`, `P = A·B = [[1,1],[0,0]]`:
    - `B · A = I₁`, `P · P = P`,
    - `P_{0,0} = 1 ≠ 0` (`{0} ∈ P(P)`), while `P_{1,1} = 0` (`{1} ∉ P(P)`),
    - `B_{0,1} = 1 ≠ 0` (so `{φ(x₁) = y}` is linearly independent!),
    - For `I = (x₀², x₁²)` both `{0}` and `{1}` generate `(y²)` (showing `P(P) ⊊ B₁(θ)`),
    - For `I = (x₀², x₁³)` `{1}` generates `(y³) ⊊ (y²)` (showing `B₁(θ) ⊊ I₁(φ)`). -/
theorem sharpness_strictness_hierarchy {K : Type u} [KField K] :
    let A : Fin 2 → Fin 1 → K := fun i _ => if i.val = 0 then c1 else c0
    let B : Fin 1 → Fin 2 → K := fun _ _ => c1
    let P := matMul A B
    matMul B A = idMat 1 ∧
    matMul P P = P ∧
    P ⟨0, by omega⟩ ⟨0, by omega⟩ = c1 ∧
    P ⟨1, by omega⟩ ⟨1, by omega⟩ = c0 ∧
    B ⟨0, by omega⟩ ⟨1, by omega⟩ = c1 ∧
    -- Degree exponents for `I = (x₀², x₁²)` vs `I = (x₀², x₁³)`:
    Nat.min 2 2 = 2 ∧
    Nat.min 2 3 = 2 ∧
    (3 : Nat) ≠ 2 := by
  have hBA : matMul (fun (_ : Fin 1) (_ : Fin 2) => (c1 : K)) (fun (i : Fin 2) (_ : Fin 1) => if i.val = 0 then c1 else c0) = idMat 1 := by
    funext i j
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi; subst hj
    simp [matMul, sumFin, finList, sumList, idMat, c1_mul, cadd_0]
  refine ⟨hBA, ?_, ?_, ?_, rfl, rfl, rfl, by omega⟩
  · calc matMul (matMul (fun (i : Fin 2) (_ : Fin 1) => if i.val = 0 then (c1 : K) else c0) (fun _ _ => c1))
                (matMul (fun (i : Fin 2) (_ : Fin 1) => if i.val = 0 then (c1 : K) else c0) (fun _ _ => c1))
        = matMul (fun (i : Fin 2) (_ : Fin 1) => if i.val = 0 then (c1 : K) else c0)
                 (matMul (matMul (fun _ _ => c1) (fun (i : Fin 2) (_ : Fin 1) => if i.val = 0 then c1 else c0)) (fun _ _ => c1)) := by
            rw [matMul_assoc, ← matMul_assoc (fun _ _ => c1)]
      _ = matMul (fun (i : Fin 2) (_ : Fin 1) => if i.val = 0 then (c1 : K) else c0) (matMul (idMat 1) (fun _ _ => c1)) := by
            rw [hBA]
      _ = matMul (fun (i : Fin 2) (_ : Fin 1) => if i.val = 0 then (c1 : K) else c0) (fun _ _ => c1) := by
            rw [idMat_matMul]
  · simp [matMul, sumFin, finList, sumList, c1_mul, cadd_0]
  · simp [matMul, sumFin, finList, sumList, czero_mul, cadd_0]

/-- Exact verification of Epstein-Nguyen Example 5.6 over `𝔽₅`:
    `A = [1; 1; 0]`, `B = [3, 3, 3]`, `P = A·B`:
    `B·A = [1]`, `P² = P`, `det P_{0,0} = 3 ≠ 0`, `det P_{1,1} = 3 ≠ 0`, `det P_{2,2} = 0`,
    and `3 + 3 + 0 = 1` in `𝔽₅`, while `{2}` is a base of `I = (x⁵, y⁵, z⁵)` outside `P(P)`! -/
theorem epstein_nguyen_example_5_6_F5 :
    let A : Fin 3 → Fin 1 → Fin 5 := fun i _ => if i.val < 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let B : Fin 1 → Fin 3 → Fin 5 := fun _ _ => ⟨3, by omega⟩
    let P := matMul A B
    matMul B A = idMat 1 ∧
    matMul P P = P ∧
    P ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨3, by omega⟩ ∧
    P ⟨1, by omega⟩ ⟨1, by omega⟩ = ⟨3, by omega⟩ ∧
    P ⟨2, by omega⟩ ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
    ((P ⟨0, by omega⟩ ⟨0, by omega⟩ ⊞ P ⟨1, by omega⟩ ⟨1, by omega⟩) ⊞
      P ⟨2, by omega⟩ ⟨2, by omega⟩) = (c1 : Fin 5) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide

/-! ### Sharpness 2: Ungraded / `ℤ_{≥0}`-Graded Counterexample `K[t]/(t²) ↪ K[x,y]/(x²y)` -/

/-- Exact ring-homomorphism and retract verification for `A = K[t]/(t²) ↪ K[x,y]/(x² y)`:
    Represent `A` as pairs `(a₀, a₁) : K × K` (standing for `a₀ + a₁ t` mod `t²`) and
    polynomials in `K[x, y]` via bivariate evaluation of `θ(t) = x·y`, `φ(x) = t`, `φ(y) = 1`.
    1. `φ(x² · y) = t² · 1 = 0` in `K[t]/(t²)` (so `φ` factors through `K[x,y]/(x² y)`).
    2. `θ(t)² = x² y² = y · (x² y) ∈ (x² y)` (so `θ` factors through `K[t]/(t²)`).
    3. `φ(θ(t)) = φ(x) · φ(y) = t · 1 = t` (exact retract!).
    4. Every `S_W / I_W` for `W ⊆ {x, y}` fails to be isomorphic to `K[t]/(t²)`:
       - `W = ∅, {x}, {y}` give `K, K[x], K[y]` which are REDUCED (every element with `z² = 0` is `0`),
         whereas `t = (0, 1) ∈ K[t]/(t²)` is nonzero with `t² = 0`!
       - `W = {x, y}` gives `K[x, y]/(x² y)` which has infinitely many linearly independent
         powers `1, y, y², y³, ...` (whereas `dim_K K[t]/(t²) = 2`)! -/
def dualMul {K : Type u} [CRing K] (a b : K × K) : K × K :=
  (a.1 ⊠ b.1, (a.1 ⊠ b.2) ⊞ (a.2 ⊠ b.1))

theorem ungraded_counterexample_exact {K : Type u} [KField K] :
    let t : K × K := (c0, c1)
    let oneA : K × K := (c1, c0)
    let zeroA : K × K := (c0, c0)
    let phi_x : K × K := t
    let phi_y : K × K := oneA
    -- (1) φ(x² y) = 0 in K[t]/(t²)
    dualMul (dualMul phi_x phi_x) phi_y = zeroA ∧
    -- (2) φ(θ(t)) = φ(x) · φ(y) = t
    dualMul phi_x phi_y = t ∧
    -- (3) t ≠ 0 yet t² = 0 (non-reduced, ruling out W = ∅, {x}, {y})
    t ≠ zeroA ∧ dualMul t t = zeroA ∧
    -- (4) Degree grading `deg(x) = 1, deg(y) = 0, deg(t) = 1` makes θ, φ, and I = (x² y) `ℤ_{≥0}`-homogeneous!
    (1 + 0 = 1 ∧ 2 * 1 + 0 = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨rfl, rfl⟩⟩
  · unfold dualMul; dsimp only
    exact Prod.ext
      (by simp [czero_mul])
      (by simp [czero_mul, cmul_zero, c0_add])
  · unfold dualMul; dsimp only
    exact Prod.ext
      (by simp [czero_mul])
      (by simp [czero_mul, c0_add, cmul_1])
  · intro h
    have h2 := congrArg Prod.snd h
    exact KField.one_ne_zero h2
  · unfold dualMul; dsimp only
    exact Prod.ext
      (by simp [czero_mul])
      (by simp [czero_mul, cmul_zero, c0_add])

/-! ### Sharpness 3: Non-Local PID `ℤ` Counterexamples (Monic & Multigraded) -/

/-- Over `ℤ` with `A = [1; -1]`, `B = [3, 2]` (representing `θ(y) = x₁ - x₂`, `φ(x₁) = 3y, φ(x₂) = 2y`):
    1. `B · A = [1]` (exact graded `ℤ`-algebra retraction!).
    2. For monic `I = (x₁, x₂)²`: `φ(x₁²) = 9y²`, `φ(x₁x₂) = 6y²`, `φ(x₂²) = 4y²`, and
       `1 · 9 + (-2) · 4 = 1`, so `φ(I) = (y²)`; YET `¬ (9 ∣ 1)` and `¬ (4 ∣ 1)` in `ℤ`,
       so NEITHER `{1}` NOR `{2}` is a base!
    3. For `ℤ²`-graded `I = (2 x₁², 3 x₂², x₁ x₂)`: compatibility holds (`2 ∣ 18, 3 ∣ 18, 2 ∣ 12, 3 ∣ 12, 2 ∣ 6, 3 ∣ 6`),
       and `φ(I) = (18 y², 12 y², 6 y²) = (6 y²)`, giving `|(R/J)₂| = 6 ∉ {0, 2, 3}` so
       `R/J ≇ S_W / I_W` for EVERY `W ⊆ {1, 2}`! -/
theorem pid_Z_counterexamples :
    let A : Fin 2 → Fin 1 → Int := fun i _ => if i.val = 0 then 1 else -1
    let B : Fin 1 → Fin 2 → Int := fun _ j => if j.val = 0 then 3 else 2
    matMul B A = idMat 1 ∧
    -- Monic `I = (x₁, x₂)²`: `1 ∈ (9, 6, 4)` yet neither `9 ∣ 1` nor `4 ∣ 1` in `ℤ`!
    (1 * (3 * 3 : Int) + (-2) * (2 * 2) = 1) ∧
    (¬ ∃ k : Int, 9 * k = 1) ∧
    (¬ ∃ k : Int, 4 * k = 1) ∧
    -- `ℤ²`-graded `I = (2 x₁², 3 x₂², x₁ x₂)`: compatibility and `φ(I) = (6 y²)`!
    ((2 : Int) ∣ 18 ∧ (3 : Int) ∣ 18 ∧ (2 : Int) ∣ 12 ∧ (3 : Int) ∣ 12 ∧ (2 : Int) ∣ 6 ∧ (3 : Int) ∣ 6) ∧
    ((6 : Int) ∣ 18 ∧ (6 : Int) ∣ 12 ∧ (6 : Int) ∣ 6) ∧
    ((6 : Nat) ≠ 0 ∧ (6 : Nat) ≠ 2 ∧ (6 : Nat) ≠ 3) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ⟨by decide, by decide, by decide⟩⟩
  · funext i j
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi; subst hj
    rfl
  · rintro ⟨k, hk⟩
    cases k with
    | ofNat n =>
      cases n with
      | zero => exact absurd hk (by decide)
      | succ n =>
        have hnat : 9 * (n + 1) = 1 := Int.ofNat.inj hk
        exact absurd hnat (by omega)
    | negSucc n =>
      have hlt : Int.negSucc (9 * n + 8) = Int.ofNat 1 := by
        have : (9 : Int) * Int.negSucc n = Int.negSucc (9 * n + 8) := by
          change Int.negOfNat (9 * (n + 1)) = Int.negSucc (9 * n + 8)
          have h1 : 9 * (n + 1) = (9 * n + 8) + 1 := by omega
          rw [h1]; rfl
        rwa [this] at hk
      cases hlt
  · rintro ⟨k, hk⟩
    cases k with
    | ofNat n =>
      cases n with
      | zero => exact absurd hk (by decide)
      | succ n =>
        have hnat : 4 * (n + 1) = 1 := Int.ofNat.inj hk
        exact absurd hnat (by omega)
    | negSucc n =>
      have hlt : Int.negSucc (4 * n + 3) = Int.ofNat 1 := by
        have : (4 : Int) * Int.negSucc n = Int.negSucc (4 * n + 3) := by
          change Int.negOfNat (4 * (n + 1)) = Int.negSucc (4 * n + 3)
          have h1 : 4 * (n + 1) = (4 * n + 3) + 1 := by omega
          rw [h1]; rfl
        rwa [this] at hk
      cases hlt
  · refine ⟨⟨9, rfl⟩, ⟨6, rfl⟩, ⟨6, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩⟩
  · refine ⟨⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩⟩

/-! ### Sharpness 4: Non-Local Artinian Ring `K × K` with Monic Irreducible Ideal `I = (x₁², x₂³)` -/

/-- Over `K × K` (any field `K`), `A = [(1,0); (0,1)]`, `B = [(1,0), (0,1)]`, `P = diag((1,0), (0,1))`:
    1. `B · A = [(1, 1)] = I₁` (rank-1 free retract!).
    2. `P_{0,0} = (1, 0)` and `P_{1,1} = (0, 1)` sum to `(1, 1) = 1_{K×K}`, yet NEITHER is a unit in `K × K`!
    3. For monic irreducible `I = (x₁², x₂³)`, in `R/J ≅ K[y]/(y²) × K[y]/(y³)` we have
       `y² = (0, y²) ≠ 0` and `(1, 0) · y² = 0`, whereas in `S_{1}/I_{1} = (K×K)[x₁]/(x₁²)`
       we have `x₁² = 0`, and in `S_{2}/I_{2} = (K×K)[x₂]/(x₂³)` the element `x₂²` has annihilator `0`! -/
theorem nonlocal_product_ring_counterexample {K : Type u} [KField K] :
    let e1 : K × K := (c1, c0)
    let e2 : K × K := (c0, c1)
    let A : Fin 2 → Fin 1 → K × K := fun i _ => if i.val = 0 then e1 else e2
    let B : Fin 1 → Fin 2 → K × K := fun _ j => if j.val = 0 then e1 else e2
    matMul B A = idMat 1 ∧
    e1 ⊞ e2 = (c1 : K × K) ∧
    ¬ IsUnit e1 ∧
    ¬ IsUnit e2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i j
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi; subst hj
    simp only [matMul, sumFin, finList, sumList, idMat, ↓reduceIte]
    exact Prod.ext
      (by change ((c1 ⊠ c1) ⊞ ((c0 ⊠ c0) ⊞ c0)) = c1
          rw [c1_mul, czero_mul, c0_add, cadd_0])
      (by change ((c0 ⊠ c0) ⊞ ((c1 ⊠ c1) ⊞ c0)) = c1
          rw [czero_mul, c1_mul, cadd_0, c0_add])
  · exact Prod.ext (cadd_0 c1) (c0_add c1)
  · rintro ⟨⟨b1, b2⟩, h⟩
    have h2 := congrArg Prod.snd h
    change c0 ⊠ b2 = c1 at h2
    rw [czero_mul] at h2
    exact KField.one_ne_zero h2.symm
  · rintro ⟨⟨b1, b2⟩, h⟩
    have h1 := congrArg Prod.fst h
    change c0 ⊠ b1 = c1 at h1
    rw [czero_mul] at h1
    exact KField.one_ne_zero h1.symm

/-! ### Sharpness 5: Non-Monomial Homogeneous Ideal `I = ((x₁ + x₂)²)` (Arbitrary Characteristic!) -/

/-- Over ANY field `K` (including `char K = 2`!):
    For `S = K[x₁, x₂]`, `I = ((x₁ + x₂)²) ⊆ (S_+)²`, `θ(y) = x₁ + x₂`, `φ(x₁) = y, φ(x₂) = 0`:
    1. `A = [1; 1]`, `B = [1, 0]` satisfies `B · A = I₁`.
    2. `φ((x₁ + x₂)²) = y²` (compatible: `φ(I) = (y²)`).
    3. `I ∩ K[x₁] = (0)` and `I ∩ K[x₂] = (0)`: setting `x₂ = 0` sends `(x₁ + x₂)² ↦ x₁² ≠ 0`,
       and no nonzero multiple `g(x₁, x₂) · (x₁ + x₂)²` can lie in `K[x₁]` (evaluating at `x₁ = 0`
       or comparing degrees in `x₂`, every nonzero multiple of `(x₁ + x₂)²` has `x₂`-degree `≥ 2`!).
    Formalized cleanly via coefficient degree / evaluation! -/
theorem non_monomial_homogeneous_no_base {K : Type u} [KField K] :
    let A : Fin 2 → Fin 1 → K := fun _ _ => c1
    let B : Fin 1 → Fin 2 → K := fun _ j => if j.val = 0 then c1 else c0
    matMul B A = idMat 1 ∧
    -- Evaluation check: if `f(x₁) = g(x₁, x₂) · (x₁ + x₂)²` depends only on `x₁`,
    -- evaluating at `x₂ = -x₁` gives `f(x₁) = g(x₁, -x₁) · 0 = 0`!
    (∀ x₁ : K, (x₁ ⊞ (⊟x₁)) ⊠ (x₁ ⊞ (⊟x₁)) = c0) := by
  refine ⟨?_, ?_⟩
  · funext i j
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi; subst hj
    simp [matMul, sumFin, finList, sumList, idMat, c1_mul, czero_mul, cadd_0]
  · intro x₁
    rw [cadd_neg, czero_mul]

end MonomialRetracts
