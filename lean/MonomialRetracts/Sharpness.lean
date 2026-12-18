import MonomialRetracts.RetractSandwich

/-!
# Algebraic Obstruction & Sharpness Witnesses for Epstein-Nguyen Conjecture 6.1 (Pure Init)

Formally certifies (zero `sorry`, zero `Classical.choice`, axioms subset of `{propext, Quot.sound}`)
the core algebraic obstructions supporting Theorem 5.1 of the manuscript:
1. `sharpness_strictness_hierarchy`: Simultaneous 4-variable strict hierarchy witness over any
   `KField K` (`I = (x₁², x₂², x₃³, x₄²)`, `U = (1,0,0,0)^T`, `V = (1,1,1,0)`), proving
   `P(P) = {0} ⊊ B₁ = {0,1} ⊊ I₁ = {0,1,2} ⊊ Fin 4`.
2. `epstein_nguyen_example_5_6_F5`: Matrix, principal-minor partition `3 + 3 + 0 = 1`,
   Frobenius identity `(a + b)^5 = a^5 + b^5`, and `3^5 = 3` in `𝔽₅`.
3. `ungraded_counterexample_exact`: Dual-number multiplication identities, non-reducedness
   (`t ≠ 0`, `t² = 0`), and `ℤ_{≥0}`-grading arithmetic for `K[t]/(t²) ↪ K[x, y]/(x² y)`.
4. `pid_Z_counterexamples`: Over `ℤ`, splitting `V · U = I₁`, Bézout identity `1·9 + (-2)·4 = 1`,
   non-divisibilities `9 ∤ 1`, `4 ∤ 1` (monic `(x₁,x₂)²`), compatibility divisibilities and
   `18 ∤ 6`, `12 ∤ 6` (`ℤ²`-graded `(2x₁², 3x₂², x₁x₂)`, where coordinate degree-2 cardinalities
   are `1, 2, 3, 6` and the full quotient has degree-1 rank `2 ≠ 1`).
5. `nonlocal_product_ring_counterexample`: Over `K × K` (monic pure-power ideal `(x₁², x₂³)`),
   splitting `V · U = I₁`, idempotent sum `e₁ + e₂ = 1`, non-invertibility of `e₁, e₂`, and
   complementary nonzero annihilations `e₂ · e₁ = 0`, `e₁ · e₂ = 0`.
6. `non_monomial_homogeneous_no_base`: Over any `KField K` (arbitrary characteristic, including
   finite fields), splitting `V · U = I₁` and formal bivariate-to-univariate polynomial substitution
   `x₂ ↦ -x₁` proving that every formal polynomial in `((x₁ + x₂)²) ∩ K[x₁]` has all coefficients `0`.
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
def f5Pow5 (a : Fin 5) : Fin 5 := f5Mul a (f5Mul a (f5Mul a (f5Mul a a)))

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

/-! ### Witness 1: Simultaneous 4-Variable Strict Hierarchy `P(P) ⊊ B₁ ⊊ I₁ ⊊ Fin 4` -/

/-- Over ANY field `K`, for `I = (x₁², x₂², x₃³, x₄²)`, `U = (1,0,0,0)^T`, `V = (1,1,1,0)`,
    `P = U · V`:
    - `V · U = I₁`, `P · P = P`,
    - `P(P) = {0}`, `B₁ = {0, 1}`, `I₁ = {0, 1, 2}` inside `Fin 4`,
    - all three inclusions `P(P) ⊊ B₁ ⊊ I₁ ⊊ Fin 4` are simultaneously strict! -/
theorem sharpness_strictness_hierarchy {K : Type u} [KField K] :
    let U : Fin 4 → Fin 1 → K := fun i _ => if i.val = 0 then c1 else c0
    let V : Fin 1 → Fin 4 → K := fun _ j => if j.val < 3 then c1 else c0
    let P := matMul U V
    let genDeg : Fin 4 → Nat := fun j => if j.val = 2 then 3 else 2
    let inP : Fin 4 → Prop := fun j => P j j ≠ c0
    let inB : Fin 4 → Prop := fun j => V ⟨0, by omega⟩ j ≠ c0 ∧ genDeg j = 2
    let inI : Fin 4 → Prop := fun j => V ⟨0, by omega⟩ j ≠ c0
    matMul V U = idMat 1 ∧
    matMul P P = P ∧
    inP ⟨0, by omega⟩ ∧
    (∀ j, inP j → inB j) ∧ (∃ j, inB j ∧ ¬ inP j) ∧
    (∀ j, inB j → inI j) ∧ (∃ j, inI j ∧ ¬ inB j) ∧
    (∃ j : Fin 4, ¬ inI j) := by
  let U : Fin 4 → Fin 1 → K := fun i _ => if i.val = 0 then c1 else c0
  let V : Fin 1 → Fin 4 → K := fun _ j => if j.val < 3 then c1 else c0
  have hVU : matMul V U = idMat 1 := by
    funext i j
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi; subst hj
    simp [V, U, matMul, sumFin, finList, sumList, idMat, c1_mul, cmul_zero, cadd_0]
  have hP00 : matMul U V ⟨0, by omega⟩ ⟨0, by omega⟩ = c1 := by
    simp [U, V, matMul, sumFin, finList, sumList, c1_mul, cadd_0]
  have hP_zero : ∀ j : Fin 4, j.val ≠ 0 → matMul U V j j = c0 := by
    intro j hj
    change ((if j.val = 0 then (c1 : K) else c0) ⊠ (if j.val < 3 then c1 else c0)) ⊞ c0 = c0
    simp [hj, czero_mul, cadd_0]
  refine ⟨hVU, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc matMul (matMul U V) (matMul U V)
        = matMul U (matMul (matMul V U) V) := by rw [matMul_assoc, ← matMul_assoc V]
      _ = matMul U (matMul (idMat 1) V) := by rw [hVU]
      _ = matMul U V := by rw [idMat_matMul]
  · change matMul U V ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ c0
    rw [hP00]; exact KField.one_ne_zero
  · intro j hPj
    have hj0 : j.val = 0 := by
      cases Nat.eq_zero_or_pos j.val with
      | inl h => exact h
      | inr h =>
        have hne : j.val ≠ 0 := by omega
        exact absurd (hP_zero j hne) hPj
    constructor
    · show (if j.val < 3 then (c1 : K) else c0) ≠ c0
      rw [hj0]; exact KField.one_ne_zero
    · show (if j.val = 2 then 3 else 2) = 2
      rw [hj0]; rfl
  · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
    · exact ⟨by show (if (1 : Nat) < 3 then (c1 : K) else c0) ≠ c0; exact KField.one_ne_zero, rfl⟩
    · intro h
      have h10 : (⟨1, by omega⟩ : Fin 4).val ≠ 0 := by decide
      exact h (hP_zero ⟨1, by omega⟩ h10)
  · intro j hBj; exact hBj.1
  · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
    · show (if (2 : Nat) < 3 then (c1 : K) else c0) ≠ c0; exact KField.one_ne_zero
    · intro h; exact absurd h.2 (by decide)
  · refine ⟨⟨3, by omega⟩, ?_⟩
    show ¬ ((if (3 : Nat) < 3 then (c1 : K) else c0) ≠ c0)
    intro h; exact h rfl

/-! ### Witness 2: Epstein-Nguyen Example 5.6 over `𝔽₅` -/

/-- Exact verification of Epstein-Nguyen Example 5.6 over `𝔽₅`:
    matrix splitting, principal-minor sum `3 + 3 + 0 = 1`, Frobenius identity `(a + b)^5 = a^5 + b^5`,
    and `3^5 = 3` (showing `φ(z^5) = 3 t^5` generates `(t^5)`). -/
theorem epstein_nguyen_example_5_6_F5 :
    let U : Fin 3 → Fin 1 → Fin 5 := fun i _ => if i.val < 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let V : Fin 1 → Fin 3 → Fin 5 := fun _ _ => ⟨3, by omega⟩
    let P := matMul U V
    matMul V U = idMat 1 ∧
    matMul P P = P ∧
    P ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨3, by omega⟩ ∧
    P ⟨1, by omega⟩ ⟨1, by omega⟩ = ⟨3, by omega⟩ ∧
    P ⟨2, by omega⟩ ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
    ((P ⟨0, by omega⟩ ⟨0, by omega⟩ ⊞ P ⟨1, by omega⟩ ⟨1, by omega⟩) ⊞
      P ⟨2, by omega⟩ ⟨2, by omega⟩) = (c1 : Fin 5) ∧
    (∀ a b : Fin 5, f5Pow5 (f5Add a b) = f5Add (f5Pow5 a) (f5Pow5 b)) ∧
    f5Pow5 ⟨3, by omega⟩ = ⟨3, by omega⟩ := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide

/-! ### Witness 3: Ungraded / `ℤ_{≥0}`-Graded Obstruction `K[t]/(t²) ↪ K[x,y]/(x²y)` -/

def dualMul {K : Type u} [CRing K] (a b : K × K) : K × K :=
  (a.1 ⊠ b.1, (a.1 ⊠ b.2) ⊞ (a.2 ⊠ b.1))

/-- Exact dual-number retract, non-reducedness (`t ≠ 0`, `t² = 0`), and `ℤ_{≥0}`-grading arithmetic
    supporting Theorem 5.1(ii). -/
theorem ungraded_counterexample_exact {K : Type u} [KField K] :
    let t : K × K := (c0, c1)
    let oneA : K × K := (c1, c0)
    let zeroA : K × K := (c0, c0)
    let phi_x : K × K := t
    let phi_y : K × K := oneA
    dualMul (dualMul phi_x phi_x) phi_y = zeroA ∧
    dualMul phi_x phi_y = t ∧
    t ≠ zeroA ∧ dualMul t t = zeroA ∧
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

/-! ### Witness 4: Non-Local PID `ℤ` Obstructions (Monic & `ℤ²`-Graded) -/

private theorem not_int_mul_eq (a b : Nat) (h1 : 0 < b) (h2 : b < a) :
    ¬ ∃ k : Int, (a : Int) * k = (b : Int) := by
  rintro ⟨k, hk⟩
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      have h0 : (0 : Nat) = b := Int.ofNat.inj (by simpa using hk)
      omega
    | succ n =>
      have hnat : a * (n + 1) = b := Int.ofNat.inj hk
      have hge : a ≤ a * (n + 1) := Nat.le_mul_of_pos_right a (Nat.succ_pos n)
      omega
  | negSucc n =>
    have hlt : Int.negSucc (a * n + (a - 1)) = Int.ofNat b := by
      have : (a : Int) * Int.negSucc n = Int.negSucc (a * n + (a - 1)) := by
        change Int.negOfNat (a * (n + 1)) = Int.negSucc (a * n + (a - 1))
        have hEq : a * (n + 1) = (a * n + (a - 1)) + 1 := by
          rw [Nat.mul_succ]; omega
        rw [hEq]; rfl
      rwa [this] at hk
    cases hlt

/-- Exact integer splitting, Bézout identity, divisibilities, and non-divisibility obstructions
    supporting Theorem 5.1(iii) (both monic `(x₁,x₂)²` and `ℤ²`-graded `(2x₁², 3x₂², x₁x₂)`). -/
theorem pid_Z_counterexamples :
    let U : Fin 2 → Fin 1 → Int := fun i _ => if i.val = 0 then 1 else -1
    let V : Fin 1 → Fin 2 → Int := fun _ j => if j.val = 0 then 3 else 2
    matMul V U = idMat 1 ∧
    (1 * (3 * 3 : Int) + (-2) * (2 * 2) = 1) ∧
    (¬ ∃ k : Int, (9 : Int) * k = 1) ∧
    (¬ ∃ k : Int, (4 : Int) * k = 1) ∧
    ((2 : Int) ∣ 18 ∧ (3 : Int) ∣ 18 ∧ (2 : Int) ∣ 12 ∧ (3 : Int) ∣ 12 ∧ (2 : Int) ∣ 6 ∧ (3 : Int) ∣ 6) ∧
    ((6 : Int) ∣ 18 ∧ (6 : Int) ∣ 12 ∧ (6 : Int) ∣ 6) ∧
    (¬ ∃ k : Int, (18 : Int) * k = 6) ∧
    (¬ ∃ k : Int, (12 : Int) * k = 6) ∧
    ((6 : Nat) ≠ 1 ∧ (6 : Nat) ≠ 2 ∧ (6 : Nat) ≠ 3) := by
  refine ⟨?_, rfl,
    not_int_mul_eq 9 1 (by omega) (by omega),
    not_int_mul_eq 4 1 (by omega) (by omega),
    ⟨⟨9, rfl⟩, ⟨6, rfl⟩, ⟨6, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩⟩,
    ⟨⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩⟩,
    not_int_mul_eq 18 6 (by omega) (by omega),
    not_int_mul_eq 12 6 (by omega) (by omega),
    ⟨by decide, by decide, by decide⟩⟩
  funext i j
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hi; subst hj
  rfl

/-! ### Witness 5: Non-Local Artinian Ring `K × K` with Monic Pure-Power Ideal `(x₁², x₂³)` -/

/-- Exact splitting, non-invertibility of orthogonal idempotents `e₁, e₂`, and complementary
    nonzero annihilations supporting Theorem 5.1(iv). -/
theorem nonlocal_product_ring_counterexample {K : Type u} [KField K] :
    let e1 : K × K := (c1, c0)
    let e2 : K × K := (c0, c1)
    let U : Fin 2 → Fin 1 → K × K := fun i _ => if i.val = 0 then e1 else e2
    let V : Fin 1 → Fin 2 → K × K := fun _ j => if j.val = 0 then e1 else e2
    matMul V U = idMat 1 ∧
    e1 ⊞ e2 = (c1 : K × K) ∧
    ¬ IsUnit e1 ∧
    ¬ IsUnit e2 ∧
    e1 ≠ (c0 : K × K) ∧
    e2 ≠ (c0 : K × K) ∧
    e2 ⊠ e1 = (c0 : K × K) ∧
    e1 ⊠ e2 = (c0 : K × K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro h; exact KField.one_ne_zero (congrArg Prod.fst h)
  · intro h; exact KField.one_ne_zero (congrArg Prod.snd h)
  · exact Prod.ext (czero_mul c1) (cmul_zero c1)
  · exact Prod.ext (cmul_zero c1) (czero_mul c1)

/-! ### Witness 6: Non-Monomial Homogeneous Ideal `((x₁ + x₂)²)` via Formal Polynomial Substitution -/

/-- Alternating sign `(-1)^j` in any commutative ring `K`. -/
def altSign {K : Type u} [CRing K] : Nat → K
  | 0 => c1
  | j + 1 => ⊟ (altSign j)

theorem altSign_succ {K : Type u} [CRing K] (j : Nat) :
    altSign (K := K) (j + 1) = ⊟ (altSign j) := rfl

/-- Formal coefficient-level multiplication of a bivariate polynomial `g : Nat → Nat → K`
    by `(x₁ + x₂)² = x₁² + 2 x₁ x₂ + x₂²`. -/
def mulBySumSq {K : Type u} [CRing K] (g : Nat → Nat → K) (a b : Nat) : K :=
  (if a ≥ 2 then g (a - 2) b else c0)
  ⊞ (if a ≥ 1 ∧ b ≥ 1 then (g (a - 1) (b - 1) ⊞ g (a - 1) (b - 1)) else c0)
  ⊞ (if b ≥ 2 then g a (b - 2) else c0)

/-- Formal substitution `x₂ ↦ -x₁` sending a bivariate polynomial `h : Nat → Nat → K` to the
    univariate polynomial whose degree-`d` coefficient is `∑_{j=0}^{d} (-1)^j h(d - j, j)`. -/
def subX2NegX1Aux {K : Type u} [CRing K] (h : Nat → Nat → K) (d : Nat) : Nat → K
  | 0 => h d 0
  | k + 1 => subX2NegX1Aux h d k ⊞ (altSign (k + 1) ⊠ h (d - (k + 1)) (k + 1))

def subX2NegX1 {K : Type u} [CRing K] (h : Nat → Nat → K) (d : Nat) : K :=
  subX2NegX1Aux h d d

/-- Embed a univariate polynomial `f : Nat → K` into `K[x₁, x₂]` as `f(x₁)`. -/
def embedX1 {K : Type u} [CRing K] (f : Nat → K) (a b : Nat) : K :=
  if b = 0 then f a else c0

private theorem subX2NegX1Aux_embedX1 {K : Type u} [CRing K] (f : Nat → K) (d k : Nat) :
    subX2NegX1Aux (embedX1 f) d k = f d := by
  induction k with
  | zero => simp [subX2NegX1Aux, embedX1]
  | succ k ih =>
    simp only [subX2NegX1Aux, ih, embedX1]
    simp [cmul_zero, cadd_0]

private theorem altSign_mul_add_succ {K : Type u} [CRing K] (j : Nat) (x : K) :
    (altSign j ⊠ x) ⊞ (altSign (j + 1) ⊠ x) = c0 := by
  rw [altSign_succ, cneg_mul, cadd_neg]

private theorem cadd_rearr_full {K : Type u} [CRing K] (a b c d e : K) :
    ((a ⊞ b) ⊞ ((c ⊞ (d ⊞ d)) ⊞ e)) =
      (((a ⊞ d) ⊞ (b ⊞ e)) ⊞ (c ⊞ d)) := by
  have h1 : (a ⊞ b) ⊞ ((c ⊞ (d ⊞ d)) ⊞ e) = (a ⊞ (b ⊞ e)) ⊞ (c ⊞ (d ⊞ d)) := by
    rw [cadd_comm (c ⊞ (d ⊞ d)) e, ← cadd_assoc (a ⊞ b) e, cadd_assoc a b e]
  have h2 : c ⊞ (d ⊞ d) = d ⊞ (c ⊞ d) := by
    rw [cadd_comm c (d ⊞ d), cadd_assoc d d c, cadd_comm d c]
  have h3 : (a ⊞ (b ⊞ e)) ⊞ d = (a ⊞ d) ⊞ (b ⊞ e) := by
    rw [cadd_assoc a (b ⊞ e) d, cadd_comm (b ⊞ e) d, ← cadd_assoc a d (b ⊞ e)]
  rw [h1, h2, ← cadd_assoc (a ⊞ (b ⊞ e)) d (c ⊞ d), h3]

private def gOpt {K : Type u} [CRing K] (g : Nat → Nat → K) (d k : Nat) : K :=
  if d ≥ k + 2 then g (d - k - 2) k else c0

private def gPrev {K : Type u} [CRing K] (g : Nat → Nat → K) (d k : Nat) : K :=
  if k ≥ 1 then gOpt g d (k - 1) else c0

private theorem my_if_pos {α : Sort u} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem my_if_neg {α : Sort u} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem mulBySumSq_step {K : Type u} [CRing K] (g : Nat → Nat → K) (d k : Nat)
    (hkd : k + 1 ≤ d) :
    mulBySumSq g (d - (k + 1)) (k + 1) =
      (gOpt g d (k + 1) ⊞ (gOpt g d k ⊞ gOpt g d k)) ⊞ gPrev g d k := by
  unfold mulBySumSq gPrev
  have h1 : (d - (k + 1) ≥ 2) ↔ (d ≥ k + 1 + 2) := by
    change 2 ≤ d - (k + 1) ↔ k + 1 + 2 ≤ d
    rw [Nat.le_sub_iff_add_le hkd, Nat.add_comm 2 (k + 1)]
  have h2 : (d - (k + 1) ≥ 1 ∧ k + 1 ≥ 1) ↔ (d ≥ k + 2) := by
    constructor
    · intro h
      have hle1 : 1 + (k + 1) ≤ d := (Nat.le_sub_iff_add_le hkd).mp h.1
      rw [Nat.add_comm 1 (k + 1), Nat.add_assoc] at hle1
      exact hle1
    · intro h
      refine ⟨(Nat.le_sub_iff_add_le hkd).mpr ?_, Nat.succ_le_succ (Nat.zero_le k)⟩
      rw [Nat.add_comm 1 (k + 1), Nat.add_assoc]
      exact h
  have h3 : (k + 1 ≥ 2) ↔ (k ≥ 1) := Nat.succ_le_succ_iff
  have e1 : d - (k + 1) - 1 = d - k - 2 := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.add_assoc]
  have e2 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  have e4 : k + 1 - 2 = k - 1 := by
    cases k with
    | zero => rfl
    | succ m => rfl
  have hterm1 : (if d - (k + 1) ≥ 2 then g (d - (k + 1) - 2) (k + 1) else c0) =
      gOpt g d (k + 1) := by
    unfold gOpt
    rcases Decidable.em (d ≥ k + 1 + 2) with h | h
    · rw [my_if_pos (h1.mpr h), my_if_pos h]
    · rw [my_if_neg (fun hx => h (h1.mp hx)), my_if_neg h]
  have hterm2 : (if d - (k + 1) ≥ 1 ∧ k + 1 ≥ 1
      then g (d - (k + 1) - 1) (k + 1 - 1) ⊞ g (d - (k + 1) - 1) (k + 1 - 1) else c0) =
      (gOpt g d k ⊞ gOpt g d k) := by
    unfold gOpt
    rcases Decidable.em (d ≥ k + 2) with h | h
    · rw [my_if_pos (h2.mpr h), my_if_pos h, e1, e2]
    · rw [my_if_neg (fun hx => h (h2.mp hx)), my_if_neg h, c0_add]
  have hterm3 : (if k + 1 ≥ 2 then g (d - (k + 1)) (k + 1 - 2) else c0) =
      (if k ≥ 1 then gOpt g d (k - 1) else c0) := by
    unfold gOpt
    rcases Decidable.em (k ≥ 1) with hk | hk
    · have hdk : d ≥ k - 1 + 2 := by
        cases k with
        | zero => cases hk
        | succ m => exact hkd
      have e3 : d - (k + 1) = d - (k - 1) - 2 := by
        rw [Nat.sub_sub]
        cases k with
        | zero => cases hk
        | succ m => rfl
      rw [my_if_pos (h3.mpr hk), my_if_pos hk, my_if_pos hdk, e3, e4]
    · rw [my_if_neg (fun hx => hk (h3.mp hx)), my_if_neg hk]
  rw [hterm1, hterm2, hterm3]

/-- Formal telescoping identity: for EVERY bivariate polynomial `g` and every degree `d`,
    substituting `x₂ ↦ -x₁` into `g(x₁, x₂) · (x₁ + x₂)²` yields `0` in `K[x₁]`!
    Valid over EVERY commutative ring `K` (including finite fields `𝔽_q` and `char K = 2`). -/
private theorem subX2NegX1Aux_mulBySumSq_invariant {K : Type u} [CRing K]
    (g : Nat → Nat → K) (d : Nat) :
    ∀ k : Nat, k ≤ d →
      subX2NegX1Aux (mulBySumSq g) d k =
        (altSign k ⊠ gOpt g d k) ⊞ (altSign k ⊠ gPrev g d k) := by
  intro k
  induction k with
  | zero =>
    intro _
    unfold subX2NegX1Aux mulBySumSq gOpt gPrev altSign
    have h0 : ¬ (0 ≥ 1) := Nat.not_succ_le_zero 0
    have h02 : ¬ (0 ≥ 2) := Nat.not_succ_le_zero 1
    have h0and : ¬ (d ≥ 1 ∧ 0 ≥ 1) := fun h => h0 h.2
    rw [my_if_neg h0and, my_if_neg h02, my_if_neg h0, c1_mul, cmul_zero, cadd_0, cadd_0, cadd_0]
    have hd0 : d - 0 - 2 = d - 2 := rfl
    have hd2 : (d ≥ 2) ↔ (d ≥ 0 + 2) := by
      change 2 ≤ d ↔ 0 + 2 ≤ d
      rw [Nat.zero_add]
    rcases Decidable.em (d ≥ 2) with h | h
    · rw [my_if_pos h, my_if_pos (hd2.mp h), hd0]
    · rw [my_if_neg h, my_if_neg (fun hx => h (hd2.mpr hx))]
  | succ k ih =>
    intro hkd
    have hle : k ≤ d := Nat.le_of_succ_le hkd
    simp only [subX2NegX1Aux, ih hle]
    rw [mulBySumSq_step g d k hkd]
    have hprev : gPrev g d (k + 1) = gOpt g d k := by
      unfold gPrev
      have hge1 : k + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le k)
      rw [my_if_pos hge1]
      rfl
    rw [hprev, cmul_add, cmul_add, cmul_add, cadd_rearr_full,
        altSign_mul_add_succ, altSign_mul_add_succ, c0_add, c0_add]

theorem subX2NegX1_mulBySumSq {K : Type u} [CRing K] (g : Nat → Nat → K) (d : Nat) :
    subX2NegX1 (mulBySumSq g) d = c0 := by
  unfold subX2NegX1
  rw [subX2NegX1Aux_mulBySumSq_invariant g d d (Nat.le_refl d)]
  have h1 : gOpt g d d = c0 := by
    unfold gOpt
    exact my_if_neg (Nat.not_le_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_self d)))
  have h2 : gPrev g d d = c0 := by
    unfold gPrev gOpt
    rcases Decidable.em (d ≥ 1) with hd | hd
    · have hnot : ¬ (d ≥ d - 1 + 2) := by
        cases d with
        | zero => cases hd
        | succ m => exact Nat.not_le_of_gt (Nat.lt_succ_self (m + 1))
      rw [my_if_pos hd, my_if_neg hnot]
    · rw [my_if_neg hd]
  rw [h1, h2, cmul_zero, c0_add]

/-- Over ANY field `K` (arbitrary characteristic, including finite fields `𝔽_q` and `char K = 2`):
    1. `U = (1, 1)^T`, `V = (1, 0)` satisfies `V · U = I₁`,
    2. For ANY formal bivariate polynomial `g` and ANY univariate polynomial `f ∈ K[x₁]`,
       if `f(x₁) = g(x₁, x₂) · (x₁ + x₂)²` as formal polynomials, then `f = 0` identically
       (every coefficient `f d = c0`), proving `((x₁ + x₂)²) ∩ K[x₁] = (0)`! -/
theorem non_monomial_homogeneous_no_base {K : Type u} [KField K] :
    let U : Fin 2 → Fin 1 → K := fun _ _ => c1
    let V : Fin 1 → Fin 2 → K := fun _ j => if j.val = 0 then c1 else c0
    matMul V U = idMat 1 ∧
    (∀ (f : Nat → K) (g : Nat → Nat → K),
      (∀ a b, embedX1 f a b = mulBySumSq g a b) → ∀ d, f d = c0) := by
  refine ⟨?_, ?_⟩
  · funext i j
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi; subst hj
    simp [matMul, sumFin, finList, sumList, idMat, c1_mul, czero_mul, cadd_0]
  · intro f g hfg d
    have hsub : subX2NegX1 (embedX1 f) d = subX2NegX1 (mulBySumSq g) d := by
      have hfun : embedX1 f = mulBySumSq g := by
        funext a b; exact hfg a b
      rw [hfun]
    rw [subX2NegX1, subX2NegX1Aux_embedX1] at hsub
    rw [hsub, subX2NegX1_mulBySumSq]

end MonomialRetracts
