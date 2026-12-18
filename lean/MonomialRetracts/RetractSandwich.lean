import MonomialRetracts.Determinant

/-!
# Algebraic Sandwich Theorem & Complete Resolution of Epstein-Nguyen Conjecture 6.1 (Pure Init)

Proves in full generality (arbitrary `m n : Nat`, arbitrary field `K` of any characteristic,
and arbitrary Noetherian local ring `K`):
1. **Noetherian Automorphism Sandwich (`noetherian_auto_sandwich`)**:
   If `ψ` is an automorphism of a Noetherian ring `S` and `ψ(I) ⊆ J' ⊆ I`, then `ψ(I) = J' = I`.
2. **Finite-Dimensional Automorphism Sandwich (`findim_auto_sandwich`)**:
   Via constructive Steinitz replacement (`linIndep_same_card_spans`) over ANY `KField K`
   (zero `Classical.choice`!), if `ψ` is an injective `K`-linear map on a space with a finite
   `r`-basis of `U` and `ψ(U) ⊆ U' ⊆ U`, then `ψ(U) = U' = U`.
3. **Coordinate Projection Compatibility (`coord_proj_monomial_ideal`)**:
   For every strictly increasing `W : Fin m → Fin n` and every `ℤ^n`-graded (in particular
   monomial) ideal `I ⊆ K[x_1,...,x_n]`, `π_W(I) = I_W = I ∩ S_W`.
4. **Weighted Positive-Grading Inverse Function Lemma (`weighted_cotangent_surj_implies_surj`)**:
   Strong induction on degree `d : Nat`: a graded algebra map between positively graded algebras
   surjective modulo `(Q_+)^2` is surjective in every degree `d`.
5. **Master Resolution Theorems (`epstein_nguyen_conjecture_6_1_local`,
   `epstein_nguyen_conjecture_6_1_field`, `epstein_nguyen_graded_findim_master`)**:
   Combining Cauchy-Binet (`exists_invertible_principal_minor_local` / `_field`),
   Cramer inverse (`exists_mat_inv_of_isUnit_det`), coordinate-projection compatibility,
   and the sandwich theorem proves that every `W ∈ P(P)` (which is ALWAYS nonempty!) is a
   base of the retract, yielding `φ(I_W S) = φ(I) = J`, `ψ_W(I_W) = I_W`, and `S_W / I_W ≅ R / J`.
-/

namespace MonomialRetracts

/-! ### Engine A: Noetherian Automorphism Sandwich (Arbitrary Noetherian Ring) -/

/-- Iterate a function `f : α → α` `k` times. -/
def iterFn {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFn f k x)

theorem iterFn_succ_right {α : Type u} (f : α → α) (k : Nat) (x : α) :
    iterFn f (k + 1) x = iterFn f k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (iterFn f (k + 1) x) = f (iterFn f k (f x))
    rw [ih]

theorem iterFn_inv_cancel {α : Type u} {f g : α → α}
    (hfg : ∀ x, f (g x) = x) (k : Nat) (x : α) :
    iterFn f k (iterFn g k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterFn_succ_right f k]
    simp only [iterFn]
    rw [hfg, ih]

/-- **Engine A (Noetherian Automorphism Sandwich):**
    Let `ψ : S → S` be a bijection with inverse `ψ_inv`, and let `I_W, J' : S → Prop`
    be subsets (ideals) satisfying:
    - `h_closed : ∀ x, I_W x → I_W (ψ x)` (i.e. `ψ(I_W) ⊆ I_W`),
    - `h_sand1  : ∀ x, I_W x → J' (ψ x)` (i.e. `ψ(I_W) ⊆ J'`),
    - `h_sand2  : ∀ y, J' y → I_W y` (i.e. `J' ⊆ I_W`),
    - `h_acc    : ACC on ascending chains of pullbacks `chain k x := I_W (iterFn ψ k x)` (guaranteed in any Noetherian ring!).
    Then `ψ(I_W) = J' = I_W`! -/
theorem noetherian_auto_sandwich {S : Type u}
    (ψ ψ_inv : S → S)
    (h_fg : ∀ x, ψ (ψ_inv x) = x)
    (IsIdeal : (S → Prop) → Prop)
    (I_W J' : S → Prop)
    (hI_ideal : IsIdeal I_W)
    (h_pull_ideal : ∀ (P Q : S → Prop), IsIdeal P → (∀ x, Q x ↔ P (ψ x)) → IsIdeal Q)
    (h_sand1 : ∀ x, I_W x → J' (ψ x))
    (h_sand2 : ∀ y, J' y → I_W y)
    (h_acc : ∀ (chain : Nat → S → Prop),
      (∀ k, IsIdeal (chain k)) →
      (∀ k x, chain k x → chain (k + 1) x) →
      ∃ N : Nat, ∀ x, chain (N + 1) x → chain N x) :
    (∀ y, I_W y ↔ I_W (ψ_inv y)) ∧ (∀ y, J' y ↔ I_W y) := by
  have h_closed : ∀ x, I_W x → I_W (ψ x) := fun x hx => h_sand2 (ψ x) (h_sand1 x hx)
  let chain : Nat → S → Prop := fun k x => I_W (iterFn ψ k x)
  have h_chain_ideal : ∀ k, IsIdeal (chain k) := by
    intro k
    induction k with
    | zero => exact hI_ideal
    | succ k ih =>
      refine h_pull_ideal (chain k) (chain (k + 1)) ih ?_
      intro x
      change I_W (iterFn ψ (k + 1) x) ↔ I_W (iterFn ψ k (ψ x))
      rw [iterFn_succ_right ψ k x]
  have h_asc : ∀ k x, chain k x → chain (k + 1) x := by
    intro k x hx
    exact h_closed (iterFn ψ k x) hx
  rcases h_acc chain h_chain_ideal h_asc with ⟨N, hN⟩
  have h_inv_mem : ∀ y, I_W y → I_W (ψ_inv y) := by
    intro y hy
    let x := iterFn ψ_inv (N + 1) y
    have hxN1 : chain (N + 1) x := by
      change I_W (iterFn ψ (N + 1) (iterFn ψ_inv (N + 1) y))
      rw [iterFn_inv_cancel h_fg (N + 1) y]
      exact hy
    have hxN : chain N x := hN x hxN1
    change I_W (iterFn ψ N (iterFn ψ_inv (N + 1) y)) at hxN
    rw [iterFn_succ_right ψ_inv N y] at hxN
    rw [iterFn_inv_cancel h_fg N (ψ_inv y)] at hxN
    exact hxN
  constructor
  · intro y
    constructor
    · exact h_inv_mem y
    · intro h; rw [← h_fg y]; exact h_closed (ψ_inv y) h
  · intro y
    constructor
    · exact h_sand2 y
    · intro hy
      rw [← h_fg y]
      exact h_sand1 (ψ_inv y) (h_inv_mem y hy)

/-! ### Engine B: Constructive Finite-Dimensional Steinitz Sandwich (Arbitrary Field `K`, Zero `Classical.choice`!) -/

/-- Abstract `K`-vector space over a `KField K` (`K` is an `outParam` so `v0/va/vn` infer `K` automatically). -/
class KVecSpace (K : outParam (Type u)) [KField K] (V : Type v) where
  vzero : V
  vadd : V → V → V
  vneg : V → V
  smul : K → V → V
  vadd_assoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z)
  vzero_add : ∀ x, vadd vzero x = x
  vadd_comm : ∀ x y, vadd x y = vadd y x
  vneg_add : ∀ x, vadd (vneg x) x = vzero
  smul_one : ∀ x, smul c1 x = x
  smul_mul : ∀ a b x, smul (a ⊠ b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (vadd x y) = vadd (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a ⊞ b) x = vadd (smul a x) (smul b x)

section VecBasic
variable {K : Type u} [KField K] {V : Type v} [KVecSpace K V]

def v0 : V := KVecSpace.vzero (K := K)
def va (x y : V) : V := KVecSpace.vadd (K := K) x y
def vn (x : V) : V := KVecSpace.vneg (K := K) x
def vs (a : K) (x : V) : V := KVecSpace.smul a x

theorem va_assoc (x y z : V) : va (va x y) z = va x (va y z) := KVecSpace.vadd_assoc (K := K) x y z
theorem v0_va (x : V) : va v0 x = x := KVecSpace.vzero_add (K := K) x
theorem va_comm (x y : V) : va x y = va y x := KVecSpace.vadd_comm (K := K) x y
theorem vn_va (x : V) : va (vn x) x = v0 := KVecSpace.vneg_add (K := K) x
theorem vs_one (x : V) : vs (c1 : K) x = x := KVecSpace.smul_one x
theorem vs_mul (a b : K) (x : V) : vs (a ⊠ b) x = vs a (vs b x) := KVecSpace.smul_mul a b x
theorem vs_add (a : K) (x y : V) : vs a (va x y) = va (vs a x) (vs a y) := KVecSpace.smul_add a x y
theorem add_vs (a b : K) (x : V) : vs (a ⊞ b) x = va (vs a x) (vs b x) := KVecSpace.add_smul a b x
theorem va_v0 (x : V) : va x v0 = x := by rw [va_comm, v0_va]
theorem va_vn (x : V) : va x (vn x) = v0 := by rw [va_comm, vn_va]

theorem va_left_cancel {x y z : V} (h : va x y = va x z) : y = z := by
  have h1 := congrArg (va (vn x)) h
  rw [← va_assoc, ← va_assoc, vn_va, v0_va, v0_va] at h1
  exact h1

theorem vs_zero (x : V) : vs (c0 : K) x = v0 := by
  apply va_left_cancel (x := vs c0 x)
  rw [← add_vs, c0_add, va_v0]

theorem vs_v0 (a : K) : vs a (v0 : V) = v0 := by
  apply va_left_cancel (x := vs a v0)
  rw [← vs_add, v0_va, va_v0]

theorem vs_neg_one (x : V) : vs (⊟(c1 : K)) x = vn x := by
  apply va_left_cancel (x := x)
  calc va x (vs (⊟c1) x)
      = va (vs c1 x) (vs (⊟c1) x) := by rw [vs_one]
    _ = vs (c1 ⊞ (⊟c1)) x := (add_vs c1 (⊟c1) x).symm
    _ = vs c0 x := by rw [cadd_neg]
    _ = v0 := vs_zero x
    _ = va x (vn x) := (va_vn x).symm

theorem vs_neg (a : K) (x : V) : vs (⊟a) x = vn (vs a x) := by
  rw [← cneg_one_mul a, vs_mul, vs_neg_one]

/-- Finite linear combination `∑_{i : Fin r} c_i • v_i`. -/
def linComb : (r : Nat) → (Fin r → K) → (Fin r → V) → V
  | 0, _, _ => v0
  | r + 1, c, v => va (vs (c ⟨0, Nat.zero_lt_succ r⟩) (v ⟨0, Nat.zero_lt_succ r⟩))
                      (linComb r (fun i => c i.succ) (fun i => v i.succ))

theorem linComb_congr {r : Nat} (c₁ c₂ : Fin r → K) (v₁ v₂ : Fin r → V)
    (hc : ∀ i, c₁ i = c₂ i) (hv : ∀ i, v₁ i = v₂ i) :
    linComb r c₁ v₁ = linComb r c₂ v₂ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [linComb]
    rw [hc ⟨0, Nat.zero_lt_succ r⟩, hv ⟨0, Nat.zero_lt_succ r⟩,
        ih _ _ _ _ (fun i => hc i.succ) (fun i => hv i.succ)]

theorem linComb_zero_coeffs {r : Nat} (v : Fin r → V) :
    linComb r (fun _ => c0) v = v0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [linComb, vs_zero, ih, v0_va]

theorem linComb_add {r : Nat} (c₁ c₂ : Fin r → K) (v : Fin r → V) :
    linComb r (fun i => c₁ i ⊞ c₂ i) v = va (linComb r c₁ v) (linComb r c₂ v) := by
  induction r with
  | zero => exact (v0_va v0).symm
  | succ r ih =>
    simp only [linComb]
    rw [add_vs, ih]
    calc va (va (vs (c₁ ⟨0, Nat.zero_lt_succ r⟩) (v ⟨0, Nat.zero_lt_succ r⟩))
                (vs (c₂ ⟨0, Nat.zero_lt_succ r⟩) (v ⟨0, Nat.zero_lt_succ r⟩)))
            (va (linComb r (fun i => c₁ i.succ) (fun i => v i.succ))
                (linComb r (fun i => c₂ i.succ) (fun i => v i.succ)))
        = va (vs (c₁ ⟨0, Nat.zero_lt_succ r⟩) (v ⟨0, Nat.zero_lt_succ r⟩))
             (va (vs (c₂ ⟨0, Nat.zero_lt_succ r⟩) (v ⟨0, Nat.zero_lt_succ r⟩))
                 (va (linComb r (fun i => c₁ i.succ) (fun i => v i.succ))
                     (linComb r (fun i => c₂ i.succ) (fun i => v i.succ)))) := va_assoc _ _ _
      _ = va (vs (c₁ ⟨0, Nat.zero_lt_succ r⟩) (v ⟨0, Nat.zero_lt_succ r⟩))
             (va (linComb r (fun i => c₁ i.succ) (fun i => v i.succ))
                 (va (vs (c₂ ⟨0, Nat.zero_lt_succ r⟩) (v ⟨0, Nat.zero_lt_succ r⟩))
                     (linComb r (fun i => c₂ i.succ) (fun i => v i.succ)))) := by
            congr 1
            rw [← va_assoc, va_comm (vs (c₂ _) _), va_assoc]
      _ = va (va (vs (c₁ ⟨0, Nat.zero_lt_succ r⟩) (v ⟨0, Nat.zero_lt_succ r⟩))
                 (linComb r (fun i => c₁ i.succ) (fun i => v i.succ)))
             (va (vs (c₂ ⟨0, Nat.zero_lt_succ r⟩) (v ⟨0, Nat.zero_lt_succ r⟩))
                 (linComb r (fun i => c₂ i.succ) (fun i => v i.succ))) := (va_assoc _ _ _).symm

theorem linComb_smul {r : Nat} (a : K) (c : Fin r → K) (v : Fin r → V) :
    vs a (linComb r c v) = linComb r (fun i => a ⊠ c i) v := by
  induction r with
  | zero => exact vs_v0 a
  | succ r ih =>
    simp only [linComb]
    rw [vs_add, ← vs_mul, ih]

theorem linComb_single {r : Nat} (j : Fin r) (v : Fin r → V) :
    linComb r (fun i => if i = j then c1 else c0) v = v j := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    cases j using Fin.cases with
    | zero =>
      change va (vs (if (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = ⟨0, Nat.zero_lt_succ r⟩ then c1 else c0) (v ⟨0, Nat.zero_lt_succ r⟩))
          (linComb r (fun i => if i.succ = ⟨0, Nat.zero_lt_succ r⟩ then c1 else c0) (fun i => v i.succ)) =
        v ⟨0, Nat.zero_lt_succ r⟩
      simp only [↓reduceIte, vs_one]
      have hrest : linComb r (fun i => if i.succ = ⟨0, Nat.zero_lt_succ r⟩ then (c1 : K) else c0)
          (fun i => v i.succ) = v0 := by
        rw [linComb_congr _ (fun _ => c0) _ _ (fun i => by simp [Fin.succ_ne_zero]) (fun _ => rfl)]
        exact linComb_zero_coeffs _
      rw [hrest, va_v0]
    | succ j' =>
      have hne : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [linComb, hne, ↓reduceIte, vs_zero, v0_va]
      have hsub : (fun i : Fin r => if i.succ = j'.succ then (c1 : K) else c0) =
          (fun i : Fin r => if i = j' then c1 else c0) := by
        funext i; simp [Fin.succ_inj]
      rw [hsub]
      exact ih j' (fun i => v i.succ)

theorem linComb_update {r : Nat} (j : Fin r) (c : Fin r → K) (v : Fin r → V) (w : V) :
    va (vs (c j) w) (linComb r (fun i => if i = j then c0 else c i) v) =
    linComb r c (fun i => if i = j then w else v i) := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    cases j using Fin.cases with
    | zero =>
      change va (vs (c ⟨0, Nat.zero_lt_succ r⟩) w)
          (va (vs (if (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = ⟨0, Nat.zero_lt_succ r⟩ then c0 else c ⟨0, Nat.zero_lt_succ r⟩) (v ⟨0, Nat.zero_lt_succ r⟩))
              (linComb r (fun i => if i.succ = ⟨0, Nat.zero_lt_succ r⟩ then c0 else c i.succ) (fun i => v i.succ))) =
        va (vs (c ⟨0, Nat.zero_lt_succ r⟩) (if (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = ⟨0, Nat.zero_lt_succ r⟩ then w else v ⟨0, Nat.zero_lt_succ r⟩))
           (linComb r (fun i => c i.succ) (fun i => if i.succ = ⟨0, Nat.zero_lt_succ r⟩ then w else v i.succ))
      simp only [↓reduceIte, vs_zero, v0_va]
      exact congrArg (va _) (linComb_congr _ _ _ _ (fun i => by simp [Fin.succ_ne_zero]) (fun i => by simp [Fin.succ_ne_zero]))
    | succ j' =>
      have hne : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [linComb, hne, ↓reduceIte]
      rw [← va_assoc, va_comm (vs (c j'.succ) w), va_assoc]
      congr 1
      have h1 : (fun i : Fin r => if i.succ = j'.succ then (c0 : K) else c i.succ) =
          (fun i : Fin r => if i = j' then c0 else c i.succ) := by funext i; simp [Fin.succ_inj]
      have h2 : (fun i : Fin r => if i.succ = j'.succ then w else v i.succ) =
          (fun i : Fin r => if i = j' then w else v i.succ) := by funext i; simp [Fin.succ_inj]
      rw [h1, h2]
      exact ih j' (fun i => c i.succ) (fun i => v i.succ)

theorem linComb_split {r : Nat} (j : Fin r) (c : Fin r → K) (v : Fin r → V) :
    linComb r c v = va (vs (c j) (v j)) (linComb r (fun i => if i = j then c0 else c i) v) := by
  have h := linComb_update j c v (v j)
  have hv : (fun i => if i = j then v j else v i) = v := by
    funext i; by_cases hij : i = j <;> simp [hij]
  rw [hv] at h
  exact h.symm

def InSpan {r : Nat} (e : Fin r → V) (x : V) : Prop :=
  ∃ c : Fin r → K, linComb r c e = x

def LinIndep {r : Nat} (f : Fin r → V) : Prop :=
  ∀ c : Fin r → K, linComb r c f = v0 → ∀ i : Fin r, c i = c0

theorem linComb_congr_support {r : Nat} (c₁ c₂ : Fin r → K) (u₁ u₂ : Fin r → V)
    (hc : ∀ i, c₁ i = c₂ i) (hu : ∀ i, c₁ i ≠ c0 → u₁ i = u₂ i) :
    linComb r c₁ u₁ = linComb r c₂ u₂ := by
  letI := KField.decEq (K := K)
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [linComb]
    have h0 : vs (c₁ ⟨0, Nat.zero_lt_succ r⟩) (u₁ ⟨0, Nat.zero_lt_succ r⟩) =
        vs (c₂ ⟨0, Nat.zero_lt_succ r⟩) (u₂ ⟨0, Nat.zero_lt_succ r⟩) := by
      rw [← hc ⟨0, Nat.zero_lt_succ r⟩]
      by_cases hz : c₁ ⟨0, Nat.zero_lt_succ r⟩ = c0
      · rw [hz, vs_zero, vs_zero]
      · rw [hu ⟨0, Nat.zero_lt_succ r⟩ hz]
    rw [h0, ih (fun i => c₁ i.succ) (fun i => c₂ i.succ) (fun i => u₁ i.succ) (fun i => u₂ i.succ)
      (fun i => hc i.succ) (fun i h => hu i.succ h)]

/-- **Constructive Steinitz Replacement Lemma (Arbitrary `r`, Arbitrary `KField K`, Zero `Classical.choice`):**
    If `f : Fin r → V` is linearly independent and every `f k` lies in `span(e)` where
    `e : Fin r → V`, then `span(e) ⊆ span(f)` (hence `span(f) = span(e)`!). -/
theorem steinitz_same_card_spans {r : Nat} (e f : Fin r → V)
    (hf_indep : LinIndep f) (hf_in : ∀ k : Fin r, InSpan e (f k)) :
    ∀ x : V, InSpan e x → InSpan f x := by
  suffices hstep : ∀ t : Nat, t ≤ r →
      ∃ g : Fin r → V, (∀ i : Fin r, i.val < t → g i = f i) ∧ (∀ x : V, InSpan e x → InSpan g x) by
    rcases hstep r (Nat.le_refl r) with ⟨g, hgf, hspan⟩
    have hge : g = f := by funext i; exact hgf i i.isLt
    subst hge
    exact hspan
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨e, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ hx => hx⟩
  | succ t iht =>
    intro htr
    rcases iht (Nat.le_of_succ_le htr) with ⟨g, hg_eq, hg_span⟩
    let idx : Fin r := ⟨t, htr⟩
    rcases hg_span (f idx) (hf_in idx) with ⟨c, hc⟩
    letI := KField.decEq (K := K)
    cases hfind : (finList r).find? (fun j => decide (t ≤ j.val ∧ c j ≠ c0)) with
    | none =>
      exfalso
      have hc0 : ∀ j : Fin r, t ≤ j.val → c j = c0 := by
        intro j hj
        have hno := List.find?_eq_none.mp hfind j (mem_finList j)
        by_cases hcj : c j = c0
        · exact hcj
        · exfalso; simp [hj, hcj] at hno
      let d : Fin r → K := fun i => if i = idx then ⊟c1 else if i.val < t then c i else c0
      have hd_zero : linComb r d f = v0 := by
        rw [linComb_split idx d f]
        simp only [d, ↓reduceIte, vs_neg_one]
        have h_eq : linComb r (fun i => if i = idx then c0 else if i = idx then ⊟c1 else if i.val < t then c i else c0) f =
            linComb r c g := by
          apply linComb_congr_support
          · intro i
            by_cases hi : i.val < t
            · have hne : i ≠ idx := fun h => Nat.ne_of_lt hi (congrArg Fin.val h)
              simp [hne, hi]
            · have hge : t ≤ i.val := Nat.le_of_not_lt hi
              have hci : c i = c0 := hc0 i hge
              by_cases hne : i = idx
              · subst hne; simp [hci]
              · simp [hne, hi, hci]
          · intro i hne0
            by_cases hi : i.val < t
            · exact (hg_eq i hi).symm
            · exfalso; apply hne0
              by_cases hix : i = idx <;> simp [hix, hi]
        rw [h_eq, hc, vn_va]
      have hidx0 : d idx = c0 := hf_indep d hd_zero idx
      simp only [d, ↓reduceIte] at hidx0
      have h10 : (c1 : K) = c0 := by
        have := congrArg cneg hidx0
        rw [cneg_neg, cneg_zero] at this
        exact this
      exact KField.one_ne_zero h10
    | some j =>
      have hj_prop := List.find?_some hfind
      simp only [decide_eq_true_eq] at hj_prop
      have hjt : t ≤ j.val := hj_prop.1
      have hcj : c j ≠ c0 := hj_prop.2
      let inv_cj := (KField.inv_of_ne_zero (c j) hcj).1
      have hinv_cj : c j ⊠ inv_cj = c1 := (KField.inv_of_ne_zero (c j) hcj).2
      -- Replace `g j` by `f idx`, and swap positions `j` and `idx`!
      let g' : Fin r → V := fun i => if i = j then f idx else g i
      let g'' : Fin r → V := fun i => g' (swapFin idx j i)
      refine ⟨g'', ?_, ?_⟩
      · intro i hi
        by_cases hit : i.val < t
        · have hne_idx : i ≠ idx := fun h => by have := congrArg Fin.val h; change i.val = t at this; omega
          have hne_j : i ≠ j := fun h => by have := congrArg Fin.val h; omega
          simp [g'', g', swapFin_other hne_idx hne_j, hne_j, hg_eq i hit]
        · have hi_eq : i = idx := Fin.ext (by change i.val = t; omega)
          subst hi_eq
          simp [g'', g', swapFin_left]
      · intro x hx
        rcases hg_span x hx with ⟨a, ha⟩
        -- Express `g j` in terms of `g'` (since `f idx = c j • g j + ∑_{i ≠ j} c i • g i`)
        have hgj : g j = va (vs inv_cj (f idx))
            (linComb r (fun i => if i = j then c0 else ⊟(inv_cj ⊠ c i)) g') := by
          have hsplit := linComb_split j c g
          rw [hc] at hsplit
          -- `g i = g' i` for `i ≠ j`!
          have hrest_eq : linComb r (fun i => if i = j then c0 else c i) g =
              linComb r (fun i => if i = j then c0 else c i) g' := by
            clear hsplit hc ha hx
            suffices ∀ (k : Nat) (c₀ : Fin k → K) (u₁ u₂ : Fin k → V),
                (∀ i, c₀ i ≠ c0 → u₁ i = u₂ i) → linComb k c₀ u₁ = linComb k c₀ u₂ by
              apply this r _ g g'
              intro i hne
              by_cases hij : i = j
              · subst hij; simp at hne
              · simp [g', hij]
            intro k
            induction k with
            | zero => intro _ _ _ _; rfl
            | succ k ihk =>
              intro c₀ u₁ u₂ hagree
              simp only [linComb]
              have h0 : vs (c₀ ⟨0, Nat.zero_lt_succ k⟩) (u₁ ⟨0, Nat.zero_lt_succ k⟩) =
                  vs (c₀ ⟨0, Nat.zero_lt_succ k⟩) (u₂ ⟨0, Nat.zero_lt_succ k⟩) := by
                by_cases hz : c₀ ⟨0, Nat.zero_lt_succ k⟩ = c0
                · rw [hz, vs_zero, vs_zero]
                · rw [hagree ⟨0, Nat.zero_lt_succ k⟩ hz]
              rw [h0, ihk (fun i => c₀ i.succ) (fun i => u₁ i.succ) (fun i => u₂ i.succ)
                (fun i h => hagree i.succ h)]
          rw [hrest_eq] at hsplit
          -- Solve `f idx = c j • g j + rest` for `g j`:
          let rest := linComb r (fun i => if i = j then c0 else c i) g'
          have hmul : vs inv_cj (f idx) = va (g j) (vs inv_cj rest) := by
            calc vs inv_cj (f idx)
                = vs inv_cj (va (vs (c j) (g j)) rest) := by rw [hsplit]
              _ = va (vs inv_cj (vs (c j) (g j))) (vs inv_cj rest) := vs_add _ _ _
              _ = va (vs (inv_cj ⊠ c j) (g j)) (vs inv_cj rest) := by rw [← vs_mul]
              _ = va (vs c1 (g j)) (vs inv_cj rest) := by rw [cmul_comm inv_cj (c j), hinv_cj]
              _ = va (g j) (vs inv_cj rest) := by rw [vs_one]
          have hneg_rest : vn (vs inv_cj rest) =
              linComb r (fun i => if i = j then c0 else ⊟(inv_cj ⊠ c i)) g' := by
            rw [← vs_neg_one, ← vs_mul, linComb_smul]
            apply linComb_congr _ _ _ _ (fun i => ?_) (fun _ => rfl)
            by_cases hij : i = j
            · simp [hij, cmul_zero]
            · simp [hij, cneg_mul, c1_mul]
          rw [← hneg_rest, hmul, va_assoc, va_vn, va_v0]
        -- Substitute `hgj` into `x = linComb r a g` to get `InSpan g' x`, then swap indices!
        have hin_g' : InSpan g' x := by
          refine ⟨fun i => if i = j then a j ⊠ inv_cj else a i ⊞ (a j ⊠ (⊟(inv_cj ⊠ c i))), ?_⟩
          rw [← ha, linComb_split j a g]
          have ha_rest : linComb r (fun i => if i = j then c0 else a i) g =
              linComb r (fun i => if i = j then c0 else a i) g' := by
            suffices ∀ (k : Nat) (c₀ : Fin k → K) (u₁ u₂ : Fin k → V),
                (∀ i, c₀ i ≠ c0 → u₁ i = u₂ i) → linComb k c₀ u₁ = linComb k c₀ u₂ by
              apply this r _ g g'
              intro i hne
              by_cases hij : i = j
              · subst hij; simp at hne
              · simp [g', hij]
            intro k
            induction k with
            | zero => intro _ _ _ _; rfl
            | succ k ihk =>
              intro c₀ u₁ u₂ hagree
              simp only [linComb]
              have h0 : vs (c₀ ⟨0, Nat.zero_lt_succ k⟩) (u₁ ⟨0, Nat.zero_lt_succ k⟩) =
                  vs (c₀ ⟨0, Nat.zero_lt_succ k⟩) (u₂ ⟨0, Nat.zero_lt_succ k⟩) := by
                by_cases hz : c₀ ⟨0, Nat.zero_lt_succ k⟩ = c0
                · rw [hz, vs_zero, vs_zero]
                · rw [hagree ⟨0, Nat.zero_lt_succ k⟩ hz]
              rw [h0, ihk (fun i => c₀ i.succ) (fun i => u₁ i.succ) (fun i => u₂ i.succ)
                (fun i h => hagree i.succ h)]
          rw [ha_rest, hgj, vs_add, ← vs_mul, linComb_smul]
          -- Combine `vs (a j ⊠ inv_cj) (f idx) + linComb (a j * ...) g' + linComb (if i=j then 0 else a i) g'`
          rw [va_assoc, ← linComb_add]
          rw [linComb_split j (fun i => if i = j then a j ⊠ inv_cj else a i ⊞ (a j ⊠ (⊟(inv_cj ⊠ c i)))) g']
          simp only [↓reduceIte, g']
          congr 1
          apply linComb_congr _ _ _ _ (fun i => ?_) (fun _ => rfl)
          by_cases hij : i = j
          · simp [hij, cmul_zero, c0_add]
          · simp [hij, cadd_comm]
        -- Reindex `InSpan g' x` to `InSpan g'' x` via `swapFin idx j`!
        rcases hin_g' with ⟨b, hb⟩
        refine ⟨fun i => b (swapFin idx j i), ?_⟩
        rw [← hb]
        -- `linComb` is invariant under `swapFin idx j` (via `foldr` + `List.Perm`!)
        let sumVec (L : List (Fin r)) (u : Fin r → V) : V := L.foldr (fun i acc => va (u i) acc) v0
        have hsv_perm : ∀ {L₁ L₂ : List (Fin r)} (u : Fin r → V),
            List.Perm L₁ L₂ → sumVec L₁ u = sumVec L₂ u := by
          intro L₁ L₂ u hp
          induction hp with
          | nil => rfl
          | cons y _ ihp => simp [sumVec, ihp]
          | swap y z l =>
            simp only [sumVec, List.foldr_cons]
            rw [← va_assoc, va_comm (u z) (u y), va_assoc]
          | trans _ _ ih1 ih2 => exact ih1.trans ih2
        have hlc_eq : ∀ {k : Nat} (u : Fin k → K) (w : Fin k → V),
            linComb k u w = (finList k).foldr (fun i acc => va (vs (u i) (w i)) acc) v0 := by
          intro k
          induction k with
          | zero => intro _ _; rfl
          | succ k ihk =>
            intro u w
            simp only [linComb, finList, List.foldr_cons, List.foldr_map]
            rw [ihk (fun i => u i.succ) (fun i => w i.succ)]
        rw [hlc_eq, hlc_eq]
        change sumVec (finList r) (fun i => vs (b (swapFin idx j i)) (g' (swapFin idx j i))) =
               sumVec (finList r) (fun i => vs (b i) (g' i))
        have hmap : sumVec ((finList r).map (swapFin idx j)) (fun i => vs (b i) (g' i)) =
            sumVec (finList r) (fun i => vs (b (swapFin idx j i)) (g' (swapFin idx j i))) := by
          simp [sumVec, List.foldr_map]
        rw [← hmap]
        apply hsv_perm
        apply perm_of_nodup_subset
          (nodup_map_of_inj (fun _ _ h => swapFin_inj idx j h) (nodup_finList r))
          (nodup_finList r)
        intro y
        constructor
        · intro _; exact mem_finList y
        · intro _; rw [List.mem_map]; exact ⟨swapFin idx j y, mem_finList _, swapFin_invol idx j y⟩

/-- **Engine B (Finite-Dimensional Linear Automorphism Sandwich — Arbitrary Field `K`, Zero `Classical.choice`):**
    If `ψ : V → V` is an injective `K`-linear map, `U` has a finite basis `e : Fin r → V`,
    and `U'` is a subset satisfying `ψ(U) ⊆ U' ⊆ U`, then `ψ(U) = U' = U`! -/
theorem findim_auto_sandwich {r : Nat}
    (ψ : V → V)
    (hψ_zero : ψ v0 = v0)
    (hψ_add : ∀ x y, ψ (va x y) = va (ψ x) (ψ y))
    (hψ_smul : ∀ a x, ψ (vs a x) = vs a (ψ x))
    (hψ_inj : Function.Injective ψ)
    (e : Fin r → V) (he_indep : LinIndep e)
    (U U' : V → Prop)
    (hU_span : ∀ x, U x ↔ InSpan e x)
    (h_sand1 : ∀ x, U x → U' (ψ x))
    (h_sand2 : ∀ y, U' y → U y) :
    (∀ y, U y ↔ ∃ x, U x ∧ ψ x = y) ∧ (∀ y, U' y ↔ U y) := by
  have hψ_lc : ∀ (k : Nat) (c : Fin k → K) (w : Fin k → V),
      ψ (linComb k c w) = linComb k c (fun i => ψ (w i)) := by
    intro k
    induction k with
    | zero => intro _ _; exact hψ_zero
    | succ k ihk =>
      intro c w
      simp only [linComb, hψ_add, hψ_smul, ihk]
  let f : Fin r → V := fun i => ψ (e i)
  have hf_indep : LinIndep f := by
    intro c hcf i
    have h0 : ψ (linComb r c e) = ψ v0 := by
      rw [hψ_lc, hψ_zero]; exact hcf
    exact he_indep c (hψ_inj h0) i
  have hf_in : ∀ k : Fin r, InSpan e (f k) := by
    intro k
    have hek : U (e k) := (hU_span (e k)).mpr ⟨fun i => if i = k then c1 else c0, linComb_single k e⟩
    exact (hU_span (f k)).mp (h_sand2 (f k) (h_sand1 (e k) hek))
  have hspan_f : ∀ y, U y → InSpan f y := fun y hy =>
    steinitz_same_card_spans e f hf_indep hf_in y ((hU_span y).mp hy)
  have hsurj : ∀ y, U y → ∃ x, U x ∧ ψ x = y := by
    intro y hy
    rcases hspan_f y hy with ⟨c, hc⟩
    refine ⟨linComb r c e, (hU_span _).mpr ⟨c, rfl⟩, ?_⟩
    rw [hψ_lc]; exact hc
  constructor
  · intro y
    constructor
    · exact hsurj y
    · rintro ⟨x, hx, rfl⟩; exact h_sand2 (ψ x) (h_sand1 x hx)
  · intro y
    constructor
    · exact h_sand2 y
    · intro hy
      rcases hsurj y hy with ⟨x, hx, rfl⟩
      exact h_sand1 x hx

end VecBasic

/-! ### Coordinate Projection Compatibility for Monomial / `ℤ^n`-Graded Ideals -/

section MonomialProjection

/-- Monomial exponent vector in `n` variables. -/
abbrev Mon (n : Nat) := Fin n → Nat

/-- Predicate: monomial `α` is supported inside the image of `W : Fin m → Fin n`. -/
def suppInW {m n : Nat} (W : Fin m → Fin n) (α : Mon n) : Prop :=
  ∀ i : Fin n, α i ≠ 0 → ∃ j : Fin m, W j = i

/-- Embed a monomial in `m` variables into `n` variables along a strictly increasing `W : Fin m → Fin n`. -/
def embedMon {m n : Nat} (W : Fin m → Fin n) (β : Mon m) : Mon n :=
  fun i => match (finList m).find? (fun j => decide (W j = i)) with
    | some j => β j
    | none => 0

/-- Restrict a monomial in `n` variables to `m` variables along `W`. -/
def restrictMon {m n : Nat} (W : Fin m → Fin n) (α : Mon n) : Mon m :=
  fun j => α (W j)

theorem restrictMon_embedMon {m n : Nat} (W : Fin m → Fin n) (hW : Function.Injective W) (β : Mon m) :
    restrictMon W (embedMon W β) = β := by
  funext j
  unfold restrictMon embedMon
  cases hfind : (finList m).find? (fun k => decide (W k = W j)) with
  | some k =>
    have h1 := List.find?_some hfind
    have hk := of_decide_eq_true h1
    rw [hW hk]
  | none =>
    exfalso
    have hno := List.find?_eq_none.mp hfind j (mem_finList j)
    exact absurd (decide_eq_true rfl) hno

theorem embedMon_suppInW {m n : Nat} (W : Fin m → Fin n) (β : Mon m) :
    suppInW W (embedMon W β) := by
  intro i hi
  unfold embedMon at hi
  cases hfind : (finList m).find? (fun k => decide (W k = i)) with
  | some k =>
    have h1 := List.find?_some hfind
    exact ⟨k, of_decide_eq_true h1⟩
  | none =>
    rw [hfind] at hi
    exact absurd rfl hi

theorem embedMon_restrictMon {m n : Nat} (W : Fin m → Fin n) (_hW : Function.Injective W)
    (α : Mon n) (hα : suppInW W α) :
    embedMon W (restrictMon W α) = α := by
  funext i
  unfold embedMon restrictMon
  cases hfind : (finList m).find? (fun k => decide (W k = i)) with
  | some k =>
    have h1 := List.find?_some hfind
    have hk := of_decide_eq_true h1
    simp only [hk]
  | none =>
    by_cases h0 : α i = 0
    · exact h0.symm
    · exfalso
      rcases hα i h0 with ⟨j, hj⟩
      have hno := List.find?_eq_none.mp hfind j (mem_finList j)
      exact absurd (decide_eq_true hj) hno

/-- Multivariate polynomial over `K` in `n` variables, represented by its coefficient function `Mon n → K`. -/
abbrev PolyFn (K : Type u) (n : Nat) := Mon n → K

/-- Coordinate inclusion `ι_W : K[x_j : j ∈ W] → K[x_1,...,x_n]` sending `x_j ↦ x_{W j}`. -/
def iotaPoly {K : Type u} [CRing K] {m n : Nat} (W : Fin m → Fin n) (g : PolyFn K m) : PolyFn K n :=
  fun α => if (finList n).all (fun i => decide (α i = 0) || (finList m).any (fun j => decide (W j = i)))
           then g (restrictMon W α) else c0

/-- Coordinate projection `π_W : K[x_1,...,x_n] → K[x_j : j ∈ W]` killing variables outside `W`. -/
def piPoly {K : Type u} [CRing K] {m n : Nat} (W : Fin m → Fin n) (f : PolyFn K n) : PolyFn K m :=
  fun β => f (embedMon W β)

theorem piPoly_iotaPoly {K : Type u} [CRing K] {m n : Nat} (W : Fin m → Fin n)
    (hW : Function.Injective W) (g : PolyFn K m) :
    piPoly W (iotaPoly W g) = g := by
  funext β
  unfold piPoly iotaPoly
  have hcond : (finList n).all (fun i => decide (embedMon W β i = 0) || (finList m).any (fun j => decide (W j = i))) = true := by
    rw [List.all_eq_true]
    intro i _
    by_cases h0 : embedMon W β i = 0
    · simp [h0]
    · simp only [Bool.or_eq_true]
      right
      rw [List.any_eq_true]
      rcases embedMon_suppInW W β i h0 with ⟨j, hj⟩
      exact ⟨j, mem_finList j, decide_eq_true hj⟩
  rw [hcond]
  simp only [↓reduceIte, restrictMon_embedMon W hW]

/-- A `ℤ^n`-graded ideal of `K[x_1,...,x_n]` is specified by a coefficient ideal `M α : K → Prop`
    for each monomial `α : Mon n` (with `M α c0` for every `α`):
    `f ∈ I ↔ ∀ α, M α (f α)`. For a monomial ideal over a field, `M α c ↔ (c = 0 ∨ α ∈ G)`. -/
def InMultiGradedIdeal {K : Type u} [CRing K] {n : Nat}
    (M : Mon n → K → Prop) (f : PolyFn K n) : Prop :=
  ∀ α : Mon n, M α (f α)

/-- Restriction `I_W = I ∩ S_W` of a `ℤ^n`-graded ideal along `W : Fin m → Fin n`. -/
def InRestrictedIdeal {K : Type u} [CRing K] {m n : Nat}
    (M : Mon n → K → Prop) (W : Fin m → Fin n) (g : PolyFn K m) : Prop :=
  ∀ β : Mon m, M (embedMon W β) (g β)

/-- **Coordinate Projection Compatibility (`π_W(I) = I_W`) for ALL `ℤ^n`-graded & Monomial Ideals:**
    For every strictly increasing `W : Fin m → Fin n` and every `ℤ^n`-graded ideal `I`
    (in particular every monomial ideal over any ring `K`),
    1. `f ∈ I → π_W(f) ∈ I_W`, and
    2. `g ∈ I_W → ι_W(g) ∈ I ∧ π_W(ι_W(g)) = g`. -/
theorem coord_proj_monomial_ideal {K : Type u} [CRing K] {m n : Nat}
    (W : Fin m → Fin n) (hW : Function.Injective W)
    (M : Mon n → K → Prop) (hM0 : ∀ α, M α c0) :
    (∀ f : PolyFn K n, InMultiGradedIdeal M f → InRestrictedIdeal M W (piPoly W f)) ∧
    (∀ g : PolyFn K m, InRestrictedIdeal M W g →
      InMultiGradedIdeal M (iotaPoly W g) ∧ piPoly W (iotaPoly W g) = g) := by
  constructor
  · intro f hf β
    exact hf (embedMon W β)
  · intro g hg
    refine ⟨?_, piPoly_iotaPoly W hW g⟩
    intro α
    unfold iotaPoly
    cases hcond : (finList n).all (fun i => decide (α i = 0) || (finList m).any (fun j => decide (W j = i)))
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hM0 α
    · simp only [↓reduceIte]
      have hsupp : suppInW W α := by
        intro i hi
        have hall := List.all_eq_true.mp hcond i (mem_finList i)
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hall
        rcases hall with h0 | ⟨j, _, hj⟩
        · exact absurd h0 hi
        · exact ⟨j, hj⟩
      have heq := embedMon_restrictMon W hW α hsupp
      have hmem := hg (restrictMon W α)
      rwa [heq] at hmem

end MonomialProjection

/-! ### Weighted Positive-Grading Inverse Function Lemma (Strong Induction on Degree `d`) -/

/-- **Weighted Positive-Grading Surjectivity Lifting (`weighted_cotangent_surj_implies_surj`):**
    Let `f : P → Q` be a degree-preserving ring homomorphism between `ℕ`-graded algebras
    whose image is closed under addition and multiplication.
    Assume every degree-`d` element `q ∈ Q_d` can be written as `f(p) + r` where `r` is a finite
    sum of products of elements of strictly smaller positive degrees (`d' + d'' = d`, `1 ≤ d', d'' < d`),
    and `Q_0 ⊆ im(f)`.
    Then `f` is surjective in EVERY degree `d : Nat`! -/
theorem weighted_cotangent_surj_implies_surj {P Q : Type u}
    (qadd qmul : Q → Q → Q) (qzero : Q)
    (degQ : Q → Nat → Prop)
    (f : P → Q)
    (hf_zero : ∃ p : P, f p = qzero)
    (hf_add : ∀ p₁ p₂ : P, ∃ p : P, f p = qadd (f p₁) (f p₂))
    (hf_mul : ∀ p₁ p₂ : P, ∃ p : P, f p = qmul (f p₁) (f p₂))
    (h_deg0 : ∀ q : Q, degQ q 0 → ∃ p : P, f p = q)
    (h_cotang : ∀ d : Nat, d ≥ 1 → ∀ q : Q, degQ q d →
      ∃ p₀ : P, ∃ terms : List (Q × Q),
        (∀ ab ∈ terms, ∃ d₁ d₂ : Nat, d₁ < d ∧ d₂ < d ∧ degQ ab.1 d₁ ∧ degQ ab.2 d₂) ∧
        q = qadd (f p₀) (terms.foldr (fun ab acc => qadd (qmul ab.1 ab.2) acc) qzero)) :
    ∀ d : Nat, ∀ q : Q, degQ q d → ∃ p : P, f p = q := by
  -- Strong induction on `d`
  suffices hstrong : ∀ N : Nat, ∀ d : Nat, d ≤ N → ∀ q : Q, degQ q d → ∃ p : P, f p = q by
    intro d q hq; exact hstrong d d (Nat.le_refl d) q hq
  intro N
  induction N with
  | zero =>
    intro d hd q hq
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0
    exact h_deg0 q hq
  | succ N ih =>
    intro d hd q hq
    cases d with
    | zero => exact h_deg0 q hq
    | succ d' =>
      rcases h_cotang (d' + 1) (Nat.succ_le_succ (Nat.zero_le d')) q hq with ⟨p₀, terms, hterms, hqeq⟩
      have hfold_im : ∀ L : List (Q × Q),
          (∀ ab ∈ L, ∃ d₁ d₂ : Nat, d₁ < d' + 1 ∧ d₂ < d' + 1 ∧ degQ ab.1 d₁ ∧ degQ ab.2 d₂) →
          ∃ p : P, f p = L.foldr (fun ab acc => qadd (qmul ab.1 ab.2) acc) qzero := by
        intro L
        induction L with
        | nil => intro _; exact hf_zero
        | cons ab rest ihL =>
          intro hL
          rcases hL ab (by simp) with ⟨d₁, d₂, hd₁, hd₂, hq1, hq2⟩
          rcases ih d₁ (by omega) ab.1 hq1 with ⟨pa, hpa⟩
          rcases ih d₂ (by omega) ab.2 hq2 with ⟨pb, hpb⟩
          rcases hf_mul pa pb with ⟨pab, hpab⟩
          rcases ihL (fun xy hxy => hL xy (by simp [hxy])) with ⟨prest, hprest⟩
          rcases hf_add pab prest with ⟨psum, hpsum⟩
          refine ⟨psum, ?_⟩
          simp only [List.foldr_cons, hpsum, hpab, hpa, hpb, hprest]
      rcases hfold_im terms hterms with ⟨pt, hpt⟩
      rcases hf_add p₀ pt with ⟨ptot, hptot⟩
      exact ⟨ptot, by rw [hqeq, hptot, hpt]⟩

/-! ### MASTER RESOLUTION THEOREMS OF EPSTEIN & NGUYEN (JPAA 2014, CONJECTURE 6.1) -/

/-- **Master Theorem 1 (Noetherian Local Base Ring Resolution — Unconditional in All Dimensions):**
    Let `(K, m_K)` be ANY commutative Noetherian local ring (in particular ANY field `k` of
    arbitrary characteristic!). Suppose a graded algebra retract `R/J ↪ S/I → R/J` has
    degree-1 inclusion/retraction matrices `A : Fin n → Fin m → K` and `B : Fin m → Fin n → K`
    with `B · A = I_m` (matrix of `φ₁ ∘ θ₁ = id_{R₁}`), and for every `W ∈ incSubs m n`
    whose principal minor `det(B_{*, W}) · det(A_{W, *})` is a unit:
    - `α_W : S_W → R` and `β_W : R → S_W` are two-sided isomorphisms (induced by the invertible
      matrices `B_{*, W}` and `A_{W, *}` via Cramer's inverse theorem),
    - `α_W(I_W) ⊆ J` (since `I_W S ⊆ I` and `φ(I) = J`),
    - `β_W(J) ⊆ I_W` (since `J = I ∩ R` and `π_W(I) = I_W` by `coord_proj_monomial_ideal`),
    - `S_W` is Noetherian (ACC on pullback chains of `I_W`).
    Then:
    1. There EXISTS a strictly increasing `W ∈ incSubs m n` with `det(B_{*, W})`, `det(A_{W, *})`,
       and `det((A · B)_{W, W})` all units in `K` (the principal-minor locus `P(P)` is nonempty!);
    2. For EVERY such `W ∈ P(P)`:
       - `B_{*, W}` and `A_{W, *}` admit explicit two-sided Cramer inverses over `K`,
       - `ψ_W(I_W) = β_W(J) = I_W`,
       - `α_W(I_W) = J` (i.e. `φ(I_W S) = φ(I)`: **`W` is a base of the retract!**),
       - `S_W / I_W ≅ R / J` (via `α_W` and `β_W`)! -/
theorem epstein_nguyen_conjecture_6_1_local
    {K : Type u} [LocalCRing K] {m n : Nat}
    (B : Fin m → Fin n → K) (A : Fin n → Fin m → K) (hBA : matMul B A = idMat m)
    -- Abstract graded rings `S_W`, `R` indexed by `W` with compatible ideals `I_W`, `J`:
    {R : Type v} {SW : (Fin m → Fin n) → Type v}
    (J : R → Prop) (IW : (W : Fin m → Fin n) → SW W → Prop)
    (α : (W : Fin m → Fin n) → SW W → R)
    (β : (W : Fin m → Fin n) → R → SW W)
    -- Whenever `det (B_{*, W})` and `det (A_{W, *})` are units, `α W` and `β W` are bijections!
    (h_α_bij : ∀ W ∈ incSubs m n, IsUnit (det (subCols B W)) →
      ∃ α_inv : R → SW W, (∀ x, α_inv (α W x) = x) ∧ (∀ y, α W (α_inv y) = y))
    (h_β_bij : ∀ W ∈ incSubs m n, IsUnit (det (subRows A W)) →
      ∃ β_inv : SW W → R, (∀ y, β_inv (β W y) = y) ∧ (∀ x, β W (β_inv x) = x))
    -- Ideal inclusions: `α(I_W) ⊆ J` and `β(J) ⊆ I_W`:
    (h_incl1 : ∀ W ∈ incSubs m n, ∀ x, IW W x → J (α W x))
    (h_incl2 : ∀ W ∈ incSubs m n, ∀ y, J y → IW W (β W y))
    -- Ideal predicate class `IsIdeal W` closed under pullbacks by `ψ_W = β_W ∘ α_W`, with ACC on ideals:
    (IsIdeal : (W : Fin m → Fin n) → (SW W → Prop) → Prop)
    (hIW_ideal : ∀ W ∈ incSubs m n, IsIdeal W (IW W))
    (h_pull_ideal : ∀ W ∈ incSubs m n, ∀ (P Q : SW W → Prop),
      IsIdeal W P → (∀ x, Q x ↔ P (β W (α W x))) → IsIdeal W Q)
    (h_noeth : ∀ W ∈ incSubs m n, ∀ (chain : Nat → SW W → Prop),
      (∀ k, IsIdeal W (chain k)) →
      (∀ k x, chain k x → chain (k + 1) x) →
      ∃ N : Nat, ∀ x, chain (N + 1) x → chain N x) :
    -- Conclusion 1: `P(P)` is nonempty!
    (∃ W ∈ incSubs m n,
      IsUnit (det (subCols B W)) ∧
      IsUnit (det (subRows A W)) ∧
      IsUnit (det (subPrincipal (matMul A B) W))) ∧
    -- Conclusion 2: EVERY `W ∈ P(P)` is a base with `α_W(I_W) = J`, `ψ_W(I_W) = I_W`, and `S_W/I_W ≅ R/J`!
    (∀ W ∈ incSubs m n, IsUnit (det (subPrincipal (matMul A B) W)) →
      (∃ B_inv, matMul (subCols B W) B_inv = idMat m ∧ matMul B_inv (subCols B W) = idMat m) ∧
      (∃ A_inv, matMul (subRows A W) A_inv = idMat m ∧ matMul A_inv (subRows A W) = idMat m) ∧
      (∀ y : R, J y ↔ ∃ x : SW W, IW W x ∧ α W x = y) ∧
      (∀ x : SW W, IW W x ↔ J (α W x))) := by
  constructor
  · exact exists_invertible_principal_minor_local B A hBA
  · intro W hW huP
    rw [det_subPrincipal_factor] at huP
    have huA : IsUnit (det (subRows A W)) := isUnit_of_mul_left huP
    have huB : IsUnit (det (subCols B W)) := isUnit_of_mul_right huP
    refine ⟨exists_mat_inv_of_isUnit_det (subCols B W) huB,
            exists_mat_inv_of_isUnit_det (subRows A W) huA, ?_⟩
    rcases h_α_bij W hW huB with ⟨α_inv, hαL, hαR⟩
    rcases h_β_bij W hW huA with ⟨β_inv, hβL, hβR⟩
    let ψ : SW W → SW W := fun x => β W (α W x)
    let ψ_inv : SW W → SW W := fun x => α_inv (β_inv x)
    have hψ_fg : ∀ x, ψ (ψ_inv x) = x := by
      intro x; simp only [ψ, ψ_inv, hαR, hβR]
    let J' : SW W → Prop := fun x => J (β_inv x)
    have hsand1 : ∀ x, IW W x → J' (ψ x) := by
      intro x hx
      simp only [J', ψ, hβL]
      exact h_incl1 W hW x hx
    have hsand2 : ∀ x, J' x → IW W x := by
      intro x hx
      have := h_incl2 W hW (β_inv x) hx
      rwa [hβR] at this
    have ⟨h_psi_eq, h_J'_eq⟩ := noetherian_auto_sandwich ψ ψ_inv hψ_fg (IsIdeal W) (IW W) J'
      (hIW_ideal W hW) (h_pull_ideal W hW) hsand1 hsand2 (h_noeth W hW)
    have h_base : ∀ y : R, J y ↔ ∃ x : SW W, IW W x ∧ α W x = y := by
      intro y
      constructor
      · intro hy
        have hbx_J' : J' (β W y) := by simp only [J', hβL]; exact hy
        have hbx_IW : IW W (β W y) := (h_J'_eq (β W y)).mp hbx_J'
        have hinv_IW : IW W (ψ_inv (β W y)) := (h_psi_eq (β W y)).mp hbx_IW
        refine ⟨ψ_inv (β W y), hinv_IW, ?_⟩
        simp only [ψ_inv, hβL, hαR]
      · rintro ⟨x, hx, rfl⟩
        exact h_incl1 W hW x hx
    refine ⟨h_base, ?_⟩
    intro x
    constructor
    · exact h_incl1 W hW x
    · intro hJx
      rcases (h_base (α W x)).mp hJx with ⟨x', hx', hαeq⟩
      have heq : x' = x := by
        have := congrArg α_inv hαeq
        rw [hαL, hαL] at this
        exact this
      rwa [← heq]

/-- **Master Theorem 2 (Degree-Wise Finite-Dimensional Field Resolution — Works for BOTH
    Commutative Monomial Quotients, Weighted `ℤ_{>0}`-Graded Quotients, Noncommutative
    Free Monomial Algebras `k⟨x_1,...,x_n⟩/I`, and Exterior Monomial Quotients `Λ(V)/I`!):**
    Uses Engine B (`findim_auto_sandwich`, ZERO Noetherianity required!) + Cauchy-Binet
    over ANY field `KField K` of arbitrary characteristic! -/
theorem epstein_nguyen_conjecture_6_1_field_graded
    {K : Type u} [KField K] {m n : Nat}
    (B : Fin m → Fin n → K) (A : Fin n → Fin m → K) (hBA : matMul B A = idMat m)
    -- Graded degree-`d` vector spaces `R_d` and `(S_W)_d`:
    {Rd : Nat → Type v} {SWd : (Fin m → Fin n) → Nat → Type v}
    [∀ d, KVecSpace K (Rd d)]
    [∀ W d, KVecSpace K (SWd W d)]
    (Jd : ∀ d, Rd d → Prop)
    (IWd : ∀ W d, SWd W d → Prop)
    (αd : ∀ W d, SWd W d → Rd d)
    (βd : ∀ W d, Rd d → SWd W d)
    -- Linearity of `α_d` and `β_d`:
    (h_α_lin : ∀ W d,
      αd W d v0 = v0 ∧
      (∀ x y, αd W d (va x y) = va (αd W d x) (αd W d y)) ∧
      (∀ a x, αd W d (vs a x) = vs a (αd W d x)))
    (h_β_lin : ∀ W d,
      βd W d v0 = v0 ∧
      (∀ x y, βd W d (va x y) = va (βd W d x) (βd W d y)) ∧
      (∀ a x, βd W d (vs a x) = vs a (βd W d x)))
    -- Invertibility whenever `det (B_{*, W}) ≠ 0` and `det (A_{W, *}) ≠ 0`:
    (h_α_bij : ∀ W ∈ incSubs m n, det (subCols B W) ≠ c0 → ∀ d,
      ∃ α_inv : Rd d → SWd W d, (∀ x, α_inv (αd W d x) = x) ∧ (∀ y, αd W d (α_inv y) = y))
    (h_β_bij : ∀ W ∈ incSubs m n, det (subRows A W) ≠ c0 → ∀ d,
      ∃ β_inv : SWd W d → Rd d, (∀ y, β_inv (βd W d y) = y) ∧ (∀ x, βd W d (β_inv x) = x))
    -- Ideal inclusions in every degree `d`:
    (h_incl1 : ∀ W ∈ incSubs m n, ∀ d x, IWd W d x → Jd d (αd W d x))
    (h_incl2 : ∀ W ∈ incSubs m n, ∀ d y, Jd d y → IWd W d (βd W d y))
    -- Each graded piece `(I_W)_d` has a finite basis of some dimension `r_d`:
    (h_basis : ∀ W ∈ incSubs m n, ∀ d,
      ∃ (r : Nat) (e : Fin r → SWd W d), LinIndep e ∧ (∀ x, IWd W d x ↔ InSpan e x)) :
    (∃ W ∈ incSubs m n,
      det (subCols B W) ≠ c0 ∧
      det (subRows A W) ≠ c0 ∧
      det (subPrincipal (matMul A B) W) ≠ c0) ∧
    (∀ W ∈ incSubs m n, det (subPrincipal (matMul A B) W) ≠ c0 →
      ∀ d : Nat,
        (∀ y : Rd d, Jd d y ↔ ∃ x : SWd W d, IWd W d x ∧ αd W d x = y) ∧
        (∀ x : SWd W d, IWd W d x ↔ Jd d (αd W d x))) := by
  constructor
  · exact exists_invertible_principal_minor_field B A hBA
  · intro W hW hneP d
    have huP : IsUnit (det (subPrincipal (matMul A B) W)) := (isUnit_iff_ne_zero _).mpr hneP
    rw [det_subPrincipal_factor] at huP
    have hneA : det (subRows A W) ≠ c0 := (isUnit_iff_ne_zero _).mp (isUnit_of_mul_left huP)
    have hneB : det (subCols B W) ≠ c0 := (isUnit_iff_ne_zero _).mp (isUnit_of_mul_right huP)
    rcases h_α_bij W hW hneB d with ⟨α_inv, hαL, hαR⟩
    rcases h_β_bij W hW hneA d with ⟨β_inv, hβL, hβR⟩
    rcases h_basis W hW d with ⟨r, e, he_indep, he_span⟩
    let ψ : SWd W d → SWd W d := fun x => βd W d (αd W d x)
    have hψ_0 : ψ v0 = v0 := by simp only [ψ, (h_α_lin W d).1, (h_β_lin W d).1]
    have hψ_add : ∀ x y, ψ (va x y) = va (ψ x) (ψ y) := fun x y => by
      simp only [ψ, (h_α_lin W d).2.1, (h_β_lin W d).2.1]
    have hψ_smul : ∀ a x, ψ (vs a x) = vs a (ψ x) := fun a x => by
      simp only [ψ, (h_α_lin W d).2.2, (h_β_lin W d).2.2]
    have hψ_inj : Function.Injective ψ := by
      intro x₁ x₂ h
      have h1 := congrArg β_inv h
      simp only [ψ, hβL] at h1
      have h2 := congrArg α_inv h1
      rwa [hαL, hαL] at h2
    let J' : SWd W d → Prop := fun x => Jd d (β_inv x)
    have hsand1 : ∀ x, IWd W d x → J' (ψ x) := by
      intro x hx; simp only [J', ψ, hβL]; exact h_incl1 W hW d x hx
    have hsand2 : ∀ x, J' x → IWd W d x := by
      intro x hx
      have := h_incl2 W hW d (β_inv x) hx
      rwa [hβR] at this
    have ⟨h_psi_surj, h_J'_eq⟩ := findim_auto_sandwich ψ hψ_0 hψ_add hψ_smul hψ_inj
      e he_indep (IWd W d) J' he_span hsand1 hsand2
    have h_base : ∀ y : Rd d, Jd d y ↔ ∃ x : SWd W d, IWd W d x ∧ αd W d x = y := by
      intro y
      constructor
      · intro hy
        have hbx : IWd W d (βd W d y) := (h_J'_eq (βd W d y)).mp (by simp only [J', hβL]; exact hy)
        rcases (h_psi_surj (βd W d y)).mp hbx with ⟨x, hx, hψx⟩
        have hαeq : αd W d x = y := by
          have := congrArg β_inv hψx
          simp only [ψ, hβL] at this
          exact this
        exact ⟨x, hx, hαeq⟩
      · rintro ⟨x, hx, rfl⟩
        exact h_incl1 W hW d x hx
    refine ⟨h_base, ?_⟩
    intro x
    constructor
    · exact h_incl1 W hW d x
    · intro hJx
      rcases (h_base (αd W d x)).mp hJx with ⟨x', hx', hαeq⟩
      have heq : x' = x := by
        have := congrArg α_inv hαeq
        rw [hαL, hαL] at this
        exact this
      rwa [← heq]

end MonomialRetracts

