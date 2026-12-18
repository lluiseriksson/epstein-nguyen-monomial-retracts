import MonomialRetracts.CommRing

/-!
# Determinants, Full General-Dimension Cauchy-Binet Theorem, and Cramer Inverses (Pure Init)

Proves over an ARBITRARY commutative ring `K` (including characteristic 2):
1. Leibniz determinant `det` with alternating property (`det_eq_zero_of_eq_rows`,
   `det_permute_rows`, `det_transpose`, `det_id`).
2. Full general-dimension Cauchy-Binet formula for ALL `m n : Nat`:
   `det (matMul B A) = sumList (incSubs m n) (fun W => det (subCols B W) ⊠ det (subRows A W))`.
3. Multiplicativity `det_mul : det (matMul B A) = det B ⊠ det A`.
4. Existence of an invertible principal minor over ANY local ring `LocalCRing K`
   (and hence ANY field `KField K`):
   if `matMul B A = idMat m`, then `∃ W ∈ incSubs m n`,
   `IsUnit (det (subCols B W)) ∧ IsUnit (det (subRows A W)) ∧ IsUnit (det (subPrincipal (matMul A B) W))`.
5. Classical adjugate / Cramer inverse (`matMul_adjugate` + `exists_mat_inv_of_isUnit_det`),
   yielding explicit two-sided matrix inverses whenever `IsUnit (det M)`.
-/

namespace MonomialRetracts

/-! ### Reusable List, Nodup, DecidableEq, and Bool XOR helpers -/

theorem length_finList (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finList, ih]

theorem nodup_filter {α : Type v} (p : α → Bool) {L : List α} (hL : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hL
    cases hp : p x
    · simp only [List.filter, hp]
      exact ih hL.2
    · simp only [List.filter, hp, List.nodup_cons]
      refine ⟨fun hm => hL.1 (List.mem_filter.mp hm).1, ih hL.2⟩

/-- Constructive `erase` using `DecidableEq`, completely free of `Classical.choice`. -/
def eraseDec {α : Type v} [DecidableEq α] : List α → α → List α
  | [], _ => []
  | y :: ys, x => if y = x then ys else y :: eraseDec ys x

theorem perm_cons_eraseDec {α : Type v} [DecidableEq α] {L : List α} {x : α} (hx : x ∈ L) :
    List.Perm L (x :: eraseDec L x) := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    unfold eraseDec
    split
    · next heq => subst heq; exact List.Perm.refl _
    · next hne =>
      have hx' : x ∈ ys := by
        cases hx with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
      exact (List.Perm.cons y (ih hx')).trans (List.Perm.swap x y (eraseDec ys x))

theorem nodup_length_le_of_subset {α : Type v} [DecidableEq α] {A B : List α}
    (hA : A.Nodup) (hAB : ∀ z ∈ A, z ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at hA
    have hxB : x ∈ B := hAB x (by simp)
    have hp : List.Perm B (x :: eraseDec B x) := perm_cons_eraseDec hxB
    have hlenB : B.length = (eraseDec B x).length + 1 := by
      have := hp.length_eq
      simp only [List.length_cons] at this
      exact this
    have hsub : ∀ z ∈ xs, z ∈ eraseDec B x := by
      intro z hz
      have hne : z ≠ x := fun h => hA.1 (h ▸ hz)
      have hzB : z ∈ x :: eraseDec B x := hp.mem_iff.mp (hAB z (by simp [hz]))
      simp only [List.mem_cons] at hzB
      exact hzB.resolve_left hne
    have hle := ih hA.2 hsub
    simp only [List.length_cons]
    omega

instance instDecidableEqFinFun (m n : Nat) : DecidableEq (Fin m → Fin n) := fun f g =>
  if h : (finList m).all (fun i => decide (f i = g i)) = true then
    isTrue (by
      funext i
      have := List.all_eq_true.mp h i (mem_finList i)
      exact of_decide_eq_true this)
  else
    isFalse (by
      intro heq
      subst heq
      apply h
      rw [List.all_eq_true]
      intro i _
      exact decide_eq_true rfl)

def xorList {α : Type v} (L : List α) (f : α → Bool) : Bool :=
  match L with
  | [] => false
  | x :: xs => xor (f x) (xorList xs f)

theorem xorList_false {α : Type v} (L : List α) : xorList L (fun _ => false) = false := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [xorList, ih]

theorem xorList_congr {α : Type v} (L : List α) (f g : α → Bool)
    (h : ∀ x ∈ L, f x = g x) : xorList L f = xorList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorList]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem xorList_xor {α : Type v} (L : List α) (f g : α → Bool) :
    xorList L (fun x => xor (f x) (g x)) = xor (xorList L f) (xorList L g) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorList, ih]
    cases f x <;> cases g x <;> cases xorList xs f <;> cases xorList xs g <;> rfl

theorem xorList_single_true {α : Type v} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (a : α) (ha : a ∈ L) (f : α → Bool) (hfa : f a = true)
    (hother : ∀ x ∈ L, x ≠ a → f x = false) :
    xorList L f = true := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hL
    simp only [xorList]
    by_cases hxa : x = a
    · subst hxa
      have hrest : xorList xs f = false := by
        rw [xorList_congr xs f (fun _ => false) (fun y hy =>
          hother y (by simp [hy]) (fun h => hL.1 (h ▸ hy)))]
        exact xorList_false xs
      rw [hfa, hrest]; rfl
    · have hfx : f x = false := hother x (by simp) hxa
      have ha' : a ∈ xs := by
        simp only [List.mem_cons] at ha
        exact ha.resolve_left (Ne.symm hxa)
      rw [hfx, ih hL.2 ha' (fun y hy hne => hother y (by simp [hy]) hne)]; rfl

/-! ### List Permutation from Bijection on `Nodup` Lists -/

theorem perm_of_nodup_subset {α : Type v} [DecidableEq α] {L₁ L₂ : List α}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    List.Perm L₁ L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => exact List.Perm.nil
    | cons y ys =>
      have := (hiff y).mpr (by simp)
      cases this
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    have hx2 : x ∈ L₂ := (hiff x).mp (by simp)
    have hperm2 : List.Perm L₂ (x :: eraseDec L₂ x) := perm_cons_eraseDec hx2
    have hnodup_er : (x :: eraseDec L₂ x).Nodup := hperm2.nodup_iff.mp h2
    rw [List.nodup_cons] at hnodup_er
    have hsub : List.Perm xs (eraseDec L₂ x) := by
      apply ih h1.2 hnodup_er.2
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun h => h1.1 (h ▸ hy)
        have hy2 : y ∈ L₂ := (hiff y).mp (by simp [hy])
        have hy2' : y ∈ x :: eraseDec L₂ x := hperm2.mem_iff.mp hy2
        simp only [List.mem_cons] at hy2'
        exact hy2'.resolve_left hne
      · intro hy
        have hne : y ≠ x := fun h => hnodup_er.1 (h ▸ hy)
        have hy2 : y ∈ L₂ := hperm2.mem_iff.mpr (by simp [hy])
        have hy1 : y ∈ x :: xs := (hiff y).mpr hy2
        simp only [List.mem_cons] at hy1
        exact hy1.resolve_left hne
    exact (List.Perm.cons x hsub).trans hperm2.symm

theorem nodup_map_on {α : Type v} {β : Type w} {L : List α} {e : α → β}
    (hL : L.Nodup) (hinj : ∀ a₁ ∈ L, ∀ a₂ ∈ L, e a₁ = e a₂ → a₁ = a₂) :
    (L.map e).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨y, hy, hyx⟩
      have := hinj y (by simp [hy]) x (by simp) hyx
      subst this
      exact hL.1 hy
    · exact ih hL.2 (fun a₁ ha₁ a₂ ha₂ => hinj a₁ (by simp [ha₁]) a₂ (by simp [ha₂]))

theorem sumList_reindex_bij {K : Type u} [CRing K] {α β : Type v} [DecidableEq β]
    (L₁ : List α) (L₂ : List β) (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (e : α → β) (he_mem : ∀ a ∈ L₁, e a ∈ L₂)
    (he_inj : ∀ a₁ ∈ L₁, ∀ a₂ ∈ L₁, e a₁ = e a₂ → a₁ = a₂)
    (he_surj : ∀ b ∈ L₂, ∃ a ∈ L₁, e a = b)
    (f : β → K) :
    sumList L₁ (fun a => f (e a)) = sumList L₂ f := by
  rw [← sumList_map L₁ e f]
  apply sumList_of_perm
  apply perm_of_nodup_subset (nodup_map_on h1 he_inj) h2
  intro b
  constructor
  · intro hb
    rw [List.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩
    exact he_mem a ha
  · intro hb
    rw [List.mem_map]
    exact he_surj b hb

/-! ### Permutations, Transpositions, and Inversion Parity -/

def swapFin {m : Nat} (a b : Fin m) (i : Fin m) : Fin m :=
  if i = a then b else if i = b then a else i

theorem swapFin_left {m : Nat} (a b : Fin m) : swapFin a b a = b := by
  simp [swapFin]

theorem swapFin_right {m : Nat} (a b : Fin m) : swapFin a b b = a := by
  unfold swapFin
  by_cases h : b = a
  · simp [h]
  · simp [h]

theorem swapFin_other {m : Nat} {a b i : Fin m} (ha : i ≠ a) (hb : i ≠ b) :
    swapFin a b i = i := by
  simp [swapFin, ha, hb]

theorem swapFin_invol {m : Nat} (a b i : Fin m) :
    swapFin a b (swapFin a b i) = i := by
  unfold swapFin
  by_cases h1 : i = a
  · subst h1
    by_cases h2 : b = i <;> simp [h2]
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swapFin_comm {m : Nat} (a b i : Fin m) : swapFin a b i = swapFin b a i := by
  unfold swapFin
  by_cases h1 : i = a
  · subst h1
    by_cases h2 : i = b
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swapFin_inj {m : Nat} (a b : Fin m) : Function.Injective (swapFin a b) := by
  intro i j h
  have := congrArg (swapFin a b) h
  rw [swapFin_invol, swapFin_invol] at this
  exact this

/-- Boolean check for injectivity of `f : Fin m → Fin n`. -/
def isInj (m n : Nat) (f : Fin m → Fin n) : Bool :=
  (finList m).all (fun i => (finList m).all (fun j => if i = j then true else decide (f i ≠ f j)))

theorem isInj_iff {m n : Nat} (f : Fin m → Fin n) :
    isInj m n f = true ↔ Function.Injective f := by
  unfold isInj
  simp only [List.all_eq_true]
  constructor
  · intro h i j hij
    by_cases heq : i = j
    · exact heq
    · have h1 := h i (mem_finList i) j (mem_finList j)
      simp only [heq, ↓reduceIte, decide_eq_true_eq] at h1
      exact absurd hij h1
  · intro hinj i _ j _
    by_cases h : i = j
    · simp [h]
    · simp only [h, ↓reduceIte, decide_eq_true_eq]
      intro hf
      exact h (hinj hf)

/-- Boolean check for strict monotonicity of `f : Fin m → Fin n`. -/
def isStrictMono (m n : Nat) (f : Fin m → Fin n) : Bool :=
  (finList m).all (fun i => (finList m).all (fun j => if i.val < j.val then decide ((f i).val < (f j).val) else true))

theorem isStrictMono_iff {m n : Nat} (f : Fin m → Fin n) :
    isStrictMono m n f = true ↔ ∀ i j : Fin m, i.val < j.val → (f i).val < (f j).val := by
  unfold isStrictMono
  simp only [List.all_eq_true]
  constructor
  · intro h i j hij
    have h1 := h i (mem_finList i) j (mem_finList j)
    simp [hij] at h1
    exact h1
  · intro hmono i _ j _
    by_cases hij : i.val < j.val
    · simp [hij, hmono i j hij]
    · simp [hij]

theorem strictMono_inj {m n : Nat} {f : Fin m → Fin n}
    (h : ∀ i j : Fin m, i.val < j.val → (f i).val < (f j).val) : Function.Injective f := by
  intro i j hij
  by_cases heq : i = j
  · exact heq
  · have hne' : i.val ≠ j.val := fun hv => heq (Fin.ext hv)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · have := h i j hlt; rw [hij] at this; exact absurd this (Nat.lt_irrefl _)
    · have := h j i hgt; rw [hij] at this; exact absurd this (Nat.lt_irrefl _)

/-- All permutations of `Fin m` as injective functions `Fin m → Fin m`. -/
def allPerms (m : Nat) : List (Fin m → Fin m) :=
  (allFuns m m).filter (isInj m m)

theorem mem_allPerms {m : Nat} (σ : Fin m → Fin m) :
    σ ∈ allPerms m ↔ Function.Injective σ := by
  simp [allPerms, mem_allFuns, isInj_iff]

theorem nodup_allPerms (m : Nat) : (allPerms m).Nodup :=
  nodup_filter _ (nodup_allFuns m m)

/-- All strictly increasing injections `Fin m ↪ Fin n` (i.e., `m`-element subsets of `[n]`). -/
def incSubs (m n : Nat) : List (Fin m → Fin n) :=
  (allFuns m n).filter (isStrictMono m n)

theorem mem_incSubs {m n : Nat} (W : Fin m → Fin n) :
    W ∈ incSubs m n ↔ ∀ i j : Fin m, i.val < j.val → (W i).val < (W j).val := by
  simp [incSubs, mem_allFuns, isStrictMono_iff]

theorem nodup_incSubs (m n : Nat) : (incSubs m n).Nodup :=
  nodup_filter _ (nodup_allFuns m n)

/-- Constructive surjectivity of any injective `σ : Fin m → Fin m` (zero `Classical.choice`!). -/
theorem fin_surj_of_inj {m : Nat} (σ : Fin m → Fin m) (hσ : Function.Injective σ) :
    ∀ y : Fin m, ∃ x : Fin m, σ x = y := by
  have hmap : ((finList m).map σ).Nodup := nodup_map_of_inj (fun _ _ h => hσ h) (nodup_finList m)
  have hlen : ((finList m).map σ).length = (finList m).length := List.length_map _
  intro y
  cases hfind : (finList m).find? (fun x => decide (σ x = y)) with
  | some x =>
    have h1 := List.find?_some hfind
    exact ⟨x, of_decide_eq_true h1⟩
  | none =>
    exfalso
    have hy : y ∉ (finList m).map σ := by
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨x, hx, hxy⟩
      have hno := List.find?_eq_none.mp hfind x hx
      exact absurd (decide_eq_true hxy) hno
    have hsub : ∀ z ∈ (finList m).map σ, z ∈ eraseDec (finList m) y := by
      intro z hz
      have hne : z ≠ y := fun h => hy (h ▸ hz)
      have hp := perm_cons_eraseDec (mem_finList y)
      have hm2 := hp.mem_iff.mp (mem_finList z)
      simp only [List.mem_cons] at hm2
      exact hm2.resolve_left hne
    have hle := nodup_length_le_of_subset hmap hsub
    have her : (finList m).length = (eraseDec (finList m) y).length + 1 := by
      have := (perm_cons_eraseDec (mem_finList y)).length_eq
      simp only [List.length_cons] at this
      exact this
    omega

/-- Explicit computable inverse of an injective `σ : Fin m → Fin m`. -/
def invPerm {m : Nat} (σ : Fin m → Fin m) (y : Fin m) : Fin m :=
  match (finList m).find? (fun x => decide (σ x = y)) with
  | some x => x
  | none => y

theorem invPerm_right {m : Nat} (σ : Fin m → Fin m) (hσ : Function.Injective σ) (y : Fin m) :
    σ (invPerm σ y) = y := by
  unfold invPerm
  cases hfind : (finList m).find? (fun x => decide (σ x = y)) with
  | some x =>
    have := List.find?_some hfind
    exact of_decide_eq_true this
  | none =>
    rcases fin_surj_of_inj σ hσ y with ⟨x, hx⟩
    have hnone := List.find?_eq_none.mp hfind x (mem_finList x)
    exact absurd (decide_eq_true hx) hnone

theorem invPerm_left {m : Nat} (σ : Fin m → Fin m) (hσ : Function.Injective σ) (x : Fin m) :
    invPerm σ (σ x) = x :=
  hσ (invPerm_right σ hσ (σ x))

theorem invPerm_inj {m : Nat} (σ : Fin m → Fin m) (hσ : Function.Injective σ) :
    Function.Injective (invPerm σ) := by
  intro y₁ y₂ h
  have := congrArg σ h
  rw [invPerm_right σ hσ, invPerm_right σ hσ] at this
  exact this

/-! ### Inversion Parity `permSign` -/

def invPair {m : Nat} (f : Fin m → Fin m) (i j : Fin m) : Bool :=
  decide (i.val < j.val ∧ (f j).val < (f i).val)

def permSign (m : Nat) (f : Fin m → Fin m) : Bool :=
  xorList (finList m) (fun i => xorList (finList m) (fun j => invPair f i j))

theorem permSign_id (m : Nat) : permSign m id = false := by
  unfold permSign
  have h0 : ∀ i ∈ finList m, xorList (finList m) (fun j => invPair id i j) = false := by
    intro i _
    rw [xorList_congr (finList m) _ (fun _ => false) (fun j _ => by
      unfold invPair
      simp only [id, decide_eq_false_iff_not, not_and]
      intro hlt; exact Nat.not_lt.mpr (Nat.le_of_lt hlt))]
    exact xorList_false (finList m)
  rw [xorList_congr (finList m) _ (fun _ => false) h0]
  exact xorList_false (finList m)

/-- Composing an injective function with a transposition `(a b)` (`a ≠ b`) flips its parity! -/
theorem permSign_comp_swap {m : Nat} (f : Fin m → Fin m) (hf : Function.Injective f)
    {a b : Fin m} (hab : a ≠ b) :
    permSign m (fun i => f (swapFin a b i)) = !(permSign m f) := by
  suffices hlt : ∀ (a b : Fin m), a.val < b.val →
      permSign m (fun i => f (swapFin a b i)) = !(permSign m f) by
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hlt a b h
    · have : (fun i => f (swapFin a b i)) = (fun i => f (swapFin b a i)) := by
        funext i; rw [swapFin_comm]
      rw [this]; exact hlt b a h
  clear hab a b
  intro a b hab
  let g : Fin m → Fin m := fun i => f (swapFin a b i)
  have hne_ab : a ≠ b := fun h => Nat.ne_of_lt hab (congrArg Fin.val h)
  suffices hxor : xor (permSign m g) (permSign m f) = true by
    cases h1 : permSign m g <;> cases h2 : permSign m f <;> simp [h1, h2] at hxor ⊢
  unfold permSign
  rw [← xorList_xor]
  have hinner : ∀ i : Fin m,
      xor (xorList (finList m) (fun j => invPair g i j))
          (xorList (finList m) (fun j => invPair f i j)) =
      xorList (finList m) (fun j => xor (invPair g i j) (invPair f i j)) := fun i =>
    (xorList_xor (finList m) _ _).symm
  rw [xorList_congr (finList m) _ _ (fun i _ => hinner i)]
  let δ : Fin m → Fin m → Bool := fun i j => xor (invPair g i j) (invPair f i j)
  have hδ_diag : ∀ i : Fin m, δ i i = false := by
    intro i; simp [δ, invPair]
  have hδ_ba : δ b a = false := by
    have hnot : ¬ (b.val < a.val) := Nat.not_lt.mpr (Nat.le_of_lt hab)
    simp [δ, invPair, hnot]
  have hδ_ab : δ a b = true := by
    have hga : g a = f b := by simp [g, swapFin_left]
    have hgb : g b = f a := by simp [g, swapFin_right]
    have hfne : (f a).val ≠ (f b).val := fun hv => hne_ab (hf (Fin.ext hv))
    simp only [δ, invPair, hga, hgb, hab, true_and]
    rcases Nat.lt_or_gt_of_ne hfne with h1 | h2
    · have hnot : ¬ ((f b).val < (f a).val) := Nat.not_lt.mpr (Nat.le_of_lt h1)
      simp [h1, hnot]
    · have hnot : ¬ ((f a).val < (f b).val) := Nat.not_lt.mpr (Nat.le_of_lt h2)
      simp [h2, hnot]
  have hδ_other : ∀ i j : Fin m, i ≠ a → i ≠ b → j ≠ a → j ≠ b → δ i j = false := by
    intro i j hia hib hja hjb
    have hgi : g i = f i := by simp [g, swapFin_other hia hib]
    have hgj : g j = f j := by simp [g, swapFin_other hja hjb]
    simp [δ, invPair, hgi, hgj]
  have hδ_k_cancel : ∀ k : Fin m, k ≠ a → k ≠ b →
      xor (xor (δ k a) (δ k b)) (xor (δ a k) (δ b k)) = false := by
    intro k hka hkb
    have hgk : g k = f k := by simp [g, swapFin_other hka hkb]
    have hga : g a = f b := by simp [g, swapFin_left]
    have hgb : g b = f a := by simp [g, swapFin_right]
    have hka_v : k.val ≠ a.val := fun hv => hka (Fin.ext hv)
    have hkb_v : k.val ≠ b.val := fun hv => hkb (Fin.ext hv)
    rcases Nat.lt_or_gt_of_ne hka_v with hlt_a | hgt_a
    · have hlt_b : k.val < b.val := Nat.lt_trans hlt_a hab
      have hna : ¬ (a.val < k.val) := Nat.not_lt.mpr (Nat.le_of_lt hlt_a)
      have hnb : ¬ (b.val < k.val) := Nat.not_lt.mpr (Nat.le_of_lt hlt_b)
      simp only [δ, invPair, hgk, hga, hgb, hlt_a, hlt_b, hna, hnb, true_and, false_and,
        decide_false, Bool.xor_false]
      cases decide ((f b).val < (f k).val) <;> cases decide ((f a).val < (f k).val) <;> rfl
    · rcases Nat.lt_or_gt_of_ne hkb_v with hlt_b | hgt_b
      · have hna : ¬ (k.val < a.val) := Nat.not_lt.mpr (Nat.le_of_lt hgt_a)
        have hnb : ¬ (b.val < k.val) := Nat.not_lt.mpr (Nat.le_of_lt hlt_b)
        have hfk_a : (f k).val ≠ (f a).val := fun hv => hka (hf (Fin.ext hv))
        have hfk_b : (f k).val ≠ (f b).val := fun hv => hkb (hf (Fin.ext hv))
        simp only [δ, invPair, hgk, hga, hgb, hgt_a, hlt_b, hna, hnb, true_and, false_and,
          decide_false, Bool.false_xor, Bool.xor_false]
        rcases Nat.lt_or_gt_of_ne hfk_a with ha1 | ha2 <;>
        rcases Nat.lt_or_gt_of_ne hfk_b with hb1 | hb2
        · have ha1' : ¬ ((f a).val < (f k).val) := Nat.not_lt.mpr (Nat.le_of_lt ha1)
          have hb1' : ¬ ((f b).val < (f k).val) := Nat.not_lt.mpr (Nat.le_of_lt hb1)
          simp [ha1, ha1', hb1, hb1']
        · have ha1' : ¬ ((f a).val < (f k).val) := Nat.not_lt.mpr (Nat.le_of_lt ha1)
          have hb2' : ¬ ((f k).val < (f b).val) := Nat.not_lt.mpr (Nat.le_of_lt hb2)
          simp [ha1, ha1', hb2, hb2']
        · have ha2' : ¬ ((f k).val < (f a).val) := Nat.not_lt.mpr (Nat.le_of_lt ha2)
          have hb1' : ¬ ((f b).val < (f k).val) := Nat.not_lt.mpr (Nat.le_of_lt hb1)
          simp [ha2, ha2', hb1, hb1']
        · have ha2' : ¬ ((f k).val < (f a).val) := Nat.not_lt.mpr (Nat.le_of_lt ha2)
          have hb2' : ¬ ((f k).val < (f b).val) := Nat.not_lt.mpr (Nat.le_of_lt hb2)
          simp [ha2, ha2', hb2, hb2']
      · have hna : ¬ (k.val < a.val) := Nat.not_lt.mpr (Nat.le_of_lt hgt_a)
        have hnb : ¬ (k.val < b.val) := Nat.not_lt.mpr (Nat.le_of_lt hgt_b)
        simp only [δ, invPair, hgk, hga, hgb, hgt_a, hgt_b, hna, hnb, true_and, false_and,
          decide_false, Bool.xor_false, Bool.false_xor]
        cases decide ((f k).val < (f b).val) <;> cases decide ((f k).val < (f a).val) <;> rfl
  have hrow_other : ∀ i : Fin m, i ≠ a → i ≠ b →
      xorList (finList m) (fun j => δ i j) = xor (δ i a) (δ i b) := by
    intro i hia hib
    have hsplit : ∀ j ∈ finList m, δ i j =
        xor (if j = a then δ i a else false) (if j = b then δ i b else false) := by
      intro j _
      by_cases hja : j = a
      · subst hja; simp [hne_ab]
      · by_cases hjb : j = b
        · subst hjb; simp [hja]
        · simp [hja, hjb, hδ_other i j hia hib hja hjb]
    rw [xorList_congr (finList m) _ _ hsplit, xorList_xor]
    have h1 : ∀ c : Fin m, ∀ val : Bool,
        xorList (finList m) (fun j => if j = c then val else false) = val := by
      intro c val
      cases val
      · rw [xorList_congr (finList m) _ (fun _ => false) (fun j _ => by split <;> rfl)]
        exact xorList_false _
      · exact xorList_single_true (finList m) (nodup_finList m) c (mem_finList c) _
          (by simp) (fun j _ hne => by simp [hne])
    rw [h1 a (δ i a), h1 b (δ i b)]
  have h_pull : ∀ (h : Fin m → Bool),
      xorList (finList m) h =
      xor (xor (h a) (h b))
          (xorList (finList m) (fun k => if k = a ∨ k = b then false else h k)) := by
    intro h
    have h1 : ∀ c : Fin m, ∀ val : Bool,
        xorList (finList m) (fun j => if j = c then val else false) = val := by
      intro c val
      cases val
      · rw [xorList_congr (finList m) _ (fun _ => false) (fun j _ => by split <;> rfl)]
        exact xorList_false _
      · exact xorList_single_true (finList m) (nodup_finList m) c (mem_finList c) _
          (by simp) (fun j _ hne => by simp [hne])
    rw [← h1 a (h a), ← h1 b (h b), ← xorList_xor, ← xorList_xor]
    apply xorList_congr
    intro k _
    by_cases hka : k = a
    · subst hka; simp [hne_ab]
    · by_cases hkb : k = b
      · subst hkb; simp [hka]
      · simp [hka, hkb]
  change xorList (finList m) (fun i => xorList (finList m) (fun j => δ i j)) = true
  rw [h_pull]
  rw [← xorList_xor]
  rw [xorList_congr (finList m)
      (fun k => if k = a ∨ k = b then false else xorList (finList m) (fun j => δ k j))
      (fun k => if k = a ∨ k = b then false else xor (δ k a) (δ k b))
      (fun k _ => by
        by_cases hka : k = a
        · simp [hka]
        · by_cases hkb : k = b
          · simp [hkb]
          · simp [hka, hkb, hrow_other k hka hkb])]
  rw [← xorList_xor]
  apply xorList_single_true (finList m) (nodup_finList m) b (mem_finList b)
  · simp only [or_true, ↓reduceIte, Bool.xor_false]
    rw [hδ_ab, hδ_diag]; rfl
  · intro k _ hkb
    by_cases hka : k = a
    · subst hka
      simp only [true_or, ↓reduceIte, Bool.xor_false]
      rw [hδ_diag, hδ_ba]; rfl
    · simp only [hka, hkb, or_self, ↓reduceIte]
      rw [Bool.xor_comm]
      exact hδ_k_cancel k hka hkb

/-- Every permutation `τ : Fin m → Fin m` satisfies `permSign m (σ ∘ τ) = xor (permSign m σ) (permSign m τ)`. -/
theorem permSign_comp {m : Nat} (σ τ : Fin m → Fin m)
    (hσ : Function.Injective σ) (hτ : Function.Injective τ) :
    permSign m (fun i => σ (τ i)) = xor (permSign m σ) (permSign m τ) := by
  let nFixed : (Fin m → Fin m) → Nat := fun π => ((finList m).filter (fun i => decide (π i ≠ i))).length
  suffices h : ∀ k : Nat, ∀ τ : Fin m → Fin m, Function.Injective τ → nFixed τ ≤ k →
      permSign m (fun i => σ (τ i)) = xor (permSign m σ) (permSign m τ) by
    exact h (nFixed τ) τ hτ (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro τ _ hle
    have hempty : (finList m).filter (fun i => decide (τ i ≠ i)) = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    have htid : τ = id := by
      funext i
      by_cases hi : τ i = i
      · exact hi
      · exfalso
        have hmem : i ∈ (finList m).filter (fun j => decide (τ j ≠ j)) := by
          rw [List.mem_filter]; exact ⟨mem_finList i, decide_eq_true hi⟩
        rw [hempty] at hmem; cases hmem
    subst htid
    simp [permSign_id]
  | succ k ih =>
    intro τ hτ hle
    cases hfilt : (finList m).filter (fun i => decide (τ i ≠ i)) with
    | nil =>
      have htid : τ = id := by
        funext i
        by_cases hi : τ i = i
        · exact hi
        · exfalso
          have hmem : i ∈ (finList m).filter (fun j => decide (τ j ≠ j)) := by
            rw [List.mem_filter]; exact ⟨mem_finList i, decide_eq_true hi⟩
          rw [hfilt] at hmem; cases hmem
      subst htid
      simp [permSign_id]
    | cons a rest =>
      have ha_in : a ∈ (finList m).filter (fun i => decide (τ i ≠ i)) := by rw [hfilt]; simp
      have ha_ne : τ a ≠ a := of_decide_eq_true (List.mem_filter.mp ha_in).2
      let b := invPerm τ a
      have hτb : τ b = a := invPerm_right τ hτ a
      have hab : a ≠ b := fun heq => ha_ne (heq ▸ hτb)
      let τ' : Fin m → Fin m := fun i => τ (swapFin a b i)
      have hτ'_inj : Function.Injective τ' := fun i j h => swapFin_inj a b (hτ h)
      have hτ'_a : τ' a = a := by simp [τ', swapFin_left, hτb]
      have hsub : ∀ i ∈ (finList m).filter (fun i => decide (τ' i ≠ i)),
          i ∈ eraseDec ((finList m).filter (fun i => decide (τ i ≠ i))) a := by
        intro i hi
        rw [List.mem_filter] at hi
        have hi_ne : τ' i ≠ i := of_decide_eq_true hi.2
        have hia : i ≠ a := fun h => hi_ne (h ▸ hτ'_a)
        have hib_or : τ i ≠ i := by
          by_cases hib : i = b
          · subst hib; rw [hτb]; exact hab
          · have : τ' i = τ i := by simp [τ', swapFin_other hia hib]
            rwa [← this]
        have hi_in : i ∈ (finList m).filter (fun j => decide (τ j ≠ j)) := by
          rw [List.mem_filter]; exact ⟨mem_finList i, decide_eq_true hib_or⟩
        have hp := perm_cons_eraseDec ha_in
        have hm := hp.mem_iff.mp hi_in
        simp only [List.mem_cons] at hm
        exact hm.resolve_left hia
      have hlen_lt : nFixed τ' ≤ k := by
        have h1 := nodup_length_le_of_subset (nodup_filter _ (nodup_finList m)) hsub
        have h2 : nFixed τ = (eraseDec ((finList m).filter (fun i => decide (τ i ≠ i))) a).length + 1 := by
          have := (perm_cons_eraseDec ha_in).length_eq
          simp only [List.length_cons] at this
          exact this
        change ((finList m).filter (fun i => decide (τ' i ≠ i))).length ≤ k
        omega
      have h_ih := ih τ' hτ'_inj hlen_lt
      have h1 : permSign m τ' = !(permSign m τ) := permSign_comp_swap τ hτ hab
      have h2 : permSign m (fun i => σ (τ' i)) = !(permSign m (fun i => σ (τ i))) :=
        permSign_comp_swap (fun i => σ (τ i)) (fun i j h => hτ (hσ h)) hab
      rw [h1, h2] at h_ih
      cases hA : permSign m (fun i => σ (τ i)) <;>
      cases hB : permSign m σ <;>
      cases hC : permSign m τ <;>
      simp [hA, hB, hC] at h_ih ⊢

theorem permSign_inv {m : Nat} (σ : Fin m → Fin m) (hσ : Function.Injective σ) :
    permSign m (invPerm σ) = permSign m σ := by
  have h := permSign_comp σ (invPerm σ) hσ (invPerm_inj σ hσ)
  have hid : (fun i => σ (invPerm σ i)) = id := by funext i; exact invPerm_right σ hσ i
  rw [hid, permSign_id] at h
  cases h1 : permSign m σ <;> cases h2 : permSign m (invPerm σ) <;> simp [h1, h2] at h ⊢

/-! ### Reindexing `prodFin` by a Permutation -/

theorem prodFin_reindex {K : Type u} [CRing K] {m : Nat} (f : Fin m → K)
    (σ : Fin m → Fin m) (hσ : Function.Injective σ) :
    prodFin m (fun i => f (σ i)) = prodFin m f := by
  let prodList (L : List (Fin m)) (g : Fin m → K) : K :=
    L.foldr (fun i acc => g i ⊠ acc) c1
  have hprodList_perm : ∀ {L₁ L₂ : List (Fin m)} (g : Fin m → K),
      List.Perm L₁ L₂ → prodList L₁ g = prodList L₂ g := by
    intro L₁ L₂ g hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [prodList, ih]
    | swap x y l =>
      simp only [prodList, List.foldr_cons]
      rw [← cmul_assoc, cmul_comm (g y) (g x), cmul_assoc]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hprod_eq : ∀ {n : Nat} (g : Fin n → K),
      prodFin n g = (finList n).foldr (fun i acc => g i ⊠ acc) c1 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro g
      simp only [prodFin, finList, List.foldr_cons, List.foldr_map]
      rw [ih (fun i => g i.succ)]
  rw [hprod_eq, hprod_eq]
  change prodList (finList m) (fun i => f (σ i)) = prodList (finList m) f
  have hmap : prodList ((finList m).map σ) f = prodList (finList m) (fun i => f (σ i)) := by
    simp [prodList, List.foldr_map]
  rw [← hmap]
  apply hprodList_perm
  apply perm_of_nodup_subset (nodup_map_of_inj (fun _ _ h => hσ h) (nodup_finList m)) (nodup_finList m)
  intro y
  constructor
  · intro _; exact mem_finList y
  · intro _
    rw [List.mem_map]
    rcases fin_surj_of_inj σ hσ y with ⟨x, hx⟩
    exact ⟨x, mem_finList x, hx⟩

theorem prodFin_swap {K : Type u} [CRing K] {m : Nat} (f : Fin m → K) (a b : Fin m) :
    prodFin m (fun i => f (swapFin a b i)) = prodFin m f :=
  prodFin_reindex f (swapFin a b) (swapFin_inj a b)

/-! ### Matrices and Leibniz Determinant -/

section Det
variable {K : Type u} [CRing K]

def idMat (m : Nat) : Fin m → Fin m → K :=
  fun i j => if i = j then c1 else c0

def matMul {m n p : Nat} (B : Fin m → Fin n → K) (A : Fin n → Fin p → K) : Fin m → Fin p → K :=
  fun i j => sumFin n (fun k => B i k ⊠ A k j)

def transpose {m n : Nat} (M : Fin m → Fin n → K) : Fin n → Fin m → K :=
  fun i j => M j i

def subCols {m n : Nat} (B : Fin m → Fin n → K) (W : Fin m → Fin n) : Fin m → Fin m → K :=
  fun i j => B i (W j)

def subRows {m n : Nat} (A : Fin n → Fin m → K) (W : Fin m → Fin n) : Fin m → Fin m → K :=
  fun i j => A (W i) j

def subPrincipal {m n : Nat} (P : Fin n → Fin n → K) (W : Fin m → Fin n) : Fin m → Fin m → K :=
  fun i j => P (W i) (W j)

/-- Leibniz determinant of an `m × m` matrix over any commutative ring `K`. -/
def det {m : Nat} (M : Fin m → Fin m → K) : K :=
  sumList (allPerms m) (fun σ => signK (permSign m σ) ⊠ prodFin m (fun i => M i (σ i)))

theorem det_transpose {m : Nat} (M : Fin m → Fin m → K) :
    det (transpose M) = det M := by
  unfold det transpose
  let f : (Fin m → Fin m) → K := fun σ => signK (permSign m σ) ⊠ prodFin m (fun i => M i (σ i))
  have hcongr : ∀ σ ∈ allPerms m,
      signK (permSign m σ) ⊠ prodFin m (fun i => M (σ i) i) = f (invPerm σ) := by
    intro σ hσm
    have hσ := (mem_allPerms σ).mp hσm
    simp only [f]
    rw [permSign_inv σ hσ]
    congr 1
    rw [← prodFin_reindex (fun i => M i (invPerm σ i)) σ hσ]
    apply prodFin_congr
    intro i
    rw [invPerm_left σ hσ i]
  rw [sumList_congr (allPerms m) _ _ hcongr]
  exact sumList_reindex_bij (allPerms m) (allPerms m) (nodup_allPerms m) (nodup_allPerms m)
    invPerm
    (fun σ hσm => (mem_allPerms _).mpr (invPerm_inj σ ((mem_allPerms σ).mp hσm)))
    (fun σ₁ h1 σ₂ h2 heq => by
      funext i
      have h1' := (mem_allPerms σ₁).mp h1
      have h2' := (mem_allPerms σ₂).mp h2
      have := congrFun heq (σ₁ i)
      rw [invPerm_left σ₁ h1' i] at this
      have := congrArg σ₂ this
      rw [invPerm_right σ₂ h2'] at this
      exact this.symm)
    (fun τ hτm => by
      have hτ := (mem_allPerms τ).mp hτm
      refine ⟨invPerm τ, (mem_allPerms _).mpr (invPerm_inj τ hτ), ?_⟩
      funext i
      have hr := invPerm_right (invPerm τ) (invPerm_inj τ hτ) i
      exact invPerm_inj τ hτ (hr.trans (invPerm_left τ hτ i).symm))
    f

theorem det_id (m : Nat) : det (idMat m) = (c1 : K) := by
  unfold det
  have hterm : ∀ σ ∈ allPerms m,
      signK (K := K) (permSign m σ) ⊠ prodFin m (fun i => idMat (K := K) m i (σ i)) =
      if σ = id then c1 else c0 := by
    intro σ _
    by_cases hid : σ = id
    · subst hid
      simp only [↓reduceIte, permSign_id, signK_false, c1_mul]
      have : prodFin m (fun i => idMat (K := K) m i (id i)) = prodFin m (fun _ => (c1 : K)) :=
        prodFin_congr _ _ (fun i => by simp [idMat])
      rw [this, prodFin_one]
    · simp only [hid, ↓reduceIte]
      have hex : ∃ i : Fin m, σ i ≠ i := by
        cases hfind : (finList m).find? (fun i => decide (σ i ≠ i)) with
        | some i =>
          have h1 := List.find?_some hfind
          exact ⟨i, of_decide_eq_true h1⟩
        | none =>
          exfalso; apply hid; funext i
          have h1 := List.find?_eq_none.mp hfind i (mem_finList i)
          by_cases hsi : σ i = i
          · exact hsi
          · exact absurd (decide_eq_true hsi) h1
      rcases hex with ⟨i₀, hi₀⟩
      have hzero : prodFin m (fun i => idMat (K := K) m i (σ i)) = c0 := by
        suffices ∀ (k : Nat) (g : Fin k → K), (∃ j, g j = c0) → prodFin k g = c0 by
          apply this m _ ⟨i₀, ?_⟩
          simp [idMat, Ne.symm hi₀]
        intro k
        induction k with
        | zero => intro _ ⟨j, _⟩; exact j.elim0
        | succ k ihk =>
          intro g ⟨j, hj⟩
          cases j using Fin.cases with
          | zero => simp [prodFin, hj, czero_mul]
          | succ j' =>
            simp only [prodFin]
            rw [ihk _ ⟨j', hj⟩, cmul_zero]
      rw [hzero, cmul_zero]
  rw [sumList_congr (allPerms m) _ _ hterm]
  have hid_mem : (id : Fin m → Fin m) ∈ allPerms m := (mem_allPerms id).mpr (fun _ _ h => h)
  suffices ∀ (L : List (Fin m → Fin m)), L.Nodup → id ∈ L →
      sumList L (fun σ => if σ = id then (c1 : K) else c0) = c1 from
    this (allPerms m) (nodup_allPerms m) hid_mem
  intro L hnd hmem
  induction L with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [sumList]
    by_cases hx : x = id
    · subst hx
      simp only [↓reduceIte]
      have hrest : sumList xs (fun σ => if σ = id then (c1 : K) else c0) = c0 := by
        rw [sumList_congr xs _ (fun _ => c0) (fun y hy => by
          have : y ≠ id := fun h => hnd.1 (h ▸ hy)
          simp [this])]
        exact sumList_zero xs
      rw [hrest, cadd_0]
    · simp only [hx, ↓reduceIte, c0_add]
      simp only [List.mem_cons] at hmem
      exact ih hnd.2 (hmem.resolve_left (Ne.symm hx))

/-- Determinant vanishes whenever two distinct rows are equal (works in ALL characteristics
    including characteristic 2!). -/
theorem det_eq_zero_of_eq_rows {m : Nat} (M : Fin m → Fin m → K)
    {a b : Fin m} (hab : a ≠ b) (heq : ∀ j : Fin m, M a j = M b j) :
    det M = c0 := by
  unfold det
  rw [sumList_filter_add_not (allPerms m) (fun σ => permSign m σ)]
  let evenL := (allPerms m).filter (fun σ => !(permSign m σ))
  let oddL := (allPerms m).filter (fun σ => permSign m σ)
  let term : (Fin m → Fin m) → K := fun σ => signK (permSign m σ) ⊠ prodFin m (fun i => M i (σ i))
  have he_neg : ∀ σ ∈ oddL, term (fun i => σ (swapFin a b i)) = ⊟(term σ) := by
    intro σ hσm
    rw [List.mem_filter] at hσm
    have hσ := (mem_allPerms σ).mp hσm.1
    simp only [term]
    rw [permSign_comp_swap σ hσ hab, signK_not, cneg_mul]
    congr 1
    have hrow : ∀ i : Fin m, M i (σ (swapFin a b i)) = M (swapFin a b i) (σ (swapFin a b i)) := by
      intro i
      by_cases hia : i = a
      · subst hia; rw [swapFin_left]; exact heq _
      · by_cases hib : i = b
        · subst hib; rw [swapFin_right]; exact (heq _).symm
        · rw [swapFin_other hia hib]
    rw [prodFin_congr _ _ hrow]
    congr 1
    exact prodFin_swap (fun i => M i (σ i)) a b
  have hsum_eq : sumList evenL term = ⊟(sumList oddL term) := by
    rw [← sumList_neg]
    symm
    rw [← sumList_congr oddL (fun σ => term (fun i => σ (swapFin a b i))) (fun σ => ⊟(term σ)) he_neg]
    exact sumList_reindex_bij oddL evenL
      (nodup_filter _ (nodup_allPerms m))
      (nodup_filter _ (nodup_allPerms m))
      (fun σ i => σ (swapFin a b i))
      (fun σ hσm => by
        rw [List.mem_filter] at hσm ⊢
        have hσ := (mem_allPerms σ).mp hσm.1
        refine ⟨(mem_allPerms _).mpr (fun i j h => swapFin_inj a b (hσ h)), ?_⟩
        rw [permSign_comp_swap σ hσ hab, hσm.2]; rfl)
      (fun σ₁ _ σ₂ _ h => by
        funext i
        have := congrFun h (swapFin a b i)
        rw [swapFin_invol] at this
        exact this)
      (fun τ hτm => by
        rw [List.mem_filter] at hτm
        have hτ := (mem_allPerms τ).mp hτm.1
        refine ⟨fun i => τ (swapFin a b i), ?_, by funext i; simp [swapFin_invol]⟩
        rw [List.mem_filter]
        refine ⟨(mem_allPerms _).mpr (fun i j h => swapFin_inj a b (hτ h)), ?_⟩
        rw [permSign_comp_swap τ hτ hab]
        cases hp : permSign m τ <;> simp [hp] at hτm ⊢)
      term
  change sumList oddL term ⊞ sumList evenL term = c0
  rw [hsum_eq, cadd_neg]

/-- Permuting the rows of `M` by a bijection `τ : Fin m → Fin m` scales `det M` by `signK (permSign m τ)`. -/
theorem det_permute_rows {m : Nat} (M : Fin m → Fin m → K)
    (τ : Fin m → Fin m) (hτ : Function.Injective τ) :
    det (fun i j => M (τ i) j) = signK (permSign m τ) ⊠ det M := by
  unfold det
  rw [sumList_mul_left]
  let f : (Fin m → Fin m) → K := fun ρ =>
    signK (permSign m τ) ⊠ (signK (permSign m ρ) ⊠ prodFin m (fun i => M i (ρ i)))
  have hcongr : ∀ σ ∈ allPerms m,
      signK (permSign m σ) ⊠ prodFin m (fun i => M (τ i) (σ i)) = f (fun i => σ (invPerm τ i)) := by
    intro σ hσm
    have hσ := (mem_allPerms σ).mp hσm
    simp only [f]
    rw [← cmul_assoc, ← signK_xor]
    have hsign : xor (permSign m τ) (permSign m (fun i => σ (invPerm τ i))) = permSign m σ := by
      rw [permSign_comp σ (invPerm τ) hσ (invPerm_inj τ hτ), permSign_inv τ hτ]
      cases permSign m τ <;> cases permSign m σ <;> rfl
    rw [hsign]
    congr 1
    rw [← prodFin_reindex (fun i => M i (σ (invPerm τ i))) τ hτ]
    apply prodFin_congr
    intro i
    rw [invPerm_left τ hτ i]
  rw [sumList_congr (allPerms m) _ _ hcongr]
  exact sumList_reindex_bij (allPerms m) (allPerms m) (nodup_allPerms m) (nodup_allPerms m)
    (fun σ i => σ (invPerm τ i))
    (fun σ hσm => (mem_allPerms _).mpr (fun i j h => invPerm_inj τ hτ ((mem_allPerms σ).mp hσm h)))
    (fun σ₁ _ σ₂ _ h => by
      funext i
      have := congrFun h (τ i)
      rw [invPerm_left τ hτ i] at this
      exact this)
    (fun ρ hρm => by
      have hρ := (mem_allPerms ρ).mp hρm
      refine ⟨fun i => ρ (τ i), (mem_allPerms _).mpr (fun i j h => hτ (hρ h)), ?_⟩
      funext i
      change ρ (τ (invPerm τ i)) = ρ i
      rw [invPerm_right τ hτ i])
    f

/-! ### Unique Factorization of Injective Functions `Fin m ↪ Fin n` as `W ∘ τ` -/

/-- Rank of `f i` among `{f 0, ..., f (m-1)}`: number of `j : Fin m` with `f j < f i`. -/
def rankPerm {m n : Nat} (f : Fin m → Fin n) (i : Fin m) : Fin m :=
  ⟨((finList m).filter (fun j => decide ((f j).val < (f i).val))).length, by
    have hnot : i ∉ (finList m).filter (fun j => decide ((f j).val < (f i).val)) := by
      rw [List.mem_filter]; intro ⟨_, hlt⟩; simp at hlt
    have hsub : ∀ z ∈ (finList m).filter (fun j => decide ((f j).val < (f i).val)),
        z ∈ eraseDec (finList m) i := by
      intro z hz
      have hne : z ≠ i := fun h => hnot (h ▸ hz)
      have hp := perm_cons_eraseDec (mem_finList i)
      have hm := hp.mem_iff.mp (mem_finList z)
      simp only [List.mem_cons] at hm
      exact hm.resolve_left hne
    have h1 := nodup_length_le_of_subset (nodup_filter _ (nodup_finList m)) hsub
    have h2 : (finList m).length = (eraseDec (finList m) i).length + 1 := by
      have := (perm_cons_eraseDec (mem_finList i)).length_eq
      simp only [List.length_cons] at this
      exact this
    have h3 := length_finList m
    omega⟩

theorem rankPerm_lt_iff {m n : Nat} (f : Fin m → Fin n) (hf : Function.Injective f) (i j : Fin m) :
    (rankPerm f i).val < (rankPerm f j).val ↔ (f i).val < (f j).val := by
  have hstrict : ∀ a b : Fin m, (f a).val < (f b).val → (rankPerm f a).val < (rankPerm f b).val := by
    intro a b hab
    let La := (finList m).filter (fun z => decide ((f z).val < (f a).val))
    let Lb := (finList m).filter (fun z => decide ((f z).val < (f b).val))
    have ha_in_b : a ∈ Lb := by rw [List.mem_filter]; exact ⟨mem_finList a, by simp [hab]⟩
    have ha_not_a : a ∉ La := by rw [List.mem_filter]; intro ⟨_, h⟩; simp at h
    have hsub : ∀ z ∈ La, z ∈ eraseDec Lb a := by
      intro z hz
      rw [List.mem_filter] at hz
      have hza : (f z).val < (f a).val := by simpa using hz.2
      have hzb : z ∈ Lb := by
        rw [List.mem_filter]; exact ⟨mem_finList z, by simp [Nat.lt_trans hza hab]⟩
      have hne : z ≠ a := fun h => ha_not_a (h ▸ by rw [List.mem_filter]; exact hz)
      have hp := perm_cons_eraseDec ha_in_b
      have hm := hp.mem_iff.mp hzb
      simp only [List.mem_cons] at hm
      exact hm.resolve_left hne
    have h1 : La.length ≤ (eraseDec Lb a).length :=
      nodup_length_le_of_subset (nodup_filter _ (nodup_finList m)) hsub
    have h2 : Lb.length = (eraseDec Lb a).length + 1 := by
      have := (perm_cons_eraseDec ha_in_b).length_eq
      simp only [List.length_cons] at this
      exact this
    change La.length < Lb.length
    omega
  constructor
  · intro hlt
    by_cases hlt' : (f i).val < (f j).val
    · exact hlt'
    · exfalso
      have hge : (f j).val ≤ (f i).val := Nat.le_of_not_lt hlt'
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · have hij : j = i := hf (Fin.ext heq)
        subst hij; exact Nat.lt_irrefl _ hlt
      · have := hstrict j i hgt
        omega
  · exact hstrict i j

theorem rankPerm_inj {m n : Nat} (f : Fin m → Fin n) (hf : Function.Injective f) :
    Function.Injective (rankPerm f) := by
  intro i j hij
  by_cases heq : i = j
  · exact heq
  · exfalso
    have hne' : (f i).val ≠ (f j).val := fun hv => heq (hf (Fin.ext hv))
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · have := (rankPerm_lt_iff f hf i j).mpr hlt; rw [hij] at this; exact Nat.lt_irrefl _ this
    · have := (rankPerm_lt_iff f hf j i).mpr hgt; rw [hij] at this; exact Nat.lt_irrefl _ this

theorem rankPerm_comp_strictMono {m n : Nat} (W : Fin m → Fin n)
    (hW : ∀ i j : Fin m, i.val < j.val → (W i).val < (W j).val)
    (τ : Fin m → Fin m) (hτ : Function.Injective τ) :
    rankPerm (fun i => W (τ i)) = τ := by
  funext i
  apply Fin.ext
  have hfilt : (finList m).filter (fun j => decide ((W (τ j)).val < (W (τ i)).val)) =
      (finList m).filter (fun j => decide ((τ j).val < (τ i).val)) := by
    congr 1; funext j
    by_cases hlt : (τ j).val < (τ i).val
    · simp [hlt, hW (τ j) (τ i) hlt]
    · simp only [hlt, decide_false, decide_eq_false_iff_not]
      intro hWlt
      have hge : (τ i).val ≤ (τ j).val := Nat.le_of_not_lt hlt
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · rw [Fin.ext heq] at hWlt; exact Nat.lt_irrefl _ hWlt
      · have := hW (τ i) (τ j) hgt; omega
  change ((finList m).filter (fun j => decide ((W (τ j)).val < (W (τ i)).val))).length = (τ i).val
  rw [hfilt]
  have hbij : List.Perm
      (((finList m).filter (fun j => decide ((τ j).val < (τ i).val))).map τ)
      ((finList m).filter (fun y => decide (y.val < (τ i).val))) := by
    apply perm_of_nodup_subset
      (nodup_map_of_inj (fun _ _ h => hτ h) (nodup_filter _ (nodup_finList m)))
      (nodup_filter _ (nodup_finList m))
    intro y
    constructor
    · intro hy
      rw [List.mem_map] at hy
      rcases hy with ⟨j, hj, rfl⟩
      rw [List.mem_filter] at hj ⊢
      exact ⟨mem_finList _, hj.2⟩
    · intro hy
      rw [List.mem_filter] at hy
      rw [List.mem_map]
      rcases fin_surj_of_inj τ hτ y with ⟨j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨mem_finList j, hy.2⟩
  have hlen1 := hbij.length_eq
  rw [List.length_map] at hlen1
  rw [hlen1]
  suffices ∀ (r : Nat) (k : Nat), k ≤ r →
      ((finList r).filter (fun y => decide (y.val < k))).length = k from
    this m (τ i).val (Nat.le_of_lt (τ i).isLt)
  intro r
  induction r with
  | zero => intro k hk; have : k = 0 := Nat.eq_zero_of_le_zero hk; subst this; rfl
  | succ r ihr =>
    intro k hk
    cases k with
    | zero =>
      have hnil : ∀ (L : List (Fin (r + 1))), L.filter (fun y => decide (y.val < 0)) = [] := by
        intro L
        induction L with
        | nil => rfl
        | cons x xs ihL =>
          change (if decide (x.val < 0) then x :: xs.filter (fun y => decide (y.val < 0))
                  else xs.filter (fun y => decide (y.val < 0))) = []
          rw [decide_eq_false (Nat.not_lt_zero x.val)]
          exact ihL
      rw [hnil]; rfl
    | succ k =>
      simp only [finList, List.filter_cons, Nat.zero_lt_succ, decide_true, ↓reduceIte,
        List.length_cons, List.filter_map]
      have hpred : (fun a : Fin r => decide ((Fin.succ a).val < k + 1)) =
          (fun a : Fin r => decide (a.val < k)) := by
        funext a; simp [Fin.val_succ]
      change ((List.filter (fun x => decide ((Fin.succ x).val < k + 1)) (finList r)).map Fin.succ).length + 1 = k + 1
      rw [List.length_map, hpred, ihr k (Nat.le_of_succ_le_succ hk)]

/-! ### FULL GENERAL-DIMENSION CAUCHY-BINET THEOREM -/

/-- **General-Dimension Cauchy-Binet Formula (Pure Init, Arbitrary Commutative Ring `K`):**
    For all `m n : Nat`, `B : Fin m → Fin n → K`, and `A : Fin n → Fin m → K`,
    `det (B · A) = ∑_{W ∈ incSubs m n} det (B_{*, W}) · det (A_{W, *})`. -/
theorem cauchy_binet {m n : Nat} (B : Fin m → Fin n → K) (A : Fin n → Fin m → K) :
    det (matMul B A) =
    sumList (incSubs m n) (fun W => det (subCols B W) ⊠ det (subRows A W)) := by
  have hstep1 : det (matMul B A) =
      sumList (allFuns m n) (fun f => prodFin m (fun i => B i (f i)) ⊠ det (fun i j => A (f i) j)) := by
    unfold det matMul
    have hinner : ∀ σ ∈ allPerms m,
        signK (permSign m σ) ⊠ prodFin m (fun i => sumFin n (fun k => B i k ⊠ A k (σ i))) =
        sumList (allFuns m n) (fun f =>
          prodFin m (fun i => B i (f i)) ⊠ (signK (permSign m σ) ⊠ prodFin m (fun i => A (f i) (σ i)))) := by
      intro σ _
      rw [prodFin_sumFin, sumList_mul_left]
      apply sumList_congr
      intro f _
      rw [prodFin_mul]
      calc signK (permSign m σ) ⊠ (prodFin m (fun i => B i (f i)) ⊠ prodFin m (fun i => A (f i) (σ i)))
          = (signK (permSign m σ) ⊠ prodFin m (fun i => B i (f i))) ⊠ prodFin m (fun i => A (f i) (σ i)) :=
              (cmul_assoc _ _ _).symm
        _ = (prodFin m (fun i => B i (f i)) ⊠ signK (permSign m σ)) ⊠ prodFin m (fun i => A (f i) (σ i)) := by
              rw [cmul_comm (signK _)]
        _ = prodFin m (fun i => B i (f i)) ⊠ (signK (permSign m σ) ⊠ prodFin m (fun i => A (f i) (σ i))) :=
              cmul_assoc _ _ _
    rw [sumList_congr (allPerms m) _ _ hinner]
    rw [sumList_swap]
    apply sumList_congr
    intro f _
    rw [← sumList_mul_left]
  rw [hstep1]
  rw [sumList_filter_add_not (allFuns m n) (isInj m n)]
  have hnoninj : sumList ((allFuns m n).filter (fun x => !(isInj m n x)))
      (fun f => prodFin m (fun i => B i (f i)) ⊠ det (fun i j => A (f i) j)) = c0 := by
    have hcongr : ∀ f ∈ (allFuns m n).filter (fun x => !(isInj m n x)),
        prodFin m (fun i => B i (f i)) ⊠ det (fun i j => A (f i) j) = c0 := by
      intro f hf
      rw [List.mem_filter] at hf
      have hnot : isInj m n f = false := by
        cases h : isInj m n f <;> simp [h] at hf ⊢
      -- Find a witness pair `a ≠ b` with `f a = f b` constructively via `find?`!
      have hex : ∃ a b : Fin m, a ≠ b ∧ f a = f b := by
        let pairs := (finList m).flatMap (fun a => (finList m).map (fun b => (a, b)))
        cases hfind : pairs.find? (fun p => decide (p.1 ≠ p.2 ∧ f p.1 = f p.2)) with
        | some p =>
          have h1 := List.find?_some hfind
          have hp := of_decide_eq_true h1
          exact ⟨p.1, p.2, hp.1, hp.2⟩
        | none =>
          exfalso
          have hinj : Function.Injective f := by
            intro a b hab
            by_cases hne : a = b
            · exact hne
            · exfalso
              have hmem : (a, b) ∈ pairs := by
                simp only [pairs, List.mem_flatMap, List.mem_map]
                exact ⟨a, mem_finList a, b, mem_finList b, rfl⟩
              have hno := List.find?_eq_none.mp hfind (a, b) hmem
              exact absurd (decide_eq_true ⟨hne, hab⟩) hno
          have htrue := (isInj_iff f).mpr hinj
          rw [hnot] at htrue; cases htrue
      rcases hex with ⟨a, b, hab, hfab⟩
      have hdet0 : det (fun i j => A (f i) j) = c0 :=
        det_eq_zero_of_eq_rows (fun i j => A (f i) j) hab (fun j => by rw [hfab])
      rw [hdet0, cmul_zero]
    rw [sumList_congr _ _ (fun _ => c0) hcongr]
    exact sumList_zero _
  rw [hnoninj, cadd_0]
  let injL := (allFuns m n).filter (isInj m n)
  let pairL := (incSubs m n).flatMap (fun W => (allPerms m).map (fun τ => (W, τ)))
  have hpair_nodup : pairL.Nodup := by
    have hflat : ∀ L : List (Fin m → Fin n), L.Nodup →
        (L.flatMap (fun W => (allPerms m).map (fun τ => (W, τ)))).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons W Ws ihL =>
        rw [List.nodup_cons] at hL
        change (((allPerms m).map (fun τ => (W, τ))) ++
          Ws.flatMap (fun W' => (allPerms m).map (fun τ => (W', τ)))).Nodup
        rw [List.nodup_append]
        refine ⟨nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) (nodup_allPerms m), ihL hL.2, ?_⟩
        intro p₁ hp₁ p₂ hp₂ heq
        subst heq
        rw [List.mem_map] at hp₁
        rw [List.mem_flatMap] at hp₂
        rcases hp₁ with ⟨τ₁, _, rfl⟩
        rcases hp₂ with ⟨W₂, hW₂, hmem⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨τ₂, _, hp⟩
        have hW_eq := (Prod.mk.inj hp).1
        exact hL.1 (hW_eq ▸ hW₂)
    exact hflat (incSubs m n) (nodup_incSubs m n)
  have hbij := sumList_reindex_bij pairL injL hpair_nodup (nodup_filter _ (nodup_allFuns m n))
    (fun p i => p.1 (p.2 i))
    (fun p hp => by
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨W, hW, hp'⟩
      rw [List.mem_map] at hp'
      rcases hp' with ⟨τ, hτ, rfl⟩
      rw [List.mem_filter]
      refine ⟨mem_allFuns _, (isInj_iff _).mpr ?_⟩
      have hWm := strictMono_inj ((mem_incSubs W).mp hW)
      have hτm := (mem_allPerms τ).mp hτ
      intro i j hij; exact hτm (hWm hij))
    (fun p₁ hp₁ p₂ hp₂ heq => by
      rw [List.mem_flatMap] at hp₁ hp₂
      rcases hp₁ with ⟨W₁, hW₁, hp₁'⟩; rw [List.mem_map] at hp₁'; rcases hp₁' with ⟨τ₁, hτ₁, rfl⟩
      rcases hp₂ with ⟨W₂, hW₂, hp₂'⟩; rw [List.mem_map] at hp₂'; rcases hp₂' with ⟨τ₂, hτ₂, rfl⟩
      have hW₁m := (mem_incSubs W₁).mp hW₁
      have hW₂m := (mem_incSubs W₂).mp hW₂
      have hτ₁m := (mem_allPerms τ₁).mp hτ₁
      have hτ₂m := (mem_allPerms τ₂).mp hτ₂
      have hτeq : τ₁ = τ₂ := by
        have r1 := rankPerm_comp_strictMono W₁ hW₁m τ₁ hτ₁m
        have r2 := rankPerm_comp_strictMono W₂ hW₂m τ₂ hτ₂m
        rw [← r1, ← r2]; exact congrArg rankPerm heq
      subst hτeq
      have hWeq : W₁ = W₂ := by
        funext j
        rcases fin_surj_of_inj τ₁ hτ₁m j with ⟨i, rfl⟩
        exact congrFun heq i
      rw [hWeq])
    (fun f hf => by
      rw [List.mem_filter] at hf
      have hfinj := (isInj_iff f).mp hf.2
      let τ := rankPerm f
      have hτinj : Function.Injective τ := rankPerm_inj f hfinj
      let W : Fin m → Fin n := fun j => f (invPerm τ j)
      have hWmono : ∀ i j : Fin m, i.val < j.val → (W i).val < (W j).val := by
        intro i j hij
        rw [← rankPerm_lt_iff f hfinj]
        change (τ (invPerm τ i)).val < (τ (invPerm τ j)).val
        rw [invPerm_right τ hτinj i, invPerm_right τ hτinj j]
        exact hij
      refine ⟨(W, τ), ?_, ?_⟩
      · rw [List.mem_flatMap]
        refine ⟨W, (mem_incSubs W).mpr hWmono, ?_⟩
        rw [List.mem_map]
        exact ⟨τ, (mem_allPerms τ).mpr hτinj, rfl⟩
      · funext i; simp only [W]; rw [invPerm_left τ hτinj i])
    (fun f => prodFin m (fun i => B i (f i)) ⊠ det (fun i j => A (f i) j))
  rw [← hbij]
  rw [sumList_flatMap]
  apply sumList_congr
  intro W _
  rw [sumList_map]
  have hterm : ∀ τ ∈ allPerms m,
      prodFin m (fun i => B i (W (τ i))) ⊠ det (fun i j => A (W (τ i)) j) =
      (signK (permSign m τ) ⊠ prodFin m (fun i => subCols B W i (τ i))) ⊠ det (subRows A W) := by
    intro τ hτm
    have hτ := (mem_allPerms τ).mp hτm
    have hperm_det := det_permute_rows (subRows A W) τ hτ
    change prodFin m (fun i => B i (W (τ i))) ⊠ det (fun i j => subRows A W (τ i) j) = _
    rw [hperm_det]
    change prodFin m (fun i => subCols B W i (τ i)) ⊠ (signK (permSign m τ) ⊠ det (subRows A W)) = _
    rw [← cmul_assoc, cmul_comm (prodFin m _) (signK _)]
  rw [sumList_congr (allPerms m) _ _ hterm]
  rw [← sumList_mul_right]
  rfl

/-- Corollary: `det (B · A) = det B · det A` for square `m × m` matrices over any commutative ring `K`. -/
theorem det_mul {m : Nat} (B A : Fin m → Fin m → K) :
    det (matMul B A) = det B ⊠ det A := by
  rw [cauchy_binet]
  have hid_only : ∀ W : Fin m → Fin m, (∀ i j : Fin m, i.val < j.val → (W i).val < (W j).val) → W = id := by
    intro W hW
    have hge : ∀ k : Nat, ∀ i : Fin m, i.val = k → i.val ≤ (W i).val := by
      intro k
      induction k with
      | zero => intro i hi; rw [hi]; exact Nat.zero_le _
      | succ k ihk =>
        intro i hi
        have hlt_m : k < m := by omega
        let i' : Fin m := ⟨k, hlt_m⟩
        have h1 : k ≤ (W i').val := ihk i' rfl
        have h2 : (W i').val < (W i).val := hW i' i (by change k < i.val; omega)
        omega
    have hle : ∀ d : Nat, ∀ j : Fin m, m - 1 - j.val = d → (W j).val ≤ j.val := by
      intro d
      induction d with
      | zero =>
        intro j hj
        have : j.val = m - 1 := by omega
        have := (W j).isLt
        omega
      | succ d ihd =>
        intro j hj
        have hsucc_lt : j.val + 1 < m := by omega
        let j' : Fin m := ⟨j.val + 1, hsucc_lt⟩
        have hle' := ihd j' (by change m - 1 - (j.val + 1) = d; omega)
        have hlt := hW j j' (by change j.val < j.val + 1; omega)
        change (W j').val ≤ j.val + 1 at hle'
        omega
    funext i
    exact Fin.ext (Nat.le_antisymm (hle (m - 1 - i.val) i rfl) (hge i.val i rfl))
  have hinc_eq : incSubs m m = [id] := by
    have hperm : List.Perm (incSubs m m) [id] := by
      apply perm_of_nodup_subset (nodup_incSubs m m) (by simp)
      intro W
      rw [mem_incSubs, List.mem_singleton]
      constructor
      · exact hid_only W
      · rintro rfl i j hij; exact hij
    exact List.Perm.eq_singleton hperm
  rw [hinc_eq, sumList_cons, sumList_nil, cadd_0]
  rfl

/-- Principal submatrix identity `(A * B)_{W, W} = A_{W, *} * B_{*, W}`, hence
    `det ((A * B)_{W, W}) = det (A_{W, *}) * det (B_{*, W})`. -/
theorem det_subPrincipal_factor {m n : Nat} (A : Fin n → Fin m → K) (B : Fin m → Fin n → K)
    (W : Fin m → Fin n) :
    det (subPrincipal (matMul A B) W) = det (subRows A W) ⊠ det (subCols B W) := by
  have hmat : subPrincipal (matMul A B) W = matMul (subRows A W) (subCols B W) := by
    funext i j; rfl
  rw [hmat, det_mul]

/-- **MAIN PRINCIPAL-MINOR EXISTENCE THEOREM OVER ANY LOCAL RING `K`:**
    If `B · A = I_m`, then there exists `W ∈ incSubs m n` such that
    `det (B_{*, W})`, `det (A_{W, *})`, and `det ((A · B)_{W, W})` are ALL units in `K`! -/
theorem exists_invertible_principal_minor_local {K : Type u} [LocalCRing K] {m n : Nat}
    (B : Fin m → Fin n → K) (A : Fin n → Fin m → K) (hBA : matMul B A = idMat m) :
    ∃ W ∈ incSubs m n,
      IsUnit (det (subCols B W)) ∧
      IsUnit (det (subRows A W)) ∧
      IsUnit (det (subPrincipal (matMul A B) W)) := by
  have hsum : sumList (incSubs m n) (fun W => det (subCols B W) ⊠ det (subRows A W)) = c1 := by
    rw [← cauchy_binet B A, hBA, det_id]
  have hu : IsUnit (sumList (incSubs m n) (fun W => det (subCols B W) ⊠ det (subRows A W))) := by
    rw [hsum]; exact isUnit_one
  rcases sumList_exists_unit (incSubs m n) _ hu with ⟨W, hW, huW⟩
  refine ⟨W, hW, isUnit_of_mul_left huW, isUnit_of_mul_right huW, ?_⟩
  rw [det_subPrincipal_factor, cmul_comm]
  exact huW

/-- Specialization to ANY field `K` (arbitrary characteristic!). -/
theorem exists_invertible_principal_minor_field {K : Type u} [KField K] {m n : Nat}
    (B : Fin m → Fin n → K) (A : Fin n → Fin m → K) (hBA : matMul B A = idMat m) :
    ∃ W ∈ incSubs m n,
      det (subCols B W) ≠ c0 ∧
      det (subRows A W) ≠ c0 ∧
      det (subPrincipal (matMul A B) W) ≠ c0 := by
  rcases exists_invertible_principal_minor_local B A hBA with ⟨W, hW, h1, h2, h3⟩
  exact ⟨W, hW, (isUnit_iff_ne_zero _).mp h1, (isUnit_iff_ne_zero _).mp h2, (isUnit_iff_ne_zero _).mp h3⟩

/-! ### Classical Adjugate & Cramer Matrix Inverse (Arbitrary `m`, Arbitrary `CRing K`) -/

def replaceRowWithBasis {m : Nat} (M : Fin m → Fin m → K) (r c : Fin m) : Fin m → Fin m → K :=
  fun i j => if i = r then (if j = c then c1 else c0) else M i j

def adjugate {m : Nat} (M : Fin m → Fin m → K) : Fin m → Fin m → K :=
  fun j i => det (replaceRowWithBasis M i j)

theorem det_row_linear {m : Nat} (M : Fin m → Fin m → K) (r : Fin m) (v : Fin m → K) :
    det (fun i j => if i = r then v j else M i j) =
    sumFin m (fun c => v c ⊠ det (replaceRowWithBasis M r c)) := by
  unfold det replaceRowWithBasis sumFin
  have hrhs : ∀ c ∈ finList m,
      v c ⊠ sumList (allPerms m) (fun σ =>
        signK (permSign m σ) ⊠ prodFin m (fun i => if i = r then (if σ i = c then c1 else c0) else M i (σ i))) =
      sumList (allPerms m) (fun σ =>
        if σ r = c then signK (permSign m σ) ⊠ (v c ⊠ prodFin m (fun i => if i = r then c1 else M i (σ i)))
        else c0) := by
    intro c _
    rw [sumList_mul_left]
    apply sumList_congr
    intro σ _
    by_cases hrc : σ r = c
    · simp only [hrc, ↓reduceIte]
      have hp : prodFin m (fun i => if i = r then (if σ i = c then c1 else c0) else M i (σ i)) =
          prodFin m (fun i => if i = r then c1 else M i (σ i)) :=
        prodFin_congr _ _ (fun i => by by_cases hir : i = r <;> simp [hir, hrc])
      rw [hp, ← cmul_assoc, cmul_comm (v c) (signK _), cmul_assoc]
    · simp only [hrc, ↓reduceIte]
      have hzero : prodFin m (fun i => if i = r then (if σ i = c then c1 else c0) else M i (σ i)) = c0 := by
        suffices ∀ (k : Nat) (g : Fin k → K), (∃ j, g j = c0) → prodFin k g = c0 by
          exact this m _ ⟨r, by simp [hrc]⟩
        intro k
        induction k with
        | zero => intro _ ⟨j, _⟩; exact j.elim0
        | succ k ihk =>
          intro g ⟨j, hj⟩
          cases j using Fin.cases with
          | zero => simp [prodFin, hj, czero_mul]
          | succ j' => simp only [prodFin]; rw [ihk _ ⟨j', hj⟩, cmul_zero]
      rw [hzero, cmul_zero, cmul_zero]
  rw [sumList_congr (finList m) _ _ hrhs, sumList_swap]
  apply sumList_congr
  intro σ _
  have hsingle : ∀ (L : List (Fin m)), L.Nodup → σ r ∈ L →
      sumList L (fun c => if σ r = c then
        signK (permSign m σ) ⊠ (v c ⊠ prodFin m (fun i => if i = r then c1 else M i (σ i)))
        else c0) =
      signK (permSign m σ) ⊠ (v (σ r) ⊠ prodFin m (fun i => if i = r then c1 else M i (σ i))) := by
    intro L hnd hmem
    induction L with
    | nil => cases hmem
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [sumList]
      by_cases hx : σ r = x
      · subst hx
        simp only [↓reduceIte]
        have hrest : sumList xs (fun c => if σ r = c then
            signK (permSign m σ) ⊠ (v c ⊠ prodFin m (fun i => if i = r then c1 else M i (σ i)))
            else c0) = c0 := by
          rw [sumList_congr xs _ (fun _ => c0) (fun y hy => by
            have : σ r ≠ y := fun h => hnd.1 (h ▸ hy)
            simp [this])]
          exact sumList_zero xs
        rw [hrest, cadd_0]
      · simp only [hx, ↓reduceIte, c0_add]
        simp only [List.mem_cons] at hmem
        exact ih hnd.2 (hmem.resolve_left hx)
  rw [hsingle (finList m) (nodup_finList m) (mem_finList _)]
  congr 1
  have hfactor : ∀ (k : Nat) (r₀ : Fin k) (val : K) (g : Fin k → K),
      prodFin k (fun i => if i = r₀ then val else g i) =
      val ⊠ prodFin k (fun i => if i = r₀ then c1 else g i) := by
    intro k
    induction k with
    | zero => intro r₀; exact r₀.elim0
    | succ k ihk =>
      intro r₀ val g
      cases r₀ using Fin.cases with
      | zero =>
        change (if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then val else g ⟨0, Nat.zero_lt_succ k⟩) ⊠
            prodFin k (fun i => if i.succ = ⟨0, Nat.zero_lt_succ k⟩ then val else g i.succ) =
          val ⊠ ((if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then c1 else g ⟨0, Nat.zero_lt_succ k⟩) ⊠
            prodFin k (fun i => if i.succ = ⟨0, Nat.zero_lt_succ k⟩ then c1 else g i.succ))
        simp only [↓reduceIte, c1_mul]
        exact congrArg (cmul val) (prodFin_congr _ _ (fun i => by simp [Fin.succ_ne_zero]))
      | succ r' =>
        have hne : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm
        change (if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = r'.succ then val else g ⟨0, Nat.zero_lt_succ k⟩) ⊠
            prodFin k (fun i => if i.succ = r'.succ then val else g i.succ) =
          val ⊠ ((if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = r'.succ then c1 else g ⟨0, Nat.zero_lt_succ k⟩) ⊠
            prodFin k (fun i => if i.succ = r'.succ then c1 else g i.succ))
        simp only [hne, ↓reduceIte]
        have hsub1 : (fun i : Fin k => if i.succ = r'.succ then val else g i.succ) =
            (fun i : Fin k => if i = r' then val else g i.succ) := by
          funext i; simp [Fin.succ_inj]
        have hsub2 : (fun i : Fin k => if i.succ = r'.succ then c1 else g i.succ) =
            (fun i : Fin k => if i = r' then c1 else g i.succ) := by
          funext i; simp [Fin.succ_inj]
        rw [hsub1, hsub2, ihk r' val (fun i => g i.succ)]
        rw [← cmul_assoc, cmul_comm (g _) val, cmul_assoc]
  have hconv : (fun i => if i = r then v (σ i) else M i (σ i)) =
      (fun i => if i = r then v (σ r) else M i (σ i)) := by
    funext i; by_cases hir : i = r <;> simp [hir]
  change prodFin m (fun i => if i = r then v (σ i) else M i (σ i)) = _
  rw [hconv]
  exact hfactor m r (v (σ r)) (fun i => M i (σ i))

theorem matMul_adjugate {m : Nat} (M : Fin m → Fin m → K) :
    matMul M (adjugate M) = fun i j => if i = j then det M else c0 := by
  funext i j
  unfold matMul adjugate
  rw [← det_row_linear M j (fun c => M i c)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    congr 1; funext r c
    by_cases hri : r = i <;> simp [hri]
  · simp only [hij, ↓reduceIte]
    exact det_eq_zero_of_eq_rows _ hij (fun c => by simp [hij])

theorem matMul_assoc {m n p q : Nat}
    (A : Fin m → Fin n → K) (B : Fin n → Fin p → K) (C : Fin p → Fin q → K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i l
  unfold matMul sumFin
  have h1 : sumList (finList p) (fun j => sumList (finList n) (fun k => A i k ⊠ B k j) ⊠ C j l) =
      sumList (finList p) (fun j => sumList (finList n) (fun k => A i k ⊠ (B k j ⊠ C j l))) := by
    apply sumList_congr; intro j _
    rw [sumList_mul_right]
    exact sumList_congr _ _ _ (fun k _ => cmul_assoc _ _ _)
  rw [h1, sumList_swap]
  apply sumList_congr; intro k _
  rw [← sumList_mul_left]

theorem matMul_idMat {m n : Nat} (A : Fin m → Fin n → K) : matMul A (idMat n) = A := by
  funext i j
  unfold matMul idMat sumFin
  have hterm : ∀ k ∈ finList n, A i k ⊠ (if k = j then c1 else c0) = if k = j then A i j else c0 := by
    intro k _
    by_cases hkj : k = j
    · subst hkj; simp [cmul_1]
    · simp [hkj, cmul_zero]
  rw [sumList_congr _ _ _ hterm]
  suffices ∀ (L : List (Fin n)), L.Nodup → j ∈ L →
      sumList L (fun k => if k = j then A i j else c0) = A i j from
    this (finList n) (nodup_finList n) (mem_finList j)
  intro L hnd hmem
  induction L with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [sumList]
    by_cases hx : x = j
    · subst hx
      simp only [↓reduceIte]
      have hrest : sumList xs (fun k => if k = x then A i x else c0) = c0 := by
        rw [sumList_congr xs _ (fun _ => c0) (fun y hy => by
          have : y ≠ x := fun h => hnd.1 (h ▸ hy)
          simp [this])]
        exact sumList_zero xs
      rw [hrest, cadd_0]
    · simp only [hx, ↓reduceIte, c0_add]
      simp only [List.mem_cons] at hmem
      exact ih hnd.2 (hmem.resolve_left (Ne.symm hx))

theorem idMat_matMul {m n : Nat} (A : Fin m → Fin n → K) : matMul (idMat m) A = A := by
  funext i j
  unfold matMul idMat sumFin
  have hterm : ∀ k ∈ finList m, (if i = k then c1 else c0) ⊠ A k j = if i = k then A i j else c0 := by
    intro k _
    by_cases hik : i = k
    · subst hik; simp [c1_mul]
    · simp [hik, czero_mul]
  rw [sumList_congr _ _ _ hterm]
  suffices ∀ (L : List (Fin m)), L.Nodup → i ∈ L →
      sumList L (fun k => if i = k then A i j else c0) = A i j from
    this (finList m) (nodup_finList m) (mem_finList i)
  intro L hnd hmem
  induction L with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [sumList]
    by_cases hx : i = x
    · subst hx
      simp only [↓reduceIte]
      have hrest : sumList xs (fun k => if i = k then A i j else c0) = c0 := by
        rw [sumList_congr xs _ (fun _ => c0) (fun y hy => by
          have : i ≠ y := fun h => hnd.1 (h ▸ hy)
          simp [this])]
        exact sumList_zero xs
      rw [hrest, cadd_0]
    · simp only [hx, ↓reduceIte, c0_add]
      simp only [List.mem_cons] at hmem
      exact ih hnd.2 (hmem.resolve_left hx)

theorem transpose_matMul {m n p : Nat} (A : Fin m → Fin n → K) (B : Fin n → Fin p → K) :
    transpose (matMul A B) = matMul (transpose B) (transpose A) := by
  funext i j
  unfold transpose matMul sumFin
  exact sumList_congr _ _ _ (fun k _ => cmul_comm _ _)

/-- **Cramer Inverse Theorem (Arbitrary `m`, Arbitrary Commutative Ring `K`):**
    If `IsUnit (det M)`, then `M` has an explicit two-sided matrix inverse `N`
    satisfying `M · N = I_m` and `N · M = I_m`. -/
theorem exists_mat_inv_of_isUnit_det {m : Nat} (M : Fin m → Fin m → K)
    (hu : IsUnit (det M)) :
    ∃ N : Fin m → Fin m → K, matMul M N = idMat m ∧ matMul N M = idMat m := by
  rcases hu with ⟨d, hd⟩
  let NR : Fin m → Fin m → K := fun i j => d ⊠ adjugate M i j
  let NL : Fin m → Fin m → K := transpose (fun i j => d ⊠ adjugate (transpose M) i j)
  have hR : matMul M NR = idMat m := by
    funext i j
    have h1 := congrFun (congrFun (matMul_adjugate M) i) j
    unfold matMul NR sumFin
    have hpull : sumList (finList m) (fun k => M i k ⊠ (d ⊠ adjugate M k j)) =
        d ⊠ sumList (finList m) (fun k => M i k ⊠ adjugate M k j) := by
      rw [sumList_mul_left]
      exact sumList_congr _ _ _ (fun k _ => by rw [← cmul_assoc, cmul_comm (M i k) d, cmul_assoc])
    rw [hpull]
    change d ⊠ (matMul M (adjugate M) i j) = idMat m i j
    rw [h1]
    unfold idMat
    by_cases hij : i = j
    · simp [hij, cmul_comm d (det M), hd]
    · simp [hij, cmul_zero]
  have hL : matMul NL M = idMat m := by
    have hRt : matMul (transpose M) (fun i j => d ⊠ adjugate (transpose M) i j) = idMat m := by
      funext i j
      have h1 := congrFun (congrFun (matMul_adjugate (transpose M)) i) j
      unfold matMul sumFin
      have hpull : sumList (finList m) (fun k => transpose M i k ⊠ (d ⊠ adjugate (transpose M) k j)) =
          d ⊠ sumList (finList m) (fun k => transpose M i k ⊠ adjugate (transpose M) k j) := by
        rw [sumList_mul_left]
        exact sumList_congr _ _ _ (fun k _ => by rw [← cmul_assoc, cmul_comm _ d, cmul_assoc])
      rw [hpull]
      change d ⊠ (matMul (transpose M) (adjugate (transpose M)) i j) = idMat m i j
      rw [h1, det_transpose]
      unfold idMat
      by_cases hij : i = j
      · simp [hij, cmul_comm d (det M), hd]
      · simp [hij, cmul_zero]
    have ht := congrArg transpose hRt
    rw [transpose_matMul] at ht
    have htid : transpose (idMat m : Fin m → Fin m → K) = idMat m := by
      funext i j; unfold transpose idMat
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := fun e => h e.symm
        simp [h, h']
    have htt : transpose (transpose M) = M := by funext i j; rfl
    rw [htid, htt] at ht
    exact ht
  have heq : NL = NR := by
    calc NL = matMul NL (idMat m) := (matMul_idMat NL).symm
      _ = matMul NL (matMul M NR) := by rw [hR]
      _ = matMul (matMul NL M) NR := (matMul_assoc NL M NR).symm
      _ = matMul (idMat m) NR := by rw [hL]
      _ = NR := idMat_matMul NR
  exact ⟨NR, hR, heq ▸ hL⟩

end Det
end MonomialRetracts
