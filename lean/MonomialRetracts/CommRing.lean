/-!
# Commutative Rings, Local Rings, Fields, and Finite Sums/Products (Pure Init)

Self-contained algebraic foundations for the complete resolution of
Epstein & Nguyen (J. Pure Appl. Algebra 218, 2014, Conjecture 6.1).
Uses only Lean 4 `Init` (no Mathlib, no external packages).
-/

namespace MonomialRetracts

/-- A commutative ring with identity `1`. -/
class CRing (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section CRingBasic
variable {K : Type u} [CRing K]

def c0 : K := CRing.zero
def c1 : K := CRing.one
def cadd (a b : K) : K := CRing.add a b
def cmul (a b : K) : K := CRing.mul a b
def cneg (a : K) : K := CRing.neg a

infixl:65 " ⊞ " => cadd
infixl:70 " ⊠ " => cmul
prefix:75 "⊟" => cneg

def csub (a b : K) : K := a ⊞ (⊟b)
infixl:65 " ⊟₂ " => csub

theorem cadd_assoc (a b c : K) : (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c) := CRing.add_assoc a b c
theorem c0_add (a : K) : c0 ⊞ a = a := CRing.zero_add a
theorem cadd_comm (a b : K) : a ⊞ b = b ⊞ a := CRing.add_comm a b
theorem cneg_add (a : K) : (⊟a) ⊞ a = c0 := CRing.add_left_neg a
theorem cmul_assoc (a b c : K) : (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c) := CRing.mul_assoc a b c
theorem c1_mul (a : K) : c1 ⊠ a = a := CRing.one_mul a
theorem cmul_comm (a b : K) : a ⊠ b = b ⊠ a := CRing.mul_comm a b
theorem cmul_add (a b c : K) : a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c) := CRing.left_distrib a b c

theorem cadd_0 (a : K) : a ⊞ c0 = a := by
  rw [cadd_comm, c0_add]

theorem cadd_neg (a : K) : a ⊞ (⊟a) = c0 := by
  rw [cadd_comm, cneg_add]

theorem cmul_1 (a : K) : a ⊠ c1 = a := by
  rw [cmul_comm, c1_mul]

theorem cadd_mul (a b c : K) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [cmul_comm, cmul_add, cmul_comm c a, cmul_comm c b]

theorem cadd_left_cancel {a b c : K} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊟a) ⊞ (a ⊞ b) = (⊟a) ⊞ (a ⊞ c) := congrArg (cadd (⊟a)) h
  rw [← cadd_assoc, ← cadd_assoc, cneg_add, c0_add, c0_add] at h1
  exact h1

theorem cneg_unique {a b : K} (h : a ⊞ b = c0) : b = ⊟a := by
  apply cadd_left_cancel (a := a)
  rw [h, cadd_neg]

theorem cneg_zero : (⊟(c0 : K)) = c0 := by
  symm; apply cneg_unique; exact c0_add c0

theorem cneg_neg (a : K) : ⊟(⊟a) = a := by
  symm; apply cneg_unique; exact cneg_add a

theorem cneg_add_distrib (a b : K) : ⊟(a ⊞ b) = (⊟a) ⊞ (⊟b) := by
  symm; apply cneg_unique
  calc (a ⊞ b) ⊞ ((⊟a) ⊞ (⊟b))
      = (a ⊞ (⊟a)) ⊞ (b ⊞ (⊟b)) := by
          rw [cadd_assoc, ← cadd_assoc b, cadd_comm b (⊟a), cadd_assoc (⊟a) b, ← cadd_assoc]
    _ = c0 ⊞ c0 := by rw [cadd_neg, cadd_neg]
    _ = c0 := c0_add c0

theorem cmul_zero (a : K) : a ⊠ c0 = c0 := by
  apply cadd_left_cancel (a := a ⊠ c0)
  rw [← cmul_add, c0_add, cadd_0]

theorem czero_mul (a : K) : c0 ⊠ a = c0 := by
  rw [cmul_comm, cmul_zero]

theorem cmul_neg (a b : K) : a ⊠ (⊟b) = ⊟(a ⊠ b) := by
  apply cneg_unique
  rw [← cmul_add, cadd_neg, cmul_zero]

theorem cneg_mul (a b : K) : (⊟a) ⊠ b = ⊟(a ⊠ b) := by
  rw [cmul_comm, cmul_neg, cmul_comm]

theorem cneg_one_mul (a : K) : (⊟c1) ⊠ a = ⊟a := by
  rw [cneg_mul, c1_mul]

theorem csub_self (a : K) : a ⊟₂ a = c0 := cadd_neg a

theorem csub_eq_zero_iff (a b : K) : a ⊟₂ b = c0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a ⊟₂ b) ⊞ b = c0 ⊞ b := congrArg (fun x => x ⊞ b) h
    rw [c0_add] at h1
    unfold csub at h1
    rw [cadd_assoc, cneg_add, cadd_0] at h1
    exact h1
  · intro h; rw [h]; exact csub_self b

/-- Unit predicate in a commutative ring. -/
def IsUnit (a : K) : Prop := ∃ b : K, a ⊠ b = c1

theorem isUnit_one : IsUnit (c1 : K) := ⟨c1, c1_mul c1⟩

theorem isUnit_mul {a b : K} (ha : IsUnit a) (hb : IsUnit b) : IsUnit (a ⊠ b) := by
  rcases ha with ⟨a', ha'⟩
  rcases hb with ⟨b', hb'⟩
  refine ⟨b' ⊠ a', ?_⟩
  calc (a ⊠ b) ⊠ (b' ⊠ a')
      = a ⊠ ((b ⊠ b') ⊠ a') := by rw [cmul_assoc, ← cmul_assoc b]
    _ = a ⊠ (c1 ⊠ a') := by rw [hb']
    _ = a ⊠ a' := by rw [c1_mul]
    _ = c1 := ha'

theorem isUnit_of_mul_left {a b : K} (h : IsUnit (a ⊠ b)) : IsUnit a := by
  rcases h with ⟨c, hc⟩
  exact ⟨b ⊠ c, by rw [← cmul_assoc, hc]⟩

theorem isUnit_of_mul_right {a b : K} (h : IsUnit (a ⊠ b)) : IsUnit b := by
  rw [cmul_comm] at h
  exact isUnit_of_mul_left h

theorem isUnit_neg {a : K} (h : IsUnit a) : IsUnit (⊟a) := by
  rcases h with ⟨b, hb⟩
  refine ⟨⊟b, ?_⟩
  rw [cneg_mul, cmul_neg, cneg_neg, hb]

/-- Sign embedding `Bool → K` (`false ↦ 1`, `true ↦ -1`). -/
def signK (b : Bool) : K := if b then ⊟c1 else c1

theorem signK_false : (signK false : K) = c1 := rfl
theorem signK_true : (signK true : K) = ⊟c1 := rfl

theorem signK_xor (a b : Bool) : (signK (xor a b) : K) = signK a ⊠ signK b := by
  cases a <;> cases b <;> simp [signK]
  · exact (c1_mul c1).symm
  · exact (c1_mul (⊟c1)).symm
  · exact (cmul_1 (⊟c1)).symm
  · rw [cneg_mul, cmul_neg, cneg_neg, c1_mul]

theorem signK_not (a : Bool) : (signK (!a) : K) = ⊟(signK a) := by
  cases a <;> simp [signK]
  exact (cneg_neg c1).symm

/-! ### Finite sums over Lists and `Fin n` -/

def sumList {α : Type v} (L : List α) (f : α → K) : K :=
  match L with
  | [] => c0
  | x :: xs => f x ⊞ sumList xs f

theorem sumList_nil {α : Type v} (f : α → K) : sumList ([] : List α) f = c0 := rfl

theorem sumList_cons {α : Type v} (x : α) (xs : List α) (f : α → K) :
    sumList (x :: xs) f = f x ⊞ sumList xs f := rfl

theorem sumList_append {α : Type v} (L₁ L₂ : List α) (f : α → K) :
    sumList (L₁ ++ L₂) f = sumList L₁ f ⊞ sumList L₂ f := by
  induction L₁ with
  | nil => simp [sumList, c0_add]
  | cons x xs ih => simp [sumList, ih, cadd_assoc]

theorem sumList_congr {α : Type v} (L : List α) (f g : α → K)
    (h : ∀ x ∈ L, f x = g x) : sumList L f = sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumList_zero {α : Type v} (L : List α) : sumList L (fun _ => (c0 : K)) = c0 := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumList, ih, c0_add]

theorem sumList_add {α : Type v} (L : List α) (f g : α → K) :
    sumList L (fun x => f x ⊞ g x) = sumList L f ⊞ sumList L g := by
  induction L with
  | nil => exact (c0_add c0).symm
  | cons x xs ih =>
    simp only [sumList]
    rw [ih]
    calc (f x ⊞ g x) ⊞ (sumList xs f ⊞ sumList xs g)
        = (f x ⊞ (g x ⊞ sumList xs f)) ⊞ sumList xs g := by rw [cadd_assoc, cadd_assoc, cadd_assoc]
      _ = (f x ⊞ (sumList xs f ⊞ g x)) ⊞ sumList xs g := by rw [cadd_comm (g x)]
      _ = (f x ⊞ sumList xs f) ⊞ (g x ⊞ sumList xs g) := by rw [← cadd_assoc, cadd_assoc]

theorem sumList_neg {α : Type v} (L : List α) (f : α → K) :
    sumList L (fun x => ⊟(f x)) = ⊟(sumList L f) := by
  induction L with
  | nil => exact cneg_zero.symm
  | cons x xs ih =>
    simp only [sumList]
    rw [ih, cneg_add_distrib]

theorem sumList_mul_left {α : Type v} (c : K) (L : List α) (f : α → K) :
    c ⊠ sumList L f = sumList L (fun x => c ⊠ f x) := by
  induction L with
  | nil => exact cmul_zero c
  | cons x xs ih => simp only [sumList]; rw [cmul_add, ih]

theorem sumList_mul_right {α : Type v} (L : List α) (f : α → K) (c : K) :
    sumList L f ⊠ c = sumList L (fun x => f x ⊠ c) := by
  rw [cmul_comm, sumList_mul_left]
  exact sumList_congr L _ _ (fun x _ => cmul_comm c (f x))

theorem sumList_map {α : Type v} {β : Type w} (L : List α) (g : α → β) (f : β → K) :
    sumList (L.map g) f = sumList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumList, ih]

theorem sumList_flatMap {α : Type v} {β : Type w} (L : List α) (g : α → List β) (f : β → K) :
    sumList (L.flatMap g) f = sumList L (fun x => sumList (g x) f) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change sumList (g x ++ xs.flatMap g) f = sumList (g x) f ⊞ sumList xs (fun y => sumList (g y) f)
    rw [sumList_append, ih]

theorem sumList_swap {α : Type v} {β : Type w} (L₁ : List α) (L₂ : List β) (f : α → β → K) :
    sumList L₁ (fun a => sumList L₂ (fun b => f a b)) =
    sumList L₂ (fun b => sumList L₁ (fun a => f a b)) := by
  induction L₁ with
  | nil => simp [sumList, sumList_zero]
  | cons x xs ih =>
    simp only [sumList]
    rw [ih, ← sumList_add]

theorem sumList_filter_add_not {α : Type v} (L : List α) (p : α → Bool) (f : α → K) :
    sumList L f = sumList (L.filter p) f ⊞ sumList (L.filter (fun x => !p x)) f := by
  induction L with
  | nil => exact (c0_add c0).symm
  | cons x xs ih =>
    cases hpx : p x
    · simp only [List.filter, hpx, Bool.not_false, sumList]
      rw [ih]
      calc f x ⊞ (sumList (xs.filter p) f ⊞ sumList (xs.filter (fun y => !p y)) f)
          = (f x ⊞ sumList (xs.filter p) f) ⊞ sumList (xs.filter (fun y => !p y)) f := (cadd_assoc _ _ _).symm
        _ = (sumList (xs.filter p) f ⊞ f x) ⊞ sumList (xs.filter (fun y => !p y)) f := by rw [cadd_comm (f x)]
        _ = sumList (xs.filter p) f ⊞ (f x ⊞ sumList (xs.filter (fun y => !p y)) f) := cadd_assoc _ _ _
    · simp only [List.filter, hpx, Bool.not_true, sumList]
      rw [ih, cadd_assoc]

theorem sumList_of_perm {α : Type v} {L₁ L₂ : List α} (f : α → K)
    (h : List.Perm L₁ L₂) : sumList L₁ f = sumList L₂ f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumList, ih]
  | swap x y l =>
    simp only [sumList]
    rw [← cadd_assoc, cadd_comm (f y) (f x), cadd_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Finite product over `Fin m`. -/
def prodFin : (m : Nat) → (Fin m → K) → K
  | 0, _ => c1
  | m + 1, f => f ⟨0, Nat.zero_lt_succ m⟩ ⊠ prodFin m (fun i => f i.succ)

theorem prodFin_congr {m : Nat} (f g : Fin m → K) (h : ∀ i, f i = g i) :
    prodFin m f = prodFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prodFin]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih _ _ (fun i => h i.succ)]

theorem prodFin_mul {m : Nat} (f g : Fin m → K) :
    prodFin m (fun i => f i ⊠ g i) = prodFin m f ⊠ prodFin m g := by
  induction m with
  | zero => exact (c1_mul c1).symm
  | succ m ih =>
    simp only [prodFin]
    rw [ih]
    have h1 := cmul_assoc (f ⟨0, Nat.zero_lt_succ m⟩) (g ⟨0, Nat.zero_lt_succ m⟩)
      (prodFin m (fun i => f i.succ) ⊠ prodFin m (fun i => g i.succ))
    have h2 := cmul_assoc (g ⟨0, Nat.zero_lt_succ m⟩) (prodFin m (fun i => f i.succ))
      (prodFin m (fun i => g i.succ))
    have h3 := cmul_comm (g ⟨0, Nat.zero_lt_succ m⟩) (prodFin m (fun i => f i.succ))
    have h4 := cmul_assoc (prodFin m (fun i => f i.succ)) (g ⟨0, Nat.zero_lt_succ m⟩)
      (prodFin m (fun i => g i.succ))
    have h5 := cmul_assoc (f ⟨0, Nat.zero_lt_succ m⟩) (prodFin m (fun i => f i.succ))
      (g ⟨0, Nat.zero_lt_succ m⟩ ⊠ prodFin m (fun i => g i.succ))
    rw [h1, ← h2, h3, h4, ← h5]

theorem prodFin_one {m : Nat} : prodFin m (fun _ => (c1 : K)) = c1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [prodFin, ih, c1_mul]

/-- List of all `Fin n` elements in order `0, 1, ..., n-1`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [finList]
    | succ j =>
      simp only [finList, List.mem_cons, List.mem_map]
      right
      exact ⟨j, ih j, rfl⟩

theorem nodup_map_of_inj {α : Type v} {β : Type w} {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) {L : List α} (hL : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hL ⊢
    constructor
    · intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨y, hy, hxy⟩
      have heq := hf y x hxy
      subst heq
      exact hL.1 hy
    · exact ih hL.2

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    simp only [finList, List.nodup_cons]
    constructor
    · intro h
      rw [List.mem_map] at h
      rcases h with ⟨j, _, hj⟩
      exact Fin.succ_ne_zero j hj
    · exact nodup_map_of_inj (fun _ _ h => Fin.succ_inj.mp h) ih

def sumFin (n : Nat) (f : Fin n → K) : K := sumList (finList n) f

/-- All functions `Fin m → Fin n` enumerated as a list (no duplicates). -/
def allFuns : (m n : Nat) → List (Fin m → Fin n)
  | 0, _ => [fun i => i.elim0]
  | m + 1, n =>
    (finList n).flatMap (fun k =>
      (allFuns m n).map (fun g => Fin.cases k g))

theorem mem_allFuns {m n : Nat} (f : Fin m → Fin n) : f ∈ allFuns m n := by
  induction m with
  | zero =>
    simp only [allFuns, List.mem_singleton]
    funext i; exact i.elim0
  | succ m ih =>
    simp only [allFuns, List.mem_flatMap, List.mem_map]
    refine ⟨f ⟨0, Nat.zero_lt_succ m⟩, mem_finList _, fun i => f i.succ, ih _, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

theorem nodup_allFuns (m n : Nat) : (allFuns m n).Nodup := by
  induction m with
  | zero => simp [allFuns]
  | succ m ih =>
    have hdisj : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → ∀ g₁ g₂ : Fin m → Fin n,
        Fin.cases (motive := fun _ => Fin n) k₁ g₁ ≠ Fin.cases k₂ g₂ := by
      intro k₁ k₂ hne g₁ g₂ heq
      have h0 := congrFun heq ⟨0, Nat.zero_lt_succ m⟩
      exact hne h0
    have hmap : ∀ k : Fin n,
        ((allFuns m n).map (fun g => Fin.cases (motive := fun _ => Fin n) k g)).Nodup := by
      intro k
      refine nodup_map_of_inj (fun g₁ g₂ heq => ?_) ih
      funext i
      have hi := congrFun heq i.succ
      exact hi
    have hflat : ∀ L : List (Fin n), L.Nodup →
        (L.flatMap (fun k => (allFuns m n).map (fun g => Fin.cases (motive := fun _ => Fin n) k g))).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons k ks ihL =>
        rw [List.nodup_cons] at hL
        change (((allFuns m n).map (fun g => Fin.cases (motive := fun _ => Fin n) k g)) ++
          (ks.flatMap (fun k' => (allFuns m n).map (fun g => Fin.cases (motive := fun _ => Fin n) k' g)))).Nodup
        rw [List.nodup_append]
        refine ⟨hmap k, ihL hL.2, ?_⟩
        intro f₁ hf₁ f₂ hf₂ heq
        subst heq
        rw [List.mem_map] at hf₁
        rw [List.mem_flatMap] at hf₂
        rcases hf₁ with ⟨g₁, _, rfl⟩
        rcases hf₂ with ⟨k₂, hk₂, hmem⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨g₂, _, hfg⟩
        have hne : k ≠ k₂ := fun h => hL.1 (h ▸ hk₂)
        exact hdisj k k₂ hne g₁ g₂ hfg.symm
    exact hflat (finList n) (nodup_finList n)

/-- Expanding a product of finite sums as a sum over all functions `Fin m → Fin n`. -/
theorem prodFin_sumFin {m n : Nat} (f : Fin m → Fin n → K) :
    prodFin m (fun i => sumFin n (fun k => f i k)) =
    sumList (allFuns m n) (fun g => prodFin m (fun i => f i (g i))) := by
  induction m with
  | zero =>
    simp only [prodFin, allFuns, sumList]
    exact (cadd_0 c1).symm
  | succ m ih =>
    simp only [prodFin, allFuns]
    rw [ih (fun i k => f i.succ k)]
    rw [sumList_flatMap]
    unfold sumFin
    rw [sumList_mul_right]
    apply sumList_congr
    intro k _
    rw [sumList_map, sumList_mul_left]
    apply sumList_congr
    intro g _
    rfl

end CRingBasic

/-- Local commutative ring: nontrivial (`1 ≠ 0`) and whenever `a + b` is a unit,
    at least one of `a` or `b` is a unit. -/
class LocalCRing (K : Type u) extends CRing K where
  one_ne_zero : (c1 : K) ≠ c0
  unit_of_add : ∀ a b : K, IsUnit (a ⊞ b) → IsUnit a ∨ IsUnit b

section LocalBasic
variable {K : Type u} [LocalCRing K]

theorem not_isUnit_zero : ¬ IsUnit (c0 : K) := by
  rintro ⟨b, hb⟩
  rw [czero_mul] at hb
  exact LocalCRing.one_ne_zero hb.symm

/-- Key locality lemma: if a finite sum over a local ring is a unit,
    at least one summand is a unit! -/
theorem sumList_exists_unit {α : Type v} (L : List α) (f : α → K)
    (hu : IsUnit (sumList L f)) : ∃ x ∈ L, IsUnit (f x) := by
  induction L with
  | nil =>
    exact absurd hu not_isUnit_zero
  | cons x xs ih =>
    rw [sumList_cons] at hu
    rcases LocalCRing.unit_of_add (f x) (sumList xs f) hu with hx | hxs
    · exact ⟨x, by simp, hx⟩
    · rcases ih hxs with ⟨y, hy, huy⟩
      exact ⟨y, by simp [hy], huy⟩

end LocalBasic

/-- A field (with decidable equality): nontrivial commutative ring
    where every nonzero element is a unit. -/
class KField (K : Type u) extends CRing K where
  one_ne_zero : (c1 : K) ≠ c0
  inv_of_ne_zero : ∀ a : K, a ≠ c0 → { b : K // a ⊠ b = c1 }
  decEq : DecidableEq K

instance instLocalOfField {K : Type u} [KField K] : LocalCRing K where
  one_ne_zero := KField.one_ne_zero
  unit_of_add a b hab := by
    letI := KField.decEq (K := K)
    by_cases ha : a = c0
    · right
      rw [ha, c0_add] at hab
      exact hab
    · left
      exact ⟨(KField.inv_of_ne_zero a ha).1, (KField.inv_of_ne_zero a ha).2⟩

theorem isUnit_iff_ne_zero {K : Type u} [KField K] (a : K) : IsUnit a ↔ a ≠ c0 := by
  constructor
  · intro hu h0
    rw [h0] at hu
    exact not_isUnit_zero hu
  · intro hne
    exact ⟨(KField.inv_of_ne_zero a hne).1, (KField.inv_of_ne_zero a hne).2⟩

end MonomialRetracts
