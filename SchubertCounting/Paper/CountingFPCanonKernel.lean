module

public import SchubertCounting.Paper.CountingFPCanonWord
public import SchubertCounting.FPLinearAlgebra.GaussJordanRank

/-!
# The suffix span by Gauss–Jordan elimination

The full canonical form compares derivatives `s ↦ α M_w M_s β` through the reached
rows `α M_w` restricted to the suffix span `span {M_s β}` (`SkewFields.suffixSpace`). Instead of a
basis of the suffix span we compute a square matrix `X` whose kernel is the annihilator of the
suffix span: starting from the row `βᵀ`, one step stacks `X` and the products `X M_ℓᵀ`, reduces
the stack to reduced echelon form (`FPLinearAlgebra.gjRun`) and keeps its first `R` rows
(`Counting.CanonFP.kStep`). After `j` steps the kernel of `X` is the annihilator of the `j`-th
closure step of `K β` (`Counting.CanonFP.rowsKill_kRun`), so after `R` steps rows are compared
by `a ↦ X a` exactly as derivatives (`Counting.CanonFP.ker_kMap`).
-/

@[expose] public section

namespace Counting

namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming SkewFP Matrix Submodule Finset

variable {K : Type*} [Field K] [DecidableEq K] {g R : ℕ} (P : LinRep K (Fin g × Bool) (Fin R))

/-- The transition entry `(b, k)` of the letter of index `l`, extended by zero. -/
def trN (l b k : ℕ) : K :=
  if h : l < 2 * g ∧ b < R ∧ k < R then P.trans (letOf l h.1) ⟨b, h.2.1⟩ ⟨k, h.2.2⟩ else 0

/-- The start of the suffix computation: the row `βᵀ`. -/
def kInit : ℕ → ℕ → K := fun a b => if a = 0 then padVec P.term b else 0

/-- The stack of `X` and of the products `X M_ℓᵀ`, `ℓ` by index. -/
def kStack (X : ℕ → ℕ → K) : ℕ → ℕ → K := fun a b =>
  if a / R = 0 then X (a % R) b else ∑ k ∈ range R, X (a % R) k * trN P (a / R - 1) b k

/-- One step of the suffix computation: the reduced echelon form of the stack. -/
def kStep (X : ℕ → ℕ → K) : ℕ → ℕ → K := gjRun ((1 + 2 * g) * R) R (kStack P X)

/-- `j` steps of the suffix computation. -/
def kRun (j : ℕ) : ℕ → ℕ → K := loopN (fun _ X => kStep P X) j (kInit P)

/-- The `j`-th closure step of `K β`. -/
def kSpace (j : ℕ) : Submodule K (Fin R → K) := (closeStep P.trans)^[j] (K ∙ P.term)

/-- The rows annihilating a subspace. -/
def Ann (V : Submodule K (Fin R → K)) (x : Fin R → K) : Prop := ∀ v ∈ V, x ⬝ᵥ v = 0

omit [Field K] [DecidableEq K] in
/-- A sum against a padded vector. -/
theorem sum_range_padVec {K : Type*} [CommRing K] (h : ℕ → K) (x : Fin R → K) :
    ∑ b ∈ range R, h b * padVec x b = ∑ b : Fin R, h b * x b := by
  rw [← Fin.sum_univ_eq_sum_range (fun b => h b * padVec x b) R]
  simp [padVec]

omit [DecidableEq K] in
/-- The annihilator of a closure step. -/
theorem ann_closeStep (V : Submodule K (Fin R → K)) (x : Fin R → K) :
    Ann (closeStep P.trans V) x ↔ Ann V x ∧ ∀ ℓ, Ann V (x ᵥ* P.trans ℓ) := by
  have hk : ∀ (W : Submodule K (Fin R → K)) y, Ann W y ↔ W ≤ LinearMap.ker (dotLeft y) :=
    fun W y => ⟨fun h v hv => h v hv, fun h v hv => h hv⟩
  rw [hk, closeStep, sup_le_iff, iSup_le_iff, hk]
  refine and_congr Iff.rfl (forall_congr' fun ℓ => ?_)
  rw [hk, map_le_iff_le_comap]
  refine ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · have := h hv
    simp only [mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    change x ⬝ᵥ (P.trans ℓ *ᵥ v) = 0 at this
    rwa [dotProduct_mulVec] at this
  · simp only [mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    change x ⬝ᵥ (P.trans ℓ *ᵥ v) = 0
    rw [dotProduct_mulVec]
    exact h hv

/-- Rows past the rank of a reduced echelon form vanish. -/
theorem rowsKill_gjRun_trunc {m : ℕ} (hRm : R ≤ m) (M : ℕ → ℕ → K) (y : ℕ → K) :
    RowsKill (gjRun m R M) R R y ↔ RowsKill M m R y := by
  rw [← rowsKill_gjRun M m R R y, ← gjRun]
  obtain ⟨r, pc, h⟩ := echInv_gjRun M m R
  have hr := r_le_n h
  refine ⟨fun H a ha => ?_, fun H a ha => H a (by omega)⟩
  by_cases haR : a < R
  · exact H a haR
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [h.low a (by omega) ha b (Finset.mem_range.1 hb), zero_mul]

omit [DecidableEq K] in
/-- The transformed row of the letter of index `l`. -/
theorem trN_sum_padVec {l : ℕ} (hl : l < 2 * g) (x : Fin R → K) :
    (fun k => ∑ b ∈ range R, trN P l b k * padVec x b) = padVec (x ᵥ* P.trans (letOf l hl)) := by
  funext k
  by_cases hk : k < R
  · rw [sum_range_padVec]
    simp only [padVec, hk, ↓reduceDIte, vecMul, dotProduct]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [trN, hl, b.2, hk, and_self, ↓reduceDIte, Fin.eta]
    ring
  · simp [trN, hk, padVec]

omit [DecidableEq K] in
/-- A row sum of the stack. -/
theorem rowSum_kStack (X : ℕ → ℕ → K) {c a : ℕ} (ha : a < R) (y : ℕ → K) :
    ∑ b ∈ range R, kStack P X (c * R + a) b * y b = if c = 0 then ∑ b ∈ range R, X a b * y b
      else ∑ k ∈ range R, X a k * ∑ b ∈ range R, trN P (c - 1) b k * y b := by
  obtain ⟨h1, h2⟩ := FieldCode.div_mod_pos (a := c) ha
  unfold kStack
  rw [h1, h2]
  split_ifs with hc
  · rfl
  · simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq K] in
/-- **The kernel of the stack**: the kernel of `X` and of all `X M_ℓᵀ`. -/
theorem rowsKill_kStack (X : ℕ → ℕ → K) (x : Fin R → K) :
    RowsKill (kStack P X) ((1 + 2 * g) * R) R (padVec x) ↔
      RowsKill X R R (padVec x) ∧ ∀ l (hl : l < 2 * g),
        RowsKill X R R (padVec (x ᵥ* P.trans (letOf l hl))) := by
  have hiff : RowsKill (kStack P X) ((1 + 2 * g) * R) R (padVec x) ↔ ∀ c < 1 + 2 * g, ∀ a < R,
      ∑ b ∈ range R, kStack P X (c * R + a) b * padVec x b = 0 := by
    constructor
    · intro H c hc a ha
      exact H _ (by nlinarith)
    · intro H a ha
      have hR : 0 < R := by
        rcases Nat.eq_zero_or_pos R with h | h
        · subst h; simp at ha
        · exact h
      have := H (a / R) ((Nat.div_lt_iff_lt_mul hR).2 ha) (a % R) (Nat.mod_lt _ hR)
      rwa [Nat.div_add_mod'] at this
  rw [hiff]
  constructor
  · intro H
    refine ⟨fun a ha => ?_, fun l hl => ?_⟩
    · have := H 0 (by omega) a ha
      rw [rowSum_kStack P X ha] at this
      simpa using this
    · rw [← trN_sum_padVec P hl x]
      intro a ha
      have := H (l + 1) (by omega) a ha
      rw [rowSum_kStack P X ha] at this
      simpa using this
  · rintro ⟨H0, H⟩ c hc a ha
    rw [rowSum_kStack P X ha]
    split_ifs with h0
    · exact H0 a ha
    · have := H (c - 1) (by omega) a ha
      rw [← trN_sum_padVec P (by omega : c - 1 < 2 * g) x] at this
      simpa using this

/-- The letters by index. -/
theorem forall_letter_iff (p : Fin g × Bool → Prop) :
    (∀ ℓ, p ℓ) ↔ ∀ l (hl : l < 2 * g), p (letOf l hl) := by
  refine ⟨fun h l hl => h _, fun h ℓ => ?_⟩
  have := h (letIdx ℓ) (letIdx_lt ℓ)
  rwa [letOf_letIdx] at this

/-- **The kernel after `j` steps** is the annihilator of the `j`-th closure step. -/
theorem rowsKill_kRun (j : ℕ) : ∀ x : Fin R → K,
    RowsKill (kRun P j) R R (padVec x) ↔ Ann (kSpace P j) x := by
  induction j with
  | zero =>
    intro x
    show RowsKill (kInit P) R R (padVec x) ↔ Ann (K ∙ P.term) x
    constructor
    · intro H v hv
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hv
      rcases Nat.eq_zero_or_pos R with h0 | h0
      · subst h0; simp [dotProduct]
      have := H 0 h0
      simp only [kInit, ↓reduceIte, sum_range_padVec] at this
      rw [dotProduct_smul, smul_eq_zero]
      right
      rw [dotProduct, ← this]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm]
      simp [padVec]
    · intro H a ha
      unfold kInit
      split_ifs with h0
      · rw [sum_range_padVec]
        have := H _ (mem_span_singleton_self P.term)
        rw [dotProduct] at this
        rw [← this]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_comm]
        simp [padVec]
      · simp
  | succ j ih =>
    intro x
    rw [show kSpace P (j + 1) = closeStep P.trans (kSpace P j) from
        Function.iterate_succ_apply' _ _ _, ann_closeStep,
      show kRun P (j + 1) = kStep P (kRun P j) from rfl,
      kStep, rowsKill_gjRun_trunc (by nlinarith), rowsKill_kStack, ih,
      forall_letter_iff (fun ℓ => Ann (kSpace P j) (x ᵥ* P.trans ℓ))]
    exact and_congr Iff.rfl (forall_congr' fun l => forall_congr' fun hl => ih _)

/-- **The comparison map of rows**: `a ↦ X a`. -/
def kMap (X : ℕ → ℕ → K) : (Fin R → K) →ₗ[K] (Fin R → K) where
  toFun a t := ∑ k : Fin R, X t k * a k
  map_add' a b := by funext t; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by funext t; simp [Finset.mul_sum, mul_left_comm]

/-- **Rows are compared as derivatives**: after `R` steps the kernel of `a ↦ X a` is the kernel
of `a ↦ (s ↦ a M_s β)`. -/
theorem ker_kMap : LinearMap.ker (kMap (kRun P R)) = LinearMap.ker (derivMap P.trans P.term) := by
  ext a
  simp only [LinearMap.mem_ker]
  have h1 : kMap (kRun P R) a = 0 ↔ RowsKill (kRun P R) R R (padVec a) := by
    constructor
    · intro H t ht
      have := congrFun H ⟨t, ht⟩
      rw [sum_range_padVec]
      exact this
    · intro H
      funext t
      have := H t t.2
      rw [sum_range_padVec] at this
      exact this
  rw [h1, rowsKill_kRun, kSpace, suffixSpace_eq_iterate]
  constructor
  · intro H
    funext s
    exact H _ (subset_span ⟨s, rfl⟩)
  · intro H
    refine dotProduct_eq_zero_span ?_
    rintro _ ⟨s, rfl⟩
    exact congrFun H s

end CanonFP

end Counting
