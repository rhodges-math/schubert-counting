module

public import SchubertCounting.Paper.CountingFullDifferentialCoefficientChange
public import SchubertCounting.Paper.CountingFullDifferentialPivotCost
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! # The determinant-one tensor along the advancing target rows -/

@[expose] public section

namespace Counting.FullDifferential

open Matrix
open scoped TensorProduct

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem exists_unitriangular_of_earlier_span {n : ℕ} (p q : Fin n → V)
    (h : ∀ i, q i - p i ∈ AddSubgroup.closure (Set.range fun j : {j : Fin n // j < i} => p j.val)) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.det = 1 ∧ ∀ i, q i = ∑ j, M i j • p j := by
  have hSpan (i : Fin n) : q i - p i ∈ Submodule.span ℤ
      (Set.range fun j : {j : Fin n // j < i} => p j.val) := by
    change _ ∈ (Submodule.span ℤ _).toAddSubgroup
    rw [Submodule.span_int_eq_addSubgroupClosure]
    exact h i
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hSpan i)
  let S (i j : Fin n) := ∑ l : {l : Fin n // l < i}, if j = l.val then c i l else 0
  let M : Matrix (Fin n) (Fin n) ℤ := 1 + Matrix.of S
  have hS0 (i j : Fin n) (hij : i ≤ j) : S i j = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    have hn : j ≠ l.val := fun he => l.property.not_ge (he ▸ hij)
    exact ite_eq_right hn
  have hTri : M.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    change (1 : Matrix (Fin n) (Fin n) ℤ) i j + S i j = 0
    rw [Matrix.one_apply_ne hij'.ne, hS0 i j hij'.le, zero_add]
  have hDiag (i) : M i i = 1 := by
    change (1 : Matrix (Fin n) (Fin n) ℤ) i i + S i i = 1
    rw [Matrix.one_apply_eq, hS0 i i le_rfl, add_zero]
  have hSum (i) : (∑ j, S i j • p j) = q i - p i := by
    rw [← hc i]
    simp only [S, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [ite_smul]
  refine ⟨M, ?_, fun i => ?_⟩
  · rw [Matrix.det_of_isLowerTriangular M hTri]
    simp only [hDiag, Finset.prod_const_one]
  · change q i = ∑ j, ((1 : Matrix (Fin n) (Fin n) ℤ) i j + S i j) • p j
    simp only [add_zsmul, Finset.sum_add_distrib, hSum]
    have hOne : ∑ j, (1 : Matrix (Fin n) (Fin n) ℤ) i j • p j = p i := by
      simp [Matrix.one_apply, ite_smul]
    rw [hOne]
    abel

/-- The advancing pivot contributes its two differences from the preceding
pivots on the exchanged rows. -/
theorem logStepCost_eq_advancing {ι : Type*} [Fintype ι] {a b : ι → V} {l r : ι}
    (hne : l ≠ r) (hfix : ∀ j, j ≠ l → j ≠ r → b j = a j)
    (hSum : b l + b r = a l + a r) :
    logStepCost (R := R) a b = (b r - a l) ⊗ₜ[R] (b r - a r) := by
  rw [logStepCost_eq_pair hne hfix hSum]
  have hPair : (b l, b r) = (a l - (b r - a r), a r + (b r - a r)) := by
    apply Prod.ext
    · change b l = _
      rw [eq_sub_of_add_eq hSum]
      abel
    · change b r = _
      abel
  rw [hPair, logEdgeCost_shift]
  congr 1
  abel

private def earlierLogPivotSpan {n r : ℕ} (p : Fin (n + r) → V) (j : ℕ) : AddSubgroup V :=
  AddSubgroup.closure (Set.range fun i : {i : Fin (n + r) // i.val < n + j} => p i.val)

private theorem earlierLogPivotSpan_le {n r : ℕ} (p : Fin (n + r) → V)
    {i j : ℕ} (h : i ≤ j) : earlierLogPivotSpan p i ≤ earlierLogPivotSpan p j :=
  AddSubgroup.closure_mono (by
    rintro _ ⟨l, rfl⟩
    exact ⟨⟨l.val, l.property.trans_le (Nat.add_le_add_left h _)⟩, rfl⟩)

/-- Starting with the diagonal and advancing one row at a time produces two
unitriangular changes from the diagonal and new pivots. Their pairing gives a
determinant-one coefficient matrix for the entire exchange tensor. -/
theorem exists_logTensorMatrix_advancing {n r : ℕ} (δ : Fin n → V)
    (state : ℕ → Fin n → V) (left right : Fin r → Fin n) (z : Fin r → V)
    (h0 : state 0 = δ)
    (hne : ∀ i, left i ≠ right i)
    (hfix : ∀ (i : Fin r) j, j ≠ left i → j ≠ right i → state (i.val + 1) j = state i.val j)
    (hsum : ∀ i : Fin r, state (i.val + 1) (left i) + state (i.val + 1) (right i) =
      state i.val (left i) + state i.val (right i))
    (hz : ∀ i : Fin r, state (i.val + 1) (right i) = z i) :
    ∃ C : Matrix (Fin (n + r)) (Fin (n + r)) ℤ, C.det = 1 ∧
      logPivotPairing (R := R) δ δ +
        (∑ i : Fin r, logStepCost (state i.val) (state (i.val + 1))) =
      logTensorMatrix (Fin.append δ z) C := by
  let p := Fin.append δ z
  let q := Fin.append δ fun i => z i - state i.val (left i)
  let s := Fin.append δ fun i => z i - state i.val (right i)
  have hzMem (i : Fin r) : z i ∈ earlierLogPivotSpan p (i.val + 1) := by
    apply AddSubgroup.subset_closure
    refine ⟨⟨Fin.natAdd n i, by change n + i.val < n + (i.val + 1); omega⟩, ?_⟩
    exact Fin.append_right _ _ _
  have hState (j : ℕ) (hj : j ≤ r) (i : Fin n) : state j i ∈ earlierLogPivotSpan p j := by
    induction j generalizing i with
    | zero =>
        rw [h0]
        apply AddSubgroup.subset_closure
        exact ⟨⟨Fin.castAdd r i, by simp⟩, Fin.append_left _ _ _⟩
    | succ j ih =>
        let l : Fin r := ⟨j, hj⟩
        have hOld (i) : state j i ∈ earlierLogPivotSpan p (j + 1) :=
          earlierLogPivotSpan_le p (Nat.le_succ j) (ih (Nat.le_of_succ_le hj) i)
        by_cases hr : i = right l
        · rw [hr, hz l]
          exact hzMem l
        by_cases hl : i = left l
        · rw [hl]
          have hh := hsum l
          rw [hz l] at hh
          rw [eq_sub_of_add_eq hh]
          exact (earlierLogPivotSpan p (j + 1)).sub_mem
            ((earlierLogPivotSpan p (j + 1)).add_mem (hOld _) (hOld _)) (hzMem l)
        rw [hfix l i hl hr]
        exact hOld i
  have hPart (u : Fin r → Fin n) :
      ∀ i, Fin.append δ (fun j => z j - state j.val (u j)) i - p i ∈
        AddSubgroup.closure (Set.range fun j : {j : Fin (n + r) // j < i} => p j.val) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [p, Fin.append_left, sub_self]
      exact AddSubgroup.zero_mem _
    · simp only [p, Fin.append_right, sub_sub_cancel_left, neg_mem_iff]
      exact hState j.val j.isLt.le (u j)
  obtain ⟨M, hM, hq⟩ := exists_unitriangular_of_earlier_span p q (hPart left)
  obtain ⟨N, hN, hs⟩ := exists_unitriangular_of_earlier_span p s (hPart right)
  refine ⟨Nᵀ * M, by rw [det_mul, det_transpose, hN, hM, mul_one], ?_⟩
  rw [← sum_tmul_of_coordinate_changes p q s M N hq hs, Fin.sum_univ_add]
  simp only [q, s, Fin.append_left, Fin.append_right, logPivotPairing]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logStepCost_eq_advancing (hne i) (hfix i) (hsum i), hz i]

end Counting.FullDifferential
