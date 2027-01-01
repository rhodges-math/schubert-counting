module

public import SchubertCounting.Paper.CountingSchubertTransversePartialOrder
public import SchubertCounting.Paper.CountingShears
public import SchubertCounting.SchubertIntersections.CellCoordinates

/-! # Recovering affine partial Schubert coordinates from retained quotients -/

@[expose] public section

namespace Counting

open FlagVarieties FlagVarieties.Foundations FlagVarieties.Foundations.QuotientCharts
open Schubert SchubertIntersections
open scoped Matrix
universe u
variable {n s : ℕ}

/-- The first retained rank above the column of a minimal cell coordinate
already separates that column from its row. -/
theorem exists_partial_cell_pivot_step (d : Fin s → Fin (n + 1))
    {w : FinPermutation n} (hw : PartialSchubertMinimal d w) (p : CellIndex w) :
    ∃ k : Fin s, p.val.1.val < (d k).val ∧ (d k).val ≤ p.val.2.val ∧
      ∀ i, p.val.1.val < (d i).val → (d k).val ≤ (d i).val := by
  classical
  have hp := (FinPermutation.mem_inversionSet_iff w _ _).mp p.prop
  obtain ⟨i, hi, hi'⟩ := partial_inversion_crosses hw hp.1 hp.2
  have hex : ∃ m : ℕ, ∃ k, (d k).val = m ∧ p.val.1.val < m := ⟨(d i).val, i, rfl, hi⟩
  obtain ⟨k, hk, hk'⟩ := Nat.find_spec hex
  have hmin (i : Fin s) (hi : p.val.1.val < (d i).val) : Nat.find hex ≤ (d i).val :=
    Nat.find_min' hex ⟨i, rfl, hi⟩
  exact ⟨k, hk ▸ hk', hk.symm ▸ (hmin i hi).trans hi', fun i hi => hk.symm ▸ hmin i hi⟩

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- Each inversion entry of a minimal partial Schubert representative is a
negative normalized quotient coordinate at one retained rank. The formula
works over arbitrary coefficient rings, including rings with nilpotents. -/
theorem partial_cell_coordinate_from_quotient (d : Fin s → Fin (n + 1))
    {w : FinPermutation n} (hw : PartialSchubertMinimal d w) (p : CellIndex w) :
    ∃ (k : Fin s) (t : Fin (n - (d k).val)),
      ∀ (x : CellIndex w → A)
        (f : MvPolynomial (Fin (n - (d k).val) × Fin (n - (n - (d k).val))) R →ₐ[R] A),
        selectedChartPoint R (bigCellSelection w (d k)) f = (cellFlag w x).step (d k) →
          -selectedPresentationMap R (bigCellSelection w (d k)) f (Pi.single (w p.val.1) 1) t
            = x p := by
  obtain ⟨k, hk, hk', hmin⟩ := exists_partial_cell_pivot_step d hw p
  let j : Fin n := p.val.1
  let r : Fin n := p.val.2
  let t : Fin (n - (d k).val) := ⟨r.val - (d k).val, by have hr := r.isLt; omega⟩
  let a := bigCellSelection w (d k)
  have ht : a t = w r := by
    apply congrArg w
    apply Fin.ext
    change (d k).val + (r.val - (d k).val) = r.val
    exact Nat.add_sub_of_le hk'
  refine ⟨k, t, fun x f hf => ?_⟩
  let z : Fin n → A := fun i => cellMatrix w x i j
  let δ : Fin n → A := Pi.single (w j) 1
  have hz : z ∈ ((cellFlag w x).step (d k)).toSubmodule := by
    change z ∈ ((matrixFlag (cellMatrix w x) (cellMatrix_isUnit_det w x)).step (d k)).toSubmodule
    rw [matrixFlag_step]
    refine ⟨(Pi.basisFun A (Fin n)) j, Submodule.subset_span ⟨j, hk, rfl⟩, ?_⟩
    rw [Pi.basisFun_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  have hs : z - δ ∈ tailSpan w (d k).val := by
    rw [mem_tailSpan_iff]
    intro i hi
    change cellMatrix w x (w i) j - (Pi.single (w j) (1 : A) : Fin n → A) (w i) = 0
    by_cases hij : i = j
    · subst i
      rw [cellMatrix_pivot, Pi.single_eq_same, sub_self]
    · rw [Pi.single_eq_of_ne (w.injective.ne hij), sub_zero]
      rcases lt_or_gt_of_ne hij with hil | hgi
      · exact cellMatrix_before w x hil
      · have hnin : (j, i) ∉ w.inversionSet := by
          intro hh
          have hlt := ((FinPermutation.mem_inversionSet_iff w j i).mp hh).2
          obtain ⟨b, hb, hb'⟩ := partial_inversion_crosses hw hgi hlt
          exact (not_lt_of_ge ((hmin b hb).trans hb')) hi
        rw [cellMatrix]
        change ((permBlock w : Matrix (Fin n) (Fin n) A) * cellLower w x) (w i) j = 0
        rw [permBlock_mul_apply, Equiv.symm_apply_apply, cellLower,
          ite_eq_right hij, dite_eq_right hnin]
  rw [← bigCellSelection.range_inclusion w (d k)] at hs
  obtain ⟨y, hy⟩ := hs
  let q := selectedPresentationMap R a f
  have hqz : q z = 0 := by
    change z ∈ LinearMap.ker q
    rw [show q = selectedPresentationMap R a f from rfl, selectedPresentationMap_ker, hf]
    exact hz
  have hqy : q z - q δ = y := by
    rw [← map_sub, ← hy]
    exact LinearMap.congr_fun (selectedPresentationMap_section R a f) y
  have hycoord : y t = (z - δ) (a t) := by
    have h := congrArg (fun v => (selectedCoordinateEquiv a v).1 t) hy
    rw [show (selectedCoordinateEquiv a (coordinateInclusion a y)).1 t = y t by
      exact congrArg (fun v : (Fin (n - (d k).val) → A) × (Fin (n - (n - (d k).val)) → A) => v.1 t)
        (LinearMap.congr_fun (selectedCoordinateEquiv_inclusion a) y),
      selectedCoordinateEquiv_fst] at h
    exact h
  have hne : w r ≠ w j :=
    w.injective.ne ((FinPermutation.mem_inversionSet_iff w _ _).mp p.prop).1.ne'
  have hx : (z - δ) (a t) = x p := by
    rw [ht]
    change cellMatrix w x (w p.val.2) p.val.1 - (Pi.single (w j) (1 : A) : Fin n → A) (w r) = x p
    rw [cellMatrix_coordinate, Pi.single_eq_of_ne hne, sub_zero]
  rw [hqz, zero_sub] at hqy
  exact (congrFun hqy t).trans (hycoord.trans hx)

end Counting
