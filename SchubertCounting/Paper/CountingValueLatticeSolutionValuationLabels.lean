module

public import SchubertCounting.Paper.CountingValueLatticeSolutionValuations
public import SchubertCounting.Paper.CountingResidueIndependentCount

/-! # Recovering a consistent label from an arbitrary normalized extension -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix MvPolynomial

variable {n : ℕ} {k K Γ : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

variable (u v w : Equiv.Perm (Fin n))
local notation "α" => (Fin.revPerm * u)
local notation "α'" => (Fin.revPerm * v)
local notation "ζ" => (Fin.revPerm * w)
local notation "Q" => Fin (numParams α α' ζ)
local notation "Lab" => Label n (numParams α α' ζ)

/-- Every normalized extension to the solution field yields a consistent label for the
original valued target. -/
theorem solutionValuation_consistent_label
    (ν : AddValuation K (WithTop Γ)) (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hm : IsStrictMongeValue (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (q : Q → K) (hq : ChartSolution α α' ζ T q)
    (lam : SolutionFieldValuations (k := k) ν T q) :
    ∃! L : Lab, L ∈ valuationConsistentLabels (a := α) (a' := α') (z := ζ) (k := k) ν T ∧
      LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
        (fun i => val0 lam.val (solutionFieldParameter k T q i)) := by
  let F := solutionBaseField k T
  let E := solutionCoordinateField k T q
  let G := solutionCoordinateTarget k T q
  let p := solutionFieldParameter k T q
  let ω (e : LowerPos n) := val0 ν (T e.row e.col)
  let W (i : Q) := val0 lam.val (p i)
  have ha := bruhatLE_rev_mul_iff.mpr hu
  have ha' := bruhatLE_rev_mul_iff.mpr hv
  have hd := card_allowedPos_add_numParams u v w hbal ha ha'
  have hGL := solutionCoordinateTarget_isLowerTri (k := k) T q
  have hGN := solutionCoordinateTarget_ne_zero (k := k) T q hTn
  have hp := solutionCoordinateField_chartSolution (k := k) ha ha' T hT
    (fun i => hTn (LowerPos.mk i i le_rfl)) q hq
  have hC (c : k) (hc : c ≠ 0) : lam.val (algebraMap k E c) = 0 := by
    exact (solutionFieldValuation_constant_value ν T q lam c).trans (hConst c hc)
  have hRaw (e : LowerPos n) : lam.val (G e.row e.col) = ν (T e.row e.col) :=
    solutionFieldValuation_target_value ν T q lam e
  have hV (e : LowerPos n) : val0 lam.val (G e.row e.col) = ω e :=
    congrArg (fun t : WithTop Γ => t.untopD 0) (hRaw e)
  have hTarg : LinearIndependent ℚ (fun e : LowerPos n => val0 lam.val (G e.row e.col)) :=
    (funext hV).symm ▸ hω
  have hMonge : IsStrictMongeValue (fun e : LowerPos n => val0 lam.val (G e.row e.col)) :=
    (funext hV).symm ▸ hm
  have hW : LinearIndependent ℚ W :=
    (chartSolution_valueSpan lam.val (AddMonoidHom.id Γ) hbal ha ha' hGL
      (fun i j hij => hGN (LowerPos.mk i j hij)) hMonge hTarg hp).1
  obtain ⟨L, ⟨hL, hCar, hCons⟩, -⟩ :=
    (chartSolution_recovers_iff_independent lam.val ha ha' hd G hGL hGN hTarg p hp hC).mpr hW
  have hCarry : LabelCarriesValues L ω W := by simpa only [hV] using hCar
  obtain ⟨r, hr, hCarr⟩ := exists_label_scaling_tuple ν L hL (fun e => T e.row e.col) hTn
  have hEqual := label_values_eq_of_carries hL ω W (fun i => val0 ν (r i)) hCarry hCarr
  have hPoly := aeval_eq_of_equal_independent_values lam.val ν p r hp.1 hr hC hConst hW
    (fun i => (congrFun hEqual i).symm)
  have hRatio (e : LowerPos n) (j : AllowedPos ζ) :
      lam.val (labelCramerRatio k L G p e j) = ν (labelCramerRatio k L T r e j) := by
    simp only [labelCramerRatio, lam.val.map_mul, lam.val.map_div, ν.map_mul, ν.map_div,
      hRaw, hPoly]
  have hTest : LabelConsistentAt (k := k) ν L hL T r :=
    ⟨hCons.anchorDet_ne, fun i => (hRatio _ _).symm.trans (hCons.ratio_anchor i),
      fun i j hij => (hRatio _ _) ▸ hCons.ratio_other i j hij⟩
  refine ⟨L, ⟨(mem_valuationConsistentLabels ν T L).mpr ⟨hL, r, hr, hCarr, hTest⟩, hCarry⟩, ?_⟩
  intro M hM
  have hML := ((mem_valuationConsistentLabels ν T M).mp hM.1).choose
  exact label_eq_of_carries_same_values hML hL ω W hω hM.2 hCarry

end Counting
