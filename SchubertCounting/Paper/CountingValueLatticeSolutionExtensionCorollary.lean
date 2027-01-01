module

public import SchubertCounting.Paper.CountingValueLatticeSolutionExtensions
public import SchubertCounting.Paper.CountingValueLatticeSolutionExtensionInvariants

/-! # Label classification of extensions of the independent target valuation -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

variable {n : ℕ} {k K Γ : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

variable (u v w : Equiv.Perm (Fin n))
local notation "α" => (Fin.revPerm * u)
local notation "α'" => (Fin.revPerm * v)
local notation "ζ" => (Fin.revPerm * w)
local notation "Q" => Fin (numParams α α' ζ)

/-- The consistent labels biject with the normalized extensions of the target valuation
to the field of a fixed solution. Each label prescribes the parameter values, ramifies
by its weight, and has residue degree one. -/
theorem generic_label_valuation_extensions
    (ν : AddValuation K (WithTop Γ)) (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hm : IsStrictMongeValue (fun e : LowerPos n => val0 ν (T e.row e.col)))
    [Algebra.IsAlgebraic (chartTargetField (k := k) T) K]
    (q : Q → K) (hq : ChartSolution α α' ζ T q) :
    let F := solutionBaseField k T
    let E := solutionCoordinateField k T q
    let B := (IsScalarTower.toAlgHom k F E).fieldRange
    let labels := valuationConsistentLabels (a := α) (a' := α') (z := ζ) (k := k) ν T
    ∃ η : ↥labels ≃ SolutionFieldValuations (k := k) ν T q,
      Module.finrank F E = ∑ L ∈ labels, L.weight ∧
      ∀ L : ↥labels,
        LabelCarriesValues L.val (fun e : LowerPos n => val0 ν (T e.row e.col))
          (fun i => val0 (η L).val (solutionFieldParameter k T q i)) ∧
        (fieldValueLattice (η L).val (AddMonoidHom.id Γ) B).relIndex
          (fieldValueLattice (η L).val (AddMonoidHom.id Γ) (⊤ : IntermediateField k E)) =
            L.val.weight ∧
        intermediateResidueDegree (η L).val.toValuation
          (show B ≤ (⊤ : IntermediateField k E) from le_top) = 1 := by
  dsimp only
  obtain ⟨η, hc, -, -, hd⟩ := exists_solutionValuation_label_equiv u v w ν hConst hbal hu hv
    T hT hTn hω hm q hq
  refine ⟨η, hd, fun L => ⟨hc L, ?_⟩⟩
  have ha := bruhatLE_rev_mul_iff.mpr hu
  have ha' := bruhatLE_rev_mul_iff.mpr hv
  exact solutionValuation_ramification_residue ν hConst ha ha'
    (card_allowedPos_add_numParams u v w hbal ha ha') T hT hTn hω q hq L.val
    ((mem_valuationConsistentLabels ν T L.val).mp L.property).choose (η L) (hc L)

end Counting
