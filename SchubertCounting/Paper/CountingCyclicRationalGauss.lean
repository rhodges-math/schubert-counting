module

public import SchubertCounting.Paper.CountingCyclicSplitFraction
public import SchubertCounting.Paper.CountingCyclicRationalCenter

/-! # The Gauss entry minimum and determinant order after cyclic splitting -/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix Multiplicative CentralMultivar

noncomputable section

variable {D F c ι : Type*} [DivisionRing D] [Field F] [Fintype c] [DecidableEq c] [Nonempty c]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

local notation "RF" => FractionRing (MvPolynomial ι F)
local notation "S" => MNSeries (Multiplicative (GaussRefinedGroup ℝ ι)) F
local notation "Cost" => ((ι →₀ ℕ) →+ ℝ)

/-- For an element of the central fraction division ring, its Gauss value is the
least ordinary split entry value, and the determinant has that value times the matrix size. -/
theorem splitCentralFraction_gauss (φ : D →+* Matrix c c F) (hφ : Function.Injective φ)
    (w : Cost) (x : Frac D ι) :
    let ν := weightedGaussFrac zeroConstantValuation w
    let M := splitCentralFraction φ x
    (Finset.univ.inf fun ij : c × c => ν (M ij.1 ij.2)) = fractionGaussValue w x ∧
      ν M.det = Fintype.card c • fractionGaussValue w x := by
  let ν : AddValuation RF (WithTop ℝ) := weightedGaussFrac zeroConstantValuation w
  let M := splitCentralFraction φ x
  let y := fractionSeries w x
  let e := commFractionSeries (K := F) w
  have hM := splitCentralFraction_series φ w x
  have hv (i j : c) :
      ν (M i j) = projectGauss (leadingVal (splitSeriesHom φ y i j)) := by
    rw [← commFractionSeries_gauss]
    exact congrArg (fun C : Matrix c c S => projectGauss (leadingVal (C i j))) hM
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := MNSeries.mul_comm_of_comm }
  have hdet : e M.det = centralSeriesDet (splitSeriesHom φ y) := by
    rw [RingHom.map_det]
    change centralSeriesDet (M.map e) = _
    rw [hM]
  by_cases hx : x = 0
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Fintype.card_pos (α := c)))
    simp [hx, Matrix.det_zero, hm, succ_nsmul]
  · have hy : y ≠ 0 := map_ne_zero _ |>.mpr hx
    obtain ⟨i, j, hij⟩ := exists_splitSeriesHom_leadingVal_eq φ hφ hy
    refine ⟨le_antisymm ?_ ?_, ?_⟩
    · exact (Finset.inf_le (Finset.mem_univ (i, j))).trans_eq
        ((hv i j).trans (congrArg projectGauss hij))
    · exact Finset.le_inf fun ij _ =>
        (projectGauss.monotone' (leadingVal_le_splitSeriesHom φ y ij.1 ij.2)).trans_eq
          (hv ij.1 ij.2).symm
    · change ν M.det = Fintype.card c • projectGauss (leadingVal y)
      rw [← commFractionSeries_gauss]
      change projectGauss (leadingVal (e M.det)) = _
      rw [hdet, leadingVal_splitSeries_det φ hy, map_nsmul]

/-- The rational cyclic model realizes the minimum-entry and determinant-order formulas
at every positive degree over the original field. -/
theorem rationalCyclic_gauss (k : Type*) [Field k] (m : ℕ)
    (w : Cost) (x : Frac (RationalCyclicDivision k m) ι) :
    let ν := weightedGaussFrac zeroConstantValuation w
    let M := splitCentralFraction (rationalCyclicSplit k m) x
    (Finset.univ.inf fun ij : Fin (m + 1) × Fin (m + 1) => ν (M ij.1 ij.2)) =
        fractionGaussValue w x ∧
      ν M.det = (m + 1) • fractionGaussValue w x := by
  simpa only [Fintype.card_fin] using
    splitCentralFraction_gauss (rationalCyclicSplit k m) (rationalCyclicSplit_injective k m) w x

end

end Counting.GaussSeries
