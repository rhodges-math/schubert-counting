module

public import SchubertCounting.Paper.CountingValueLatticeBackstepAnchors
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Scalar chart solutions in the original and inverse frames -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "N" => (m + 1)

private theorem numberedPath_ne_zero {a z : Equiv.Perm (Fin N)}
    (p : DeodharPath K a z) (hd : p.steps.count .down = 0) (i : Fin (paramCount a z)) :
    p.coeff i.val ≠ 0 :=
  omissionCoeffs_ne_zero p.staysNe (mem_omissionCoeffs_of_no_down hd i.val
    ((p.count_eq_paramCount (bruhatLE_of_inRichardson p.inRichardson) hd).symm ▸ i.isLt))

/-- The numbered parameters of a descent-free path pair form a scalar chart solution. -/
theorem ThreeFlagSpanData.numbered_chartSolution
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin N)}
    {g F G b : Matrix (Fin N) (Fin N) K}
    (data : ThreeFlagSpanData ν ψ u v w g F G)
    (hb : InUpperBorel b) (he : g * G = F * b) :
    let J := (Fin.revPerm : Equiv.Perm (Fin N))
    let q : Fin (numParams (J * u) (J * v) (J * w)) → K :=
      Fin.append (fun i => data.firstPath.coeff i.val) (fun i => data.secondPath.coeff i.val)
    ChartSolution (J * u) (J * v) (J * w) g q := by
  intro J q
  let P := data.firstPath
  let R := data.secondPath
  let d₀ := paramCount (J * u) (J * w)
  let d₁ := paramCount (J * v) (J * w)
  let x (i : Fin d₀) := P.coeff i.val
  let y (i : Fin d₁) := R.coeff i.val
  have hq (i : Fin (d₀ + d₁)) : q i ≠ 0 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change Fin.append x y (Fin.castAdd d₁ j) ≠ 0
      exact (Fin.append_left x y j).symm ▸ numberedPath_ne_zero P data.first_stays j
    · change Fin.append x y (Fin.natAdd d₀ j) ≠ 0
      exact (Fin.append_right x y j).symm ▸ numberedPath_ne_zero R data.second_stays j
  have hx : chartMatrix (J * u) (J * w) (xPart d₀ q) = P.repr := by
    rw [P.repr_eq_chart data.first_stays]
    apply chartMatrix_congr' (bruhatLE_of_inRichardson P.inRichardson)
    intro j hj
    rw [xPart, dite_eq_left ⟨hj.trans_le (Nat.le_add_right d₀ d₁), hj⟩]
    exact Fin.append_left x y ⟨j, hj⟩
  have hy : chartMatrix (J * v) (J * w) (yPart d₀ q) = R.repr := by
    rw [R.repr_eq_chart data.second_stays]
    apply chartMatrix_congr' (bruhatLE_of_inRichardson R.inRichardson)
    intro j hj
    have hJ : d₀ + j < numParams (J * u) (J * v) (J * w) := Nat.add_lt_add_left hj d₀
    rw [yPart, dite_eq_left hJ]
    exact Fin.append_right x y ⟨j, hj⟩
  obtain ⟨c, hc, -, hcr⟩ := data.secondRightBorel.exists_inv
  refine ⟨hq, data.firstRight * b * c, (data.firstRightBorel.mul hb).mul hc, ?_⟩
  rw [hx, hy]
  calc
    g * R.repr = g * (R.repr * data.secondRight) * c := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hcr, Matrix.mul_one]
    _ = (F * b) * c := by rw [← data.second_eq, he]
    _ = (P.repr * data.firstRight * b) * c := congrArg (fun X => X * b * c) data.first_eq
    _ = P.repr * (data.firstRight * b * c) := by simp only [Matrix.mul_assoc]

/-- The inverse target maps the inverse-frame flag pair with an upper Borel transition. -/
theorem ThreeFlagSpanData.backstep_pair_relation
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin N)}
    {g F G b : Matrix (Fin N) (Fin N) K}
    (data : ThreeFlagSpanData ν ψ u v w g F G)
    (hb : InUpperBorel b) (he : g * G = F * b) :
    ∃ c : Matrix (Fin N) (Fin N) K, InUpperBorel c ∧
      backwardRotationTarget g data.target.left.val * (data.target.left.inv * data.firstPath.repr) =
        (permBlock Fin.revPerm * data.secondPath.repr) * c := by
  let A := data.target
  let P := data.firstPath.repr
  let Q := data.secondPath.repr
  let t := data.firstRight * b
  let R := data.secondRight
  let J : Matrix (Fin N) (Fin N) K := permBlock Fin.revPerm
  obtain ⟨ti, hti, -, htr⟩ := (data.firstRightBorel.mul hb).exists_inv
  have hgUnit : IsUnit g := A.target_eq ▸ A.target.isUnit
  have hgi := Ring.inverse_mul_cancel g hgUnit
  have hq : g * (Q * R) = P * t := by
    rw [show Q * R = G from data.second_eq.symm, he, data.first_eq, Matrix.mul_assoc]
  have hp : Ring.inverse g * P = Q * (R * ti) := by
    calc
      Ring.inverse g * P = Ring.inverse g * (P * t) * ti := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, show t * ti = 1 from htr, Matrix.mul_one]
      _ = Ring.inverse g * (g * (Q * R)) * ti := by rw [← hq]
      _ = Q * (R * ti) := by
        rw [← Matrix.mul_assoc (Ring.inverse g) g, hgi, Matrix.one_mul, Matrix.mul_assoc]
  refine ⟨R * ti, data.secondRightBorel.mul hti, ?_⟩
  change J * Ring.inverse g * A.left.val * (A.left.inv * P) = (J * Q) * (R * ti)
  calc
    _ = J * (Ring.inverse g * ((A.left.val * A.left.inv) * P)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [A.left.val_inv, Matrix.one_mul, hp, Matrix.mul_assoc]

/-- Spanning a balanced target by the independent descent-free flag values also
certifies that the lower target coordinate values are independent. -/
theorem ThreeFlagSpanData.target_values_independent
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin N)}
    {g F G : Matrix (Fin N) (Fin N) K}
    (data : ThreeFlagSpanData ν ψ u v w g F G)
    (hbal : (permutationCoxeterSystem N).length w =
      (permutationCoxeterSystem N).length u + (permutationCoxeterSystem N).length v) :
    LinearIndependent ℚ (fun e : LowerPos N => ψ (val0 ν (g e.row e.col))) := by
  have h := threeFlagValueList_length ν ψ hbal data.firstPath data.secondPath
    data.thirdPath data.target.diagonal.val
  rw [data.first_stays, data.second_stays, data.third_stays] at h
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, data.span_eq,
    finrank_span_eq_card data.independent, Fintype.card_fin]
  change numLower N = _
  simpa only [add_zero, mul_zero] using h.symm

end Counting
