module

public import SchubertCounting.Paper.CountingValueLatticeBackstepSolutions
public import SchubertCounting.Paper.CountingPerturbConjRich

/-! # The Richardson incidence of the inverse frame -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "N" => (m + 1)

private theorem richardson_mul_upperBorel {a z : Equiv.Perm (Fin N)}
    {F r : Matrix (Fin N) (Fin N) K} (hF : InRichardson a z F) (hr : InUpperBorel r) :
    InRichardson a z (F * r) := by
  obtain ⟨⟨c, d, hc, hd, hcd⟩, ⟨X, b, hX, hb, hXb⟩⟩ := hF
  refine ⟨⟨c, d * r, hc, hd.mul hr, ?_⟩, ⟨X, b * r, hX, hb.mul hr, ?_⟩⟩
  · rw [hcd, Matrix.mul_assoc]
  · rw [hXb, Matrix.mul_assoc]

/-- The two inverse-frame representatives lie in their Richardson strata. -/
theorem ThreeFlagSpanData.backstep_pair_inRichardson
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin N)}
    {g F G : Matrix (Fin N) (Fin N) K}
    (data : ThreeFlagSpanData ν ψ u v w g F G) :
    let J := (Fin.revPerm : Equiv.Perm (Fin N))
    InRichardson (J * (J * w)) (J * (J * v)) (permBlock Fin.revPerm * data.secondPath.repr) ∧
      InRichardson (J * u) (J * (J * v)) (data.target.left.inv * data.firstPath.repr) := by
  dsimp only
  refine ⟨inRichardson_rev_mul' data.secondPath.inRichardson, ?_⟩
  have hH : data.target.left.inv * data.firstPath.repr = data.thirdPath.repr * data.thirdRight := by
    rw [← data.third_eq, ← Matrix.mul_assoc, data.target.left.inv_val, Matrix.one_mul]
  rw [hH]
  exact richardson_mul_upperBorel data.thirdPath.inRichardson data.thirdRightBorel

/-- Independent strictly Monge inverse target values suffice to construct the inverse
three-flag span data for the very same solution. -/
theorem ThreeFlagSpanData.exists_backstep_of_target_values
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin N)}
    {g F G b : Matrix (Fin N) (Fin N) K}
    (data : ThreeFlagSpanData ν ψ u v w g F G)
    (hbal : (permutationCoxeterSystem N).length w =
      (permutationCoxeterSystem N).length u + (permutationCoxeterSystem N).length v)
    (hb : InUpperBorel b) (he : g * G = F * b) :
    let J := (Fin.revPerm : Equiv.Perm (Fin N))
    let B := backwardRotationTarget g data.target.left.val
    IsStrictMongeValue (fun e : LowerPos N => val0 ν (B e.row e.col)) →
    LinearIndependent ℚ (fun e : LowerPos N => ψ (val0 ν (B e.row e.col))) →
    Nonempty (ThreeFlagSpanData ν ψ (J * w) u (J * v) B
      (permBlock Fin.revPerm * data.secondPath.repr)
        (data.target.left.inv * data.firstPath.repr)) := by
  intro J B hmB hωB
  let A := data.target
  have hFactor : IsFactor g A.left.val A.diagonal.val A.right.val :=
    ⟨A.leftUni, A.diagUnit, A.rightUni, A.target_eq.symm.trans (congrArg Units.val A.matrix_eq)⟩
  have hB := backwardRotation_lower hFactor
  have hBz (i j : Fin N) (hij : j ≤ i) : B i j ≠ 0 := by
    intro h
    apply hωB.ne_zero (LowerPos.mk i j hij)
    change ψ (val0 ν (B i j)) = 0
    rw [h, val0_zero, map_zero]
  have hbalB : (permutationCoxeterSystem N).length (J * v) =
      (permutationCoxeterSystem N).length (J * w) + (permutationCoxeterSystem N).length u := by
    have hv := length_rev_mul_add v
    have hw := length_rev_mul_add w
    change (permutationCoxeterSystem N).length (Fin.revPerm * v) =
      (permutationCoxeterSystem N).length (Fin.revPerm * w) + (permutationCoxeterSystem N).length u
    omega
  obtain ⟨hF, hG⟩ := data.backstep_pair_inRichardson
  obtain ⟨c, hc, hPair⟩ := data.backstep_pair_relation hb he
  exact exists_threeFlagSpan ν ψ hbalB hB hBz hmB hωB hF hG hc hPair

end Counting
