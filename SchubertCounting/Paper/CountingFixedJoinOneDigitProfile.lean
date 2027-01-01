module

public import SchubertCounting.Paper.CountingFixedJoinScalarProfile
public import SchubertCounting.Paper.CountingFixedJoinIntrinsicBound

/-! # The one-digit output comparison over a split coefficient division ring -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {D K k J ι : Type} [Field K] [DivisionRing D] [Algebra K D] [Field k]
  [Fintype J] [DecidableEq J] [Nonempty J] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  {h h' m bound : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- At any two full constant points, the original scalar output controls the scaled
one-digit output over the same split coefficient division ring. -/
theorem outputOrderDominates_fixedJoin_bit
    (ρ : D →+* Matrix J J k) (hh : 0 < h) (hm : 0 < m)
    (hSplit : SplitPreservesFullness (splitGenericExtend (h := h) (ι := ι) ρ)
      (splitGenericTuple (k := k) (h := h) (ι := ι)) bound)
    (hSize : m + 1 ≤ bound) (b : ℕ) (hBudget : m ≤ b)
    (H : Option ι → Matrix (Fin h) (Fin h) K) (H' : Option ι → Matrix α α K)
    (e : Fin h' ≃ α) (hH : H none = 1) (hH' : H' none = 1)
    (hFull : PreservesFullness (RingHom.id D) (fun i => (H i).map (algebraMap K D)) bound)
    (hFull' : PreservesFullness (RingHom.id D)
      (fun i => ((H' i).submatrix e e).map (algebraMap K D)) bound)
    (C : Option ι → Matrix (Fin m) (Fin m) (Laur D)) (bit : Option ι → Bool)
    (G : (Matrix (Fin m) (Fin m) (Laur (MNSeries (CostGroup ι 0) D)))ˣ)
    (hG : G.val = letterPencilLaur C)
    (P : (Matrix (Fin m × Fin h) (Fin m × Fin h) (Laur D))ˣ)
    (Q : (Matrix (Fin m × α) (Fin m × α) (Laur D))ˣ)
    (hP : P.val = tensMat C H)
    (hQ : Q.val = tensMat (fun i => piScale ((bit i).toNat : ℤ) (C i)) H')
    (u v : Fin m → Laur D) :
    OutputOrderDominates (repeatRow u * (P⁻¹).val * repeatCol v)
      (piScale b (repeatRow u * (Q⁻¹).val * repeatCol v)) := by
  obtain ⟨G', hG', hZero, hOrder⟩ := intrinsicScalar_bit_bound ρ hh hm hSplit hSize bit C
    (replicateRow Unit u) (replicateCol Unit v) G hG
  have hOld := fixedTuple_scalar_profile H (Equiv.refl (Fin h)) hH hFull hSize C u v G hG P hP
  have hNew := fixedTuple_scalar_profile H' e hH' hFull' hSize
    (fun i => piScale ((bit i).toNat : ℤ) (C i)) u v G' hG' Q hQ
  apply outputOrderDominates_of_scalarProfiles hOld hNew hZero
  intro hf
  exact (hOrder hf).trans (by exact_mod_cast hBudget)

end Counting.FixedJoin
