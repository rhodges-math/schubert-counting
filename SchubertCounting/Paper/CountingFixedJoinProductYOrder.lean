module

public import SchubertCounting.Paper.CountingFixedJoinScalarProfile
public import SchubertCounting.Paper.CountingFixedJoinSplitFullness
public import SchubertCounting.Paper.CountingFixedJoinIntrinsicBound
public import SchubertCounting.Paper.CountingFixedJoinTuple
public import SchubertCounting.Paper.CountingFixedJoinProductExactReadback

/-! # One-digit order estimates for the typed product sections -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E κ : Type} [Field E] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {m h bound : ℕ}

/-- Base tuple fullness also holds at either constant join, with the ordinal copy order
used for scalar output profiles. -/
theorem joinPointTuple_preservesFullness
    (T : κ → Matrix (Fin h) (Fin h) E) (e : Fin h) (p : JoinPoint κ)
    (hFull : PreservesFullness (RingHom.id E) (optLetter T) bound) :
    PreservesFullness (RingHom.id E)
      (fun i => (joinPointTuple T e p i).submatrix (p.finIndex h) (p.finIndex h)) bound := by
  cases p with
  | base => exact hFull
  | individual l =>
    exact PreservesFullness.ordinalJoin (RingHom.id E) (optLetter T)
      (fun i => i.elim 0 (individual l e)) hFull
  | simultaneous =>
      exact PreservesFullness.ordinalJoin (RingHom.id E) (optLetter T) (simultaneous T e) hFull

private theorem central_commute (a b : E) : Commute a ((RingHom.id E) b) :=
  mul_comm a b

/-- Invertibility at the old base point implies generic fullness for the scalar section. -/
theorem scalarSection_generic_isUnit (T : κ → Matrix (Fin h) (Fin h) E) (e : Fin h)
    (C : Option κ → Matrix (Fin m) (Fin m) (Laur E))
    (hBase : IsUnit (tensMat C (optLetter T))) : IsUnit (letterPencilLaur C) := by
  by_contra hn
  have hSing := letterTensorLaur_singular (RingHom.id E) C hn (optLetter T)
    (Nat.zero_lt_of_lt e.isLt) (fun _ _ _ => central_commute _)
  have he : letterTensorLaur (RingHom.id E) C (optLetter T) = tensMat C (optLetter T) :=
    letterTensorLaur_eq_tensMat_reindex C (optLetter T) (Equiv.refl (Fin h))
  exact hSing (he.symm ▸ hBase)

/-- A full generic Laurent section evaluates invertibly at every base or join point of
a tuple with the fixed fullness property. -/
theorem scalarSection_joinPoint_isUnit (T : κ → Matrix (Fin h) (Fin h) E) (e : Fin h)
    (p : JoinPoint κ) (hFull : PreservesFullness (RingHom.id E) (optLetter T) bound)
    (hm : m ≤ bound) (C : Option κ → Matrix (Fin m) (Fin m) (Laur E))
    (hGen : IsUnit (letterPencilLaur C)) : IsUnit (tensMat C (joinPointTuple T e p)) := by
  obtain ⟨d, hd⟩ := exists_isOrdDet hGen
  have hSpec := (letterTensorOrder_of_preservesFullness (RingHom.id E) _
    (fun _ _ _ => central_commute _) (joinPointTuple_preservesFullness T e p hFull) hm C hd).isUnit
  have he := letterTensorLaur_eq_tensMat_reindex C (joinPointTuple T e p) (p.finIndex h)
  change letterTensorLaur (RingHom.id E) C
    (fun i => (joinPointTuple T e p i).submatrix (p.finIndex h) (p.finIndex h)) = _ at he
  rw [he] at hSpec
  let eq := Equiv.prodCongr (Equiv.refl (Fin m)) (p.finIndex h)
  have h' := hSpec.map (Matrix.reindexRingEquiv (Laur E) eq)
  change IsUnit (((tensMat C (joinPointTuple T e p)).submatrix eq eq).submatrix
      eq.symm eq.symm) at h'
  have hBack : ((tensMat C (joinPointTuple T e p)).submatrix eq eq).submatrix eq.symm eq.symm =
      tensMat C (joinPointTuple T e p) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rwa [hBack] at h'

private theorem splitFullness_scalar (T : κ → Matrix (Fin h) (Fin h) E)
    (hFull : PreservesFullness (RingHom.id E) (optLetter T) bound) :
    SplitPreservesFullness
      (splitGenericExtend (h := h) (ι := κ) (Matrix.scalar Unit : E →+* Matrix Unit Unit E))
      (splitGenericTuple (k := E) (h := h) (ι := κ)) bound :=
  splitPreservesFullness_of_fixed (Matrix.scalar Unit : E →+* Matrix Unit Unit E)
    (optLetter T) (optLetter T) rfl (fun _ _ _ => rfl) hFull

/-- A section's new Laurent pencil is full at every join point after a digit update. -/
theorem scalarSection_bit_isUnit
    (T : κ → Matrix (Fin h) (Fin h) E) (e : Fin h) (p : JoinPoint κ)
    (hFull : PreservesFullness (RingHom.id E) (optLetter T) bound)
    (hm : 0 < m) (hSize : m + 1 ≤ bound)
    (C : Option κ → Matrix (Fin m) (Fin m) (Laur E)) (bit : Option κ → Bool)
    (hBase : IsUnit (tensMat C (optLetter T))) :
    IsUnit (tensMat (fun i => piScale ((bit i).toNat : ℤ) (C i)) (joinPointTuple T e p)) := by
  obtain ⟨J, hJ⟩ := scalarSection_generic_isUnit T e C hBase
  obtain ⟨A, hA, -⟩ := intrinsicScalar_bit_bound _ (Nat.zero_lt_of_lt e.isLt) hm
    (splitFullness_scalar T hFull) hSize bit C 0 0 J hJ
  exact scalarSection_joinPoint_isUnit T e p hFull (by omega) _ (hA ▸ A.isUnit)

/-- Changing a digit gives the two functional order comparisons for a scalar section.
It suffices that the budget bounds the section's number of states. -/
theorem YSectionOrderComparisons_of_fullness
    (T : κ → Matrix (Fin h) (Fin h) E) (e : Fin h) (p : JoinPoint κ)
    (hFull : PreservesFullness (RingHom.id E) (optLetter T) bound)
    (hm : 0 < m) (hSize : m + 1 ≤ bound) (b : ℕ) (hBudget : m ≤ b)
    (C : Option κ → Matrix (Fin m) (Fin m) (Laur E)) (bit : Option κ → Bool)
    (J : (Matrix (Fin m × Fin h) (Fin m × Fin h) (Laur E))ˣ)
    (A : (Matrix (Fin m × p.Index h) (Fin m × p.Index h) (Laur E))ˣ)
    (hJ : J.val = tensMat C (optLetter T))
    (hA : A.val = tensMat (fun i => piScale ((bit i).toNat : ℤ) (C i)) (joinPointTuple T e p))
    (u v : Fin m → Laur E) :
    YSectionOrderComparisons (J⁻¹).val (A⁻¹).val e b u v := by
  let C' := fun i => piScale ((bit i).toNat : ℤ) (C i)
  have hBase := scalarSection_generic_isUnit T e C (hJ ▸ J.isUnit)
  obtain ⟨B, hB⟩ := hBase
  have hFull' : PreservesFullness (RingHom.id E)
      (fun i => (joinPointTuple T e p i).submatrix (p.finIndex h) (p.finIndex h)) bound :=
    joinPointTuple_preservesFullness T e p hFull
  have hOrder (w z : Fin m → Laur E) : OutputOrderDominates
      (repeatRow w * (J⁻¹).val * repeatCol z)
          (piScale b (repeatRow w * (A⁻¹).val * repeatCol z)) := by
    obtain ⟨B', hB', hZero, hBit⟩ := intrinsicScalar_bit_bound _ (Nat.zero_lt_of_lt e.isLt) hm
      (splitFullness_scalar T hFull) hSize bit C (replicateRow Unit w) (replicateCol Unit z) B hB
    have hP := fixedTuple_scalar_profile (optLetter T) (Equiv.refl (Fin h)) rfl hFull hSize
      C w z B hB J hJ
    have hZ := fixedTuple_scalar_profile (joinPointTuple T e p) (p.finIndex h)
      (joinPointTuple_none T e p) hFull' hSize C' w z B' hB' A hA
    apply outputOrderDominates_of_scalarProfiles hP hZ hZero
    intro hf
    exact (hBit hf).trans (by exact_mod_cast hBudget)
  exact ⟨fun i => columnOrderDominates_of_outputOrder _ _ v e b (fun w => hOrder w v) i,
    fun i => rowOrderDominates_of_outputOrder _ _ u e b (hOrder u) i⟩

end Counting.FixedJoin
