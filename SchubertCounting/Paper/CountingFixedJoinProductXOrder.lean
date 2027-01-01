module

public import SchubertCounting.Paper.CountingFixedJoinOneDigitProfile
public import SchubertCounting.Paper.CountingFixedJoinProductYOrder

/-! # First-list functional comparisons over the passive coefficient division ring -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {K D k ι J : Type} [Field K] [DivisionRing D] [Algebra K D] [Field k]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype J] [DecidableEq J] [Nonempty J]
  {s h bound : ℕ}

/-- Passing central constants to the coefficient division ring commutes with both types
of constant join. -/
theorem joinPointTuple_map_preservesFullness
    (T : ι → Matrix (Fin h) (Fin h) K) (e : Fin h) (p : JoinPoint ι)
    (hFull : PreservesFullness (RingHom.id D)
        (fun l => (optLetter T l).map (algebraMap K D)) bound) :
    PreservesFullness (RingHom.id D)
      (fun l => ((joinPointTuple T e p l).submatrix (p.finIndex h) (p.finIndex h)).map
          (algebraMap K D))
      bound := by
  let H := fun l => (optLetter T l).map (algebraMap K D)
  cases p with
  | base =>
    change PreservesFullness (RingHom.id D) H bound
    exact hFull
  | individual i =>
    let B : Option ι → Matrix (Fin h) (Fin h) K := fun l => l.elim 0 (individual i e)
    have hJoined : PreservesFullness (RingHom.id D)
        (ordinalJoin H (fun l => (B l).map (algebraMap K D))) bound :=
      PreservesFullness.ordinalJoin (RingHom.id D) H (fun l => (B l).map (algebraMap K D)) hFull
    have he : (fun l => ((joinPointTuple T e (.individual i) l).submatrix
        (JoinPoint.finIndex h (.individual i)) (JoinPoint.finIndex h (.individual i))).map
            (algebraMap K D)) =
        ordinalJoin H (fun l => (B l).map (algebraMap K D)) := by
      funext l
      change ((fromBlocks (optLetter T l) (B l) 0 (optLetter T l)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).map (algebraMap K D) = _
      rw [← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      rfl
    rw [he]
    exact fun {s} hs C hC => hJoined hs C hC
  | simultaneous =>
    let B : Option ι → Matrix (Fin h) (Fin h) K := simultaneous T e
    have hJoined : PreservesFullness (RingHom.id D)
        (ordinalJoin H (fun l => (B l).map (algebraMap K D))) bound :=
      PreservesFullness.ordinalJoin (RingHom.id D) H (fun l => (B l).map (algebraMap K D)) hFull
    have he : (fun l => ((joinPointTuple T e .simultaneous l).submatrix
        (JoinPoint.finIndex h .simultaneous) (JoinPoint.finIndex h .simultaneous)).map
            (algebraMap K D)) =
        ordinalJoin H (fun l => (B l).map (algebraMap K D)) := by
      funext l
      change ((fromBlocks (optLetter T l) (B l) 0 (optLetter T l)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).map (algebraMap K D) = _
      rw [← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      rfl
    rw [he]
    exact fun {s} hs C hC => hJoined hs C hC


/-- A full base point implies that the active generic pencil is full. -/
theorem activeBase_generic_isUnit
    (T : ι → Matrix (Fin h) (Fin h) K) (e : Fin h)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur D))
    (hOld : IsUnit (tensMat C (optLetter T))) : IsUnit (letterPencilLaur C) := by
  by_contra hn
  have he := letterTensorLaur_eq_tensMat_reindex C (optLetter T) (Equiv.refl (Fin h))
  have h0 := letterTensorLaur_singular (RingHom.id D) C hn
    (fun l => (optLetter T l).map (algebraMap K D)) (Nat.zero_lt_of_lt e.isLt)
    (fun l a c z => Algebra.commutes (optLetter T l a c) z)
  change letterTensorLaur (RingHom.id D) C (fun l => (optLetter T l).map (algebraMap K D)) =
    tensMat C (optLetter T) at he
  exact h0 (he.symm ▸ hOld)

/-- A full generic pencil gives an invertible active section at every constant join. -/
theorem activeJoin_isUnit_of_generic
    (T : ι → Matrix (Fin h) (Fin h) K) (e : Fin h) (p : JoinPoint ι)
    (hFull : PreservesFullness (RingHom.id D) (fun l => (optLetter T l).map (algebraMap K D)) bound)
    (hs : s ≤ bound) (C : Option ι → Matrix (Fin s) (Fin s) (Laur D))
    (hGen : IsUnit (letterPencilLaur C)) : IsUnit (tensMat C (joinPointTuple T e p)) := by
  obtain ⟨d, hd⟩ := exists_isOrdDet hGen
  let H := joinPointTuple T e p
  let f := p.finIndex h
  let eS := Equiv.prodCongr (Equiv.refl (Fin s)) f
  have hMapped := (letterTensorOrder_of_preservesFullness (RingHom.id D)
    (fun l => ((H l).submatrix f f).map (algebraMap K D))
    (fun l a b z => Algebra.commutes (H l (f a) (f b)) z)
    (joinPointTuple_map_preservesFullness T e p hFull) hs C hd).isUnit
  have hEval := letterTensorLaur_eq_tensMat_reindex C H f
  rw [hEval] at hMapped
  exact (isUnit_map_iff (Matrix.reindexRingEquiv (Laur D) eS.symm) _).mp hMapped

/-- A first-list digit keeps every active join full over the passive coefficient
division ring. -/
theorem fixedSplitOneDigit_isUnit (ρ : D →+* Matrix J J k)
    (T : ι → Matrix (Fin h) (Fin h) K) (e : Fin h) (p : JoinPoint ι)
    (hs : 0 < s) (hSize : s + 1 ≤ bound)
    (hSplit : SplitPreservesFullness (splitGenericExtend (h := h) (ι := ι) ρ)
      (splitGenericTuple (k := k) (h := h) (ι := ι)) bound)
    (hFull : PreservesFullness (RingHom.id D) (fun l => (optLetter T l).map (algebraMap K D)) bound)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur D)) (bit : Option ι → Bool)
    (hOld : IsUnit (tensMat C (optLetter T))) :
    IsUnit (tensMat (fun i => piScale ((bit i).toNat : ℤ) (C i)) (joinPointTuple T e p)) := by
  obtain ⟨A, hA⟩ := activeBase_generic_isUnit T e C hOld
  obtain ⟨B, hB, -⟩ :=
      intrinsicScalar_bit_bound ρ (Nat.zero_lt_of_lt e.isLt) hs hSplit hSize bit C 0 0 A hA
  exact activeJoin_isUnit_of_generic T e p hFull (by omega) _ (hB ▸ B.isUnit)

/-- Over the passive division ring, the first-list digit has the functional comparisons
on every active join required by the left and right minimum-order minors. -/
theorem fixedSplitOneDigit_comparisons (ρ : D →+* Matrix J J k)
    (T : ι → Matrix (Fin h) (Fin h) K) (e : Fin h) (p : JoinPoint ι)
    (hs : 0 < s) (hSize : s + 1 ≤ bound) (b : ℕ) (hBudget : s ≤ b)
    (hSplit : SplitPreservesFullness (splitGenericExtend (h := h) (ι := ι) ρ)
      (splitGenericTuple (k := k) (h := h) (ι := ι)) bound)
    (hFull : PreservesFullness (RingHom.id D) (fun l => (optLetter T l).map (algebraMap K D)) bound)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur D)) (bit : Option ι → Bool)
    (P : (Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D))ˣ)
    (A : (Matrix (Fin s × p.Index h) (Fin s × p.Index h) (Laur D))ˣ)
    (hP : P.val = tensMat C (optLetter T))
    (hA : A.val = tensMat (fun i => piScale ((bit i).toNat : ℤ) (C i)) (joinPointTuple T e p))
    (u v : Fin s → Laur D) :
    (∀ a : p.Index h, columnOrderDominates (rightSlice e ((P⁻¹).val * repeatCol v))
      ((piScale b ((A⁻¹).val * repeatCol v)).submatrix (fun i => (i, a)) id)) ∧
    (∀ a : p.Index h, rowOrderDominates (leftSlice e (repeatRow u * (P⁻¹).val))
      ((piScale b (repeatRow u * (A⁻¹).val)).submatrix id (fun i => (i, a)))) := by
  have hh : 0 < h := Nat.zero_lt_of_lt e.isLt
  obtain ⟨G, hG⟩ := activeBase_generic_isUnit T e C (hP ▸ P.isUnit)
  have hFull' : PreservesFullness (RingHom.id D)
      (fun l => ((joinPointTuple T e p l).submatrix (p.finIndex h) (p.finIndex h)).map
          (algebraMap K D))
      bound := joinPointTuple_map_preservesFullness T e p hFull
  have hOrder (w z : Fin s → Laur D) :
      OutputOrderDominates (repeatRow w * (P⁻¹).val * repeatCol z)
        (piScale b (repeatRow w * (A⁻¹).val * repeatCol z)) :=
    outputOrderDominates_fixedJoin_bit ρ hh hs hSplit hSize b hBudget (optLetter T)
      (joinPointTuple T e p) (p.finIndex h) rfl (joinPointTuple_none T e p) hFull hFull' C bit G
          hG P A hP hA w z
  exact ⟨fun i => columnOrderDominates_of_outputOrder _ _ v e b (fun w => hOrder w v) i,
    fun i => rowOrderDominates_of_outputOrder _ _ u e b (hOrder u) i⟩

end Counting.FixedJoin
