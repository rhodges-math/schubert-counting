module

public import SchubertCounting.Paper.CountingFixedJoinCompressionProfile
public import SchubertCounting.Paper.CountingCoeffPathTensor

/-! # Scalar output profiles at typed copies of a fixed tuple -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

section Comparison

variable {D E : Type} [DivisionRing D] [DivisionRing E] {α β : Type*}
  [Fintype α] [DecidableEq α]

/-- A specialized scalar output either vanishes with its generic scalar, or has an
invertible leading coefficient at the generic order and no terms below it. -/
def ScalarOutputProfile (f : Laur D) (P : Matrix α α (Laur E)) : Prop :=
  (f = 0 ∧ P = 0) ∨ f ≠ 0 ∧ IsUnit (laurCoeffMat P (ordZ f)) ∧
    ∀ i j, (ordZ f : WithTop ℤ) ≤ ordL (P i j)

/-- The two generic scalar orders and the leading coefficient of the old
specialization give the matrix comparison needed for a digit update. -/
theorem outputOrderDominates_of_scalarProfiles [Fintype β] [DecidableEq β]
    {f g : Laur D} {P : Matrix α α (Laur E)} {Z : Matrix β β (Laur E)}
    (hP : ScalarOutputProfile f P) (hZ : ScalarOutputProfile g Z)
    (hZero : g = 0 ↔ f = 0) (b : ℤ) (hOrder : f ≠ 0 → |ordZ g - ordZ f| ≤ b) :
    OutputOrderDominates P (piScale b Z) := by
  apply outputOrderDominates_of_shift
  rcases hP with ⟨hf, hP⟩ | ⟨hf, hLead, -⟩
  · rcases hZ with ⟨_, hZ⟩ | ⟨hg, -⟩
    · exact Or.inl ⟨hP, hZ⟩
    · exact (hg (hZero.mpr hf)).elim
  · rcases hZ with ⟨hg, -⟩ | ⟨_, _, hZ⟩
    · exact (hf (hZero.mp hg)).elim
    · have h := (abs_le.mp (hOrder hf)).1
      exact Or.inr ⟨ordZ f, ordZ g, hLead, hZ, by omega⟩

end Comparison

section Evaluation

variable {K E ι : Type} [Field K] [DivisionRing E] [Algebra K E]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {s h bound : ℕ}
  {α : Type*} [Fintype α] [DecidableEq α]

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

/-- The scalar selected by a row and column of the generic inverse. -/
noncomputable def genericScalarOutput (J : (Matrix (Fin s) (Fin s) (Laur G))ˣ)
    (u v : Fin s → Laur E) : Laur G :=
  ((replicateRow Unit u).map inc * (J⁻¹).val * (replicateCol Unit v).map inc) () ()

private theorem mapL_id_apply (x : Laur E) : mapL (RingHom.id E) x = x :=
  laur_ext fun j => coeffL_mapL (φ := RingHom.id E) x j

/-- The generic scalar profile holds for the repeated endpoints at a
typed tensor, with the copy order specified by an equivalence. -/
theorem fixedTuple_scalar_profile
    (H : Option ι → Matrix α α K) (e : Fin h ≃ α) (hH : H none = 1)
    (hFull : PreservesFullness (RingHom.id E)
      (fun i => ((H i).submatrix e e).map (algebraMap K E)) bound) (hs : s + 1 ≤ bound)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur E)) (u v : Fin s → Laur E)
    (J : (Matrix (Fin s) (Fin s) (Laur G))ˣ) (hJ : J.val = letterPencilLaur C)
    (A : (Matrix (Fin s × α) (Fin s × α) (Laur E))ˣ) (hA : A.val = tensMat C H) :
    ScalarOutputProfile (genericScalarOutput J u v) (repeatRow u * (A⁻¹).val * repeatCol v) := by
  let Y := fun i => ((H i).submatrix e e).map (algebraMap K E)
  let eS := Equiv.prodCongr (Equiv.refl (Fin s)) e
  let eO := (Equiv.uniqueProd (Fin h) Unit).trans e
  let P : Matrix α α (Laur E) := repeatRow u * (A⁻¹).val * repeatCol v
  let A' := A.map (Matrix.reindexRingEquiv (Laur E) eS.symm).toMonoidHom
  have hA' : A'.val = letterTensorLaur (RingHom.id E) C Y := by
    change A.val.submatrix eS eS = _
    rw [letterTensorLaur_eq_tensMat_reindex, hA]
  have hY : Y none = 1 := by
    dsimp only [Y]
    rw [hH, Matrix.submatrix_one_equiv]
    exact (algebraMap K E).mapMatrix.map_one
  have hOut :
      rankKronR (h := h) ((replicateRow Unit u).map (mapL (RingHom.id E))) *
        (A'⁻¹).val * rankKronR ((replicateCol Unit v).map (mapL (RingHom.id E))) =
        P.submatrix eO eO := by
    have hU : rankKronR (h := h) ((replicateRow Unit u).map (mapL (RingHom.id E))) =
        (repeatRow u).submatrix eO eS := by
      refine Matrix.ext fun i j => ?_
      by_cases hij : i.2 = j.2 <;>
        simp [rankKronR, repeatRow, eO, eS, hij, mapL_id_apply]
    have hV : rankKronR (h := h) ((replicateCol Unit v).map (mapL (RingHom.id E))) =
        (repeatCol v).submatrix eS eO := by
      refine Matrix.ext fun i j => ?_
      by_cases hij : i.2 = j.2 <;>
        simp [rankKronR, repeatCol, eO, eS, hij, mapL_id_apply]
    have hI : (A'⁻¹).val = (A⁻¹).val.submatrix eS eS := rfl
    rw [hU, hV, hI, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have h := fixedTuple_output_profile (RingHom.id E) Y hY
    (fun i a b c => Algebra.commutes (H i (e a) (e b)) c) hFull hs C
    (replicateRow Unit u) (replicateCol Unit v) J hJ A' hA'
  dsimp only at h
  rw [hOut] at h
  rcases h with ⟨hf, hz⟩ | ⟨hf, hLead, hOrder⟩
  · refine Or.inl ⟨congrArg (fun M : Matrix Unit Unit (Laur G) => M () ()) hf, ?_⟩
    refine Matrix.ext fun i j => ?_
    have hij := congrArg (fun M : Matrix (Unit × Fin h) (Unit × Fin h) (Laur E) =>
      M (eO.symm i) (eO.symm j)) hz
    simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.zero_apply] using hij
  · have hn : genericScalarOutput J u v ≠ 0 := by
      intro hz
      apply hf
      refine Matrix.ext fun ⟨⟩ ⟨⟩ => ?_
      exact hz
    have hL := hLead.map (Matrix.reindexRingEquiv E eO)
    refine Or.inr ⟨hn, ?_, fun i j => ?_⟩
    · convert hL using 1
      refine Matrix.ext fun i j => ?_
      change coeffL (P i j) _ = coeffL (P (eO (eO.symm i)) (eO (eO.symm j))) _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    · simpa only [genericScalarOutput, P, Matrix.submatrix_apply, Equiv.apply_symm_apply] using
        hOrder (eO.symm i) (eO.symm j)

end Evaluation

end Counting.FixedJoin
