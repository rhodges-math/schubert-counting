module

public import SchubertCounting.Paper.CountingSchubertTransversePartialOrder
public import SchubertCounting.Paper.CountingSchubertTransversePartialCells
public import SchubertCounting.Paper.CountingSchubertTransversePartial

/-! # Dimensions of partial Schubert normal spaces -/

@[expose] public section

namespace Counting

open FlagVarieties FlagVarieties.Foundations Schubert Schubert.Geometry

variable {K : Type*} [Field K] {n s : ℕ}
local notation "V" => CoordinateSpace K n
local notation "End" => Module.End K V
local notation "Mat" => Matrix (Fin n) (Fin n) K

/-- The ordered pairs of positions separated by at least one retained rank. -/
noncomputable def partialCrossPairs (d : Fin s → Fin (n + 1)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p => ∃ a, p.1.val < (d a).val ∧ (d a).val ≤ p.2.val

/-- The crossing pairs of a partial flag type, unfolded. -/
theorem mem_partialCrossPairs {d : Fin s → Fin (n + 1)} (j i : Fin n) :
    (j, i) ∈ partialCrossPairs d ↔ ∃ a, j.val < (d a).val ∧ (d a).val ≤ i.val := by
  classical
  simp [partialCrossPairs]

/-- The dimension of the partial flag variety with these retained ranks. -/
noncomputable def partialFlagDimension (d : Fin s → Fin (n + 1)) : ℕ := (partialCrossPairs d).card

private theorem chainStabilizer_basis_iff (d : Fin s → Fin (n + 1))
    (b : Module.Basis (Fin n) K V) {F : CompleteFlag K n} (hb : ∀ j, b.flag j = F.step j)
    (A : End) : A ∈ chainStabilizer (retainedFlagSubspaces F d) ↔
      ∀ i j, (j, i) ∈ partialCrossPairs d → LinearMap.toMatrix b b A i j = 0 := by
  constructor
  · intro h i j hji
    obtain ⟨k, hj, hi⟩ := (mem_partialCrossPairs j i).mp hji
    have hm : b j ∈ F.step (d k) := by
      rw [← hb]
      exact b.self_mem_flag hj
    have hx := h (F.step (d k)) ⟨k, rfl⟩ ⟨b j, hm, rfl⟩
    rw [← hb] at hx
    rw [LinearMap.toMatrix_apply]
    exact (Module.Basis.mem_flag_iff_repr_eq_zero (b := b)).mp hx i hi
  · intro h W hW
    obtain ⟨k, rfl⟩ := hW
    change (F.step (d k)).map A ≤ F.step (d k)
    rw [← hb, Submodule.map_le_iff_le_comap]
    apply (Module.Basis.flag_le_iff (b := b)).mpr
    intro j hj
    change A (b j) ∈ b.flag (d k)
    refine (Module.Basis.mem_flag_iff_repr_eq_zero (b := b)).mpr fun i hi => ?_
    simpa only [LinearMap.toMatrix_apply] using h i j ((mem_partialCrossPairs j i).mpr ⟨k, hj, hi⟩)

private noncomputable def selectedMatrixEntries (b : Module.Basis (Fin n) K V)
    (P : Finset (Fin n × Fin n)) : End →ₗ[K] (↥P → K) :=
  LinearMap.pi fun p => (Matrix.entryLinearMap K K p.val.2 p.val.1).comp
    (LinearMap.toMatrix b b).toLinearMap

private theorem selectedMatrixEntries_surjective (b : Module.Basis (Fin n) K V)
    (P : Finset (Fin n × Fin n)) : Function.Surjective (selectedMatrixEntries b P) := by
  classical
  intro x
  let B : Mat := fun i j => if h : (j, i) ∈ P then x ⟨(j, i), h⟩ else 0
  refine ⟨(LinearMap.toMatrix b b).symm B, funext fun p => ?_⟩
  change LinearMap.toMatrix b b ((LinearMap.toMatrix b b).symm B) p.val.2 p.val.1 = x p
  rw [LinearEquiv.apply_symm_apply]
  exact dite_eq_left p.prop

private theorem finrank_quotient_of_selected_entries (b : Module.Basis (Fin n) K V)
    (P : Finset (Fin n × Fin n)) (S : Submodule K End)
    (hs : ∀ A : End, A ∈ S ↔ ∀ i j, (j, i) ∈ P → LinearMap.toMatrix b b A i j = 0) :
    Module.finrank K (End ⧸ S) = P.card := by
  have hker : LinearMap.ker (selectedMatrixEntries b P) = S := by
    ext A
    rw [LinearMap.mem_ker, hs]
    constructor
    · intro h i j hij
      exact congrFun h (⟨(j, i), hij⟩ : ↥P)
    · intro h
      exact funext fun p => h p.val.2 p.val.1 p.prop
  have e := ((selectedMatrixEntries b P).quotKerEquivOfSurjective
    (selectedMatrixEntries_surjective b P)).finrank_eq
  rwa [hker, Module.finrank_pi, Fintype.card_coe] at e

/-- The flag tangent dimension depends only on the retained ranks. -/
theorem partial_flag_tangent_finrank (d : Fin s → Fin (n + 1)) (F : CompleteFlag K n) :
    Module.finrank K (PartialFlagTangentQuotient (retainedFlagSubspaces F d)) =
      partialFlagDimension d := by
  obtain ⟨b, hb⟩ := SchubertIntersections.exists_basis_flag F
  exact finrank_quotient_of_selected_entries b (partialCrossPairs d) _
    (chainStabilizer_basis_iff d b hb)

private noncomputable def columnBasis (G : Mat) (hG : IsUnit G) : Module.Basis (Fin n) K V :=
  (Pi.basisFun K (Fin n)).map (G.toLinearEquiv' hG.invertible)

private theorem columnBasis_flag (G : Mat) (hG : IsUnit G) (j : Fin (n + 1)) :
    (columnBasis G hG).flag j = (conormalFrameFlag G hG).step j := by
  rw [columnBasis, conormalFrameFlag, RingFlag.toFieldFlag_step, matrixFlag_step,
    Module.Basis.flag_map, Matrix.toLinearEquiv'_apply]
  rfl

private theorem columnBasis_apply (G : Mat) (hG : IsUnit G) (i j : Fin n) :
    columnBasis G hG j i = G i j := by
  rw [columnBasis, Module.Basis.map_apply]
  change (↑(G.toLinearEquiv' hG.invertible) : End) ((Pi.basisFun K (Fin n)) j) i = G i j
  rw [Matrix.toLinearEquiv'_apply, Pi.basisFun_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one, Matrix.col_apply]

private theorem columnBasis_perm (G : Mat) (hG : IsUnit G) (w : FinPermutation n) :
    columnBasis (G * permBlock w) (hG.mul (conormal_permBlock_isUnit w)) =
      (columnBasis G hG).reindex w.symm := by
  ext j i
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, columnBasis_apply, columnBasis_apply,
    mul_permBlock_apply]

private theorem reindex_toMatrix (b : Module.Basis (Fin n) K V) (w : FinPermutation n)
    (A : End) (i j : Fin n) :
    LinearMap.toMatrix (b.reindex w) (b.reindex w) A (w i) (w j) =
      LinearMap.toMatrix b b A i j := by
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem normal_entries (d : Fin s → Fin (n + 1)) (w : FinPermutation n)
    {F E : CompleteFlag K n} (b : Module.Basis (Fin n) K V)
    (hF : ∀ j, b.flag j = F.step j) (hE : ∀ j, (b.reindex w).flag j = E.step j)
    (A : End) :
    A ∈ chainStabilizer (retainedFlagSubspaces F d) ⊔ flagStabilizer E ↔
    ∀ i j, (j, i) ∈ partialCrossPairs d → w j < w i → LinearMap.toMatrix b b A i j = 0 := by
  classical
  have hE' (B : End) : B ∈ flagStabilizer E ↔
      ∀ i j, w j < w i → LinearMap.toMatrix b b B i j = 0 := by
    rw [flagStabilizer_basis_iff _ hE]
    constructor
    · intro h i j hij
      simpa only [reindex_toMatrix] using h (w i) (w j) hij
    · intro h i j hij
      rw [← w.apply_symm_apply i, ← w.apply_symm_apply j, reindex_toMatrix]
      exact h _ _ (by simpa only [Equiv.apply_symm_apply] using hij)
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨B, hB, C, hC, rfl⟩ i j hji hw
    rw [map_add, Matrix.add_apply, (chainStabilizer_basis_iff d b hF B).mp hB i j hji,
      (hE' C).mp hC i j hw, add_zero]
  · intro h
    let A' := LinearMap.toMatrix b b A
    let C : Mat := fun i j => if w j < w i then 0 else A' i j
    let Y := (LinearMap.toMatrix b b).symm C
    have hy : LinearMap.toMatrix b b Y = C := LinearEquiv.apply_symm_apply _ _
    refine ⟨A - Y, (chainStabilizer_basis_iff d b hF _).mpr ?_, Y, (hE' Y).mpr ?_,
      sub_add_cancel _ _⟩
    · intro i j hij
      rw [map_sub, hy, Matrix.sub_apply]
      change A' i j - (if w j < w i then 0 else A' i j) = 0
      split_ifs with hw
      · rw [sub_zero]
        exact h i j hij hw
      · exact sub_self _
    · intro i j hij
      rw [hy]
      exact ite_eq_left hij

/-- The normal dimension at a partial Schubert cell plus the length of its
minimal index is the dimension of the partial flag variety. -/
theorem partial_normal_finrank_add_length (d : Fin s → Fin (n + 1))
    {w : FinPermutation n} (hw : PartialSchubertMinimal d w)
    {F E : CompleteFlag K n} (hrel : SchubertRelativePosition w F E) :
    Module.finrank K (End ⧸ (chainStabilizer (retainedFlagSubspaces F d) ⊔ flagStabilizer E)) +
      w.length = partialFlagDimension d := by
  classical
  obtain ⟨G, hG, rfl, rfl⟩ := hrel
  let b := columnBasis (G * permBlock w) (hG.mul (conormal_permBlock_isUnit w))
  have hF (j) := columnBasis_flag (G * permBlock w) (hG.mul (conormal_permBlock_isUnit w)) j
  have hE (j) : (b.reindex w).flag j = (conormalFrameFlag G hG).step j := by
    have he : b.reindex w = columnBasis G hG := by
      dsimp only [b]
      rw [columnBasis_perm G hG w]
      ext i r
      simp only [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [he, columnBasis_flag]
  let good (p : Fin n × Fin n) := w p.1 < w p.2
  let P := (partialCrossPairs d).filter good
  let Q := (partialCrossPairs d).filter (fun p => ¬ good p)
  have hd := finrank_quotient_of_selected_entries b P
    (chainStabilizer (retainedFlagSubspaces (conormalFrameFlag (G * permBlock w)
      (hG.mul (conormal_permBlock_isUnit w))) d) ⊔ flagStabilizer (conormalFrameFlag G hG))
    fun A => (normal_entries d w b hF hE A).trans
      (by simp only [P, good, Finset.mem_filter, and_imp])
  have hQ : Q = w.inversionSet := by
    ext p
    obtain ⟨j, i⟩ := p
    rw [show (j, i) ∈ Q ↔ (j, i) ∈ partialCrossPairs d ∧ ¬ w j < w i from Finset.mem_filter,
      FinPermutation.mem_inversionSet_iff]
    constructor
    · rintro ⟨hji, hwi⟩
      obtain ⟨k, hk, hk'⟩ := (mem_partialCrossPairs j i).mp hji
      have hlt : j < i := Fin.lt_def.mpr (hk.trans_le hk')
      exact ⟨hlt, lt_of_le_of_ne (not_lt.mp hwi) (w.injective.ne hlt.ne')⟩
    · rintro ⟨hji, hwi⟩
      exact ⟨(mem_partialCrossPairs j i).mpr (partial_inversion_crosses hw hji hwi), hwi.not_gt⟩
  have hcount : P.card + Q.card = (partialCrossPairs d).card :=
    Finset.card_filter_add_card_filter_not good
  rw [hd, ← show Q.card = w.length from congrArg Finset.card hQ]
  exact hcount

end Counting
