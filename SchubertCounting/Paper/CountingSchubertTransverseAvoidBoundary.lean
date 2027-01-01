module

public import SchubertCounting.Paper.CountingSchubertTransverseBoundary
public import SchubertCounting.Paper.CountingSchubertTransverseCodim
public import SchubertCounting.Paper.CountingSchubertTransverseTangent
public import SchubertCounting.Paper.CountingSchubertTransverseTransport
public import SchubertCounting.FlagVarieties.TypeA.Permutations.BruhatGraded

/-! # Boundary avoidance for expected-dimension-zero Schubert intersections -/

@[expose] public section

namespace Counting

open AlgebraicGeometry FlagVarieties FlagVarieties.Foundations Schubert Schubert.Geometry
open SchubertIntersections

universe u

variable {K : Type u} [Field K] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) K
local notation "longest" => (Fin.revPerm : FinPermutation n)

private theorem conormalFrameFlag_upper_right (G U : Mat) (hG : IsUnit G) (hU : IsUnit U)
    (hu : U.IsUpperTriangular) :
    conormalFrameFlag (G * U) (hG.mul hU) = conormalFrameFlag G hG :=
  congrArg RingFlag.toFieldFlag (matrixFlag_mul_of_upper G U _ _
    ((Matrix.isUnit_iff_isUnit_det U).mp hU) hu)

/-- A common frame records the relative Schubert position of a pair of flags. -/
def SchubertRelativePosition (w : Equiv.Perm (Fin n)) (F E : CompleteFlag K n) : Prop :=
  ∃ (G : Mat) (hG : IsUnit G),
    conormalFrameFlag G hG = E ∧
      conormalFrameFlag (G * permBlock w) (hG.mul (conormal_permBlock_isUnit w)) = F

/-- The normal dimension at a flag in relative position is the complement of the
permutation's length. -/
theorem schubert_normal_finrank_relativePosition {w : Equiv.Perm (Fin n)}
    {F E : CompleteFlag K n} (h : SchubertRelativePosition w F E) :
    Module.finrank K (SchubertNormal F E) + FinPermutation.length w =
      FinPermutation.length longest := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  exact schubert_normal_finrank_add_length G hG w

/-- The tangent dimension at every complete flag is the longest permutation's length. -/
theorem flag_tangent_quotient_finrank (F : CompleteFlag K n) :
    Module.finrank K (FlagTangentQuotient F) = FinPermutation.length longest := by
  obtain ⟨G, hG, rfl⟩ := exists_conormalFrameFlag F
  have hr : SchubertRelativePosition (Equiv.refl (Fin n)) (conormalFrameFlag G hG)
      (conormalFrameFlag G hG) := by
    refine ⟨G, hG, rfl, ?_⟩
    change conormalFrameFlag (G * permBlock (1 : Equiv.Perm (Fin n))) _ = _
    have e : G * permBlock (1 : Equiv.Perm (Fin n)) = G := by
      rw [permBlock_one, Matrix.mul_one]
    exact congrArg RingFlag.toFieldFlag (matrixFlag_congr' e)
  have h := schubert_normal_finrank_relativePosition hr
  rw [FinPermutation.length_refl, add_zero] at h
  change Module.finrank K (Module.End K (CoordinateSpace K n) ⧸ (flagStabilizer
    (conormalFrameFlag G hG) ⊔ flagStabilizer (conormalFrameFlag G hG))) = _ at h
  rw [sup_idem] at h
  exact h

/-- In a transverse intersection whose prescribed codimensions fill the ambient
dimension, weak Bruhat inequalities at an intersection point must be equalities. -/
theorem eq_of_transverse_bruhat_below {ι : Type*} [Fintype ι]
    (F : CompleteFlag K n) (E : ι → CompleteFlag K n) (v w : ι → Equiv.Perm (Fin n))
    (hrel : ∀ a, SchubertRelativePosition (v a) F (E a))
    (hB : ∀ a, FinPermutation.StrongBruhatLE (v a) (w a))
    (htrans : Function.Surjective (schubertNormalMap F E))
    (hdim : (∑ a : ι, (FinPermutation.length longest - FinPermutation.length (w a))) =
      FinPermutation.length longest) : v = w := by
  classical
  have hcodim (a) : Module.finrank K (SchubertNormal F (E a)) =
      FinPermutation.length longest - FinPermutation.length (v a) := by
    have h := schubert_normal_finrank_relativePosition (hrel a)
    omega
  have hbound := schubert_normal_codim_le F E htrans
  simp only [hcodim, flag_tangent_quotient_finrank] at hbound
  have hle (a) : FinPermutation.length longest - FinPermutation.length (w a) ≤
      FinPermutation.length longest - FinPermutation.length (v a) :=
    Nat.sub_le_sub_left (FinPermutation.length_le_of_strongBruhatLE (hB a)) _
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hle a)
  rw [hdim] at hsum
  have heq := (Finset.sum_eq_sum_iff_of_le (fun a (_ : a ∈ Finset.univ) => hle a)).mp
    (hdim.trans (le_antisymm hbound hsum).symm)
  funext a
  apply FinPermutation.eq_of_strongBruhatLE_of_length_eq (hB a)
  have he := heq a (Finset.mem_univ _)
  have hw := FinPermutation.length_longestRelative_add (w a)
  have hv := FinPermutation.length_longestRelative_add (v a)
  omega

variable [IsAlgClosed K]

/-- A point of a translated closure admits a relative cell index below the
closure's index. The relative frame is obtained from the normalized cell frame. -/
theorem exists_relativePosition_of_translate
    (G H : Mat) (hG : IsUnit G) (hH : IsUnit H) (w : Equiv.Perm (Fin n))
    (h : FlagScheme.ofRingFlag K
      (matrixFlag (G⁻¹ * H) ((Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.isUnit_nonsing_inv_iff.mpr hG).mul hH))) (IsLocalRing.closedPoint K) ∈
        (schubertVariety K n w).support) :
    ∃ v, FinPermutation.StrongBruhatLE v w ∧ SchubertRelativePosition v
      (conormalFrameFlag H hH) (conormalFrameFlag G hG) := by
  obtain ⟨v, x, hle, hx⟩ := exists_schubert_cell_of_support w _ h
  obtain ⟨U, hU, hup, hUv, ex⟩ := cellFlag_eq_upper_perm v x
  let u := (Matrix.isUnit_iff_isUnit_det U).mpr hU
  have hre : conormalFrameFlag (U * permBlock v) (u.mul (conormal_permBlock_isUnit v)) =
      conormalFrameFlag (G⁻¹ * H) ((Matrix.isUnit_nonsing_inv_iff.mpr hG).mul hH) :=
    congrArg RingFlag.toFieldFlag (ex.symm.trans hx)
  refine ⟨v, hle, G * U, hG.mul u, conormalFrameFlag_upper_right G U hG u hup, ?_⟩
  let e := G.toLinearEquiv' hG.invertible
  have e' := congrArg (fun F => FieldFlags.transport F e) hre
  dsimp only [e] at e'
  rw [← conormal_frame_mul_transport, ← conormal_frame_mul_transport] at e'
  have h₁ : (G * U) * permBlock v = G * (U * permBlock v) := mul_assoc _ _ _
  have h₂ : G * (G⁻¹ * H) = H :=
    Matrix.mul_nonsing_inv_cancel_left G H ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  exact (congrArg RingFlag.toFieldFlag (matrixFlag_congr' h₁)).trans
    (e'.trans (congrArg RingFlag.toFieldFlag (matrixFlag_congr' h₂)))

/-- At a transverse expected-dimension-zero intersection, a rational point of
all translated Schubert closures belongs to all of the prescribed open cells. -/
theorem transverse_closures_avoid_boundary {ι : Type*} [Fintype ι]
    (G : ι → Mat) (hG : ∀ a, IsUnit (G a)) (H : Mat) (hH : IsUnit H)
    (w : ι → Equiv.Perm (Fin n))
    (hmem : ∀ a, FlagScheme.ofRingFlag K
      (matrixFlag ((G a)⁻¹ * H) ((Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.isUnit_nonsing_inv_iff.mpr (hG a)).mul hH))) (IsLocalRing.closedPoint K) ∈
        (schubertVariety K n (w a)).support)
    (htrans : Function.Surjective
      (schubertNormalMap (conormalFrameFlag H hH) (fun a => conormalFrameFlag (G a) (hG a))))
    (hdim : (∑ a : ι, (FinPermutation.length longest - FinPermutation.length (w a))) =
      FinPermutation.length longest) :
    ∀ a, SchubertRelativePosition (w a) (conormalFrameFlag H hH)
      (conormalFrameFlag (G a) (hG a)) := by
  choose v hB hrel using fun a => exists_relativePosition_of_translate
    (G a) H (hG a) hH (w a) (hmem a)
  have he := eq_of_transverse_bruhat_below _ _ v w hrel hB htrans hdim
  simpa only [he] using hrel

end Counting
