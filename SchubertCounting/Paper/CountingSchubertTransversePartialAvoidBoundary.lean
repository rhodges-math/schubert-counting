module

public import SchubertCounting.Paper.CountingSchubertTransversePartialCodim
public import SchubertCounting.Paper.CountingSchubertTransversePartialClosure
public import SchubertCounting.Paper.CountingSchubertTransversePartialPoints

/-! # Boundary avoidance for balanced intersections of partial Schubert closures -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory FlagVarieties FlagVarieties.Foundations
open Schubert Schubert.Geometry SchubertIntersections
universe u
variable {K : Type u} [Field K] {n s : ℕ}
local notation "V" => CoordinateSpace K n
local notation "End" => Module.End K V
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "unitOfDet" => fun M => Iff.mpr (Matrix.isUnit_iff_isUnit_det M)

private theorem permBlock_basis {R : Type u} [CommRing R] (b : FinPermutation n) (k : Fin n) :
    Matrix.toLin' (permBlock b : Mat R) ((Pi.basisFun R (Fin n)) k) =
      (Pi.basisFun R (Fin n)) (b k) := by
  ext i
  rw [Pi.basisFun_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply,
    permBlock_apply,
    Pi.basisFun_apply]
  by_cases h : i = b k
  · subst i
    rw [ite_eq_left rfl, Pi.single_eq_same]
  · rw [ite_eq_right h, Pi.single_eq_of_ne h]

private theorem stdSpan_map_retained_perm {R : Type u} [CommRing R] {d : Fin s → Fin (n + 1)}
    {b : FinPermutation n} (hb : PreservesRetainedRanks d b) (i : Fin s) :
    (stdSpan R n (d i).val).map (Matrix.toLin' (permBlock b)) = stdSpan R n (d i).val := by
  rw [stdSpan, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨b k, (hb i k).mpr hk, (permBlock_basis b k).symm⟩
  · rintro ⟨k, hk, rfl⟩
    change k.val < (d i).val at hk
    have hbk : (b (b.symm k)).val < (d i).val := by rwa [Equiv.apply_symm_apply]
    refine ⟨_, ⟨b.symm k, (hb i (b.symm k)).mp hbk, rfl⟩, ?_⟩
    rw [permBlock_basis, Equiv.apply_symm_apply]

/-- Multiplying a frame on the right by a permutation preserving the retained
prefixes leaves each retained flag step unchanged, over any coefficient ring. -/
theorem matrixFlag_perm_retained {R : Type u} [CommRing R] {d : Fin s → Fin (n + 1)}
    {b : FinPermutation n} (hb : PreservesRetainedRanks d b) (M : Mat R) (hM : IsUnit M.det)
    (hMb : IsUnit (M * permBlock b).det) (i : Fin s) :
    (matrixFlag (M * permBlock b) hMb).step (d i) = (matrixFlag M hM).step (d i) := by
  apply Module.Grassmannian.ext
  rw [matrixFlag_step, matrixFlag_step, Matrix.toLin'_apply' (M * permBlock b),
    Matrix.mulVecLin_mul, Submodule.map_comp, ← Matrix.toLin'_apply' (permBlock b),
    stdSpan_map_retained_perm hb]
  rfl

/-- A complete relative position may be sorted within the omitted blocks, at the
cost of changing its complete refinement and keeping its retained steps. -/
theorem partial_sorted_relativePosition (d : Fin s → Fin (n + 1))
    {F E : CompleteFlag K n} {v : FinPermutation n} (h : SchubertRelativePosition v F E) :
    ∃ (w : FinPermutation n) (F' : CompleteFlag K n),
      FinPermutation.StrongBruhatLE w v ∧ PartialSchubertMinimal d w ∧
        SchubertRelativePosition w F' E ∧ ∀ i, F'.step (d i) = F.step (d i) := by
  obtain ⟨w, b, hw, hb, he, hle⟩ := exists_partial_schubert_minimal d v
  obtain ⟨G, hG, rfl, rfl⟩ := h
  let hP := hG.mul (conormal_permBlock_isUnit w)
  let F' := conormalFrameFlag (G * permBlock w) hP
  refine ⟨w, F', hle, hw, ⟨G, hG, rfl, rfl⟩, fun i => ?_⟩
  have hmul : (G * permBlock w) * permBlock b = G * permBlock v := by
    rw [Matrix.mul_assoc, permBlock_mul, he]
  have hdet : IsUnit ((G * permBlock w) * permBlock b).det := by
    rw [hmul]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (hG.mul (conormal_permBlock_isUnit v))
  let hWd := (Matrix.isUnit_iff_isUnit_det _).mp hP
  let hVd := (Matrix.isUnit_iff_isUnit_det _).mp (hG.mul (conormal_permBlock_isUnit v))
  change ((matrixFlag (G * permBlock w) hWd).step (d i)).toSubmodule =
    ((matrixFlag (G * permBlock v) hVd).step (d i)).toSubmodule
  have hp := matrixFlag_perm_retained hb (G * permBlock w)
    ((Matrix.isUnit_iff_isUnit_det _).mp hP) hdet i
  have e : matrixFlag ((G * permBlock w) * permBlock b) hdet =
      matrixFlag (G * permBlock v) ((Matrix.isUnit_iff_isUnit_det _).mp
        (hG.mul (conormal_permBlock_isUnit v))) := matrixFlag_congr' hmul
  exact congrArg Module.Grassmannian.toSubmodule
    (hp.symm.trans (congrArg (fun P => P.step (d i)) e))

variable {ι : Type*} [Fintype ι]

/-- At a transverse meeting of partial cells, the sum of their codimensions is
bounded by the dimension of the ambient partial flag variety. -/
theorem partial_schubert_normal_codim_le (P : Set (Submodule K V)) (E : ι → CompleteFlag K n)
    (h : Function.Surjective (partialSchubertNormalMap P E)) :
    (∑ a, Module.finrank K (End ⧸ (chainStabilizer P ⊔ flagStabilizer (E a)))) ≤
      Module.finrank K (PartialFlagTangentQuotient P) := by
  let S (a : ι) := chainStabilizer P ⊔ flagStabilizer (E a)
  let : ∀ a, Module K (End ⧸ S a) := fun a => Submodule.Quotient.module (S a)
  let : ∀ a, Module.Finite K (End ⧸ S a) := fun a =>
    inferInstanceAs (Module.Finite K (End ⧸ (chainStabilizer P ⊔ flagStabilizer (E a))))
  let : ∀ a, Module.Free K (End ⧸ S a) := fun a => Module.Free.of_divisionRing K (End ⧸ S a)
  let : Module K ((a : ι) → End ⧸ S a) := Pi.module ι (fun a => End ⧸ S a) K
  have hrank := LinearMap.finrank_range_add_finrank_ker (K := K) («V» := End)
    (V₂ := (a : ι) → End ⧸ S a) (partialSchubertNormalMap P E)
  rw [LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_pi_fintype] at hrank
  have hdim := (chainStabilizer P).finrank_quotient_add_finrank
  change Module.finrank K (PartialFlagTangentQuotient P) +
    Module.finrank K (chainStabilizer P) = Module.finrank K End at hdim
  have hle : chainStabilizer P ≤ LinearMap.ker (partialSchubertNormalMap P E) := by
    intro A hA
    change partialSchubertNormalMap P E A = 0
    exact funext fun a => (Submodule.Quotient.mk_eq_zero (S a)).mpr
      ((le_sup_left : chainStabilizer P ≤ S a) hA)
  have hmono := Submodule.finrank_mono hle
  change (∑ a, Module.finrank K (End ⧸ (chainStabilizer P ⊔ flagStabilizer (E a)))) +
    Module.finrank K (LinearMap.ker (partialSchubertNormalMap P E)) = Module.finrank K End at hrank
  omega

private theorem retainedFlagSubspaces_congr {d : Fin s → Fin (n + 1)} {F G : CompleteFlag K n}
    (h : ∀ i, F.step (d i) = G.step (d i)) :
    retainedFlagSubspaces F d = retainedFlagSubspaces G d :=
  congrArg Set.range (funext h)

/-- An expected-dimension-zero partial intersection on the transverse open has
no rational points on a smaller projected Bruhat cell. -/
theorem partial_transverse_closure_mem_cells [IsAlgClosed K]
    (d : Fin s → Fin (n + 1)) (G : ι → Mat K) (hG : ∀ a, IsUnit (G a).det)
    (H : Mat K) (hH : IsUnit H.det) (w : ι → FinPermutation n)
    (hw : ∀ a, PartialSchubertMinimal d (w a))
    (hdim : (∑ a, (partialFlagDimension d - (w a).length)) = partialFlagDimension d)
    (ht : Function.Surjective (partialSchubertNormalMap
      (retainedFlagSubspaces (conormalFrameFlag H (unitOfDet _ hH)) d)
      (fun a => conormalFrameFlag (G a) (unitOfDet _ (hG a)))))
    (hmem : ∀ a, (FlagScheme.ofRingFlag K (matrixFlag H hH) ≫ completeToPartialFlag K d)
      (IsLocalRing.closedPoint K)
        ∈ (translatedPartialSchubertClosureIdeal d (G a) (hG a) (w a)).support) :
    ∀ a, InTranslatedPartialSchubertCell d (G a) H (hG a) hH (w a) := by
  classical
  let Q := FlagScheme.ofRingFlag K (matrixFlag H hH) ≫ completeToPartialFlag K d
  have hQ : Q ≫ partialFlagToSpec K d = 𝟙 _ := by
    simp only [Q, Category.assoc, completeToPartialFlag_toSpec, FlagScheme.ofRingFlag_toSpec,
      Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  choose v J hJ hle hcell hP using fun a =>
    exists_partialSchubert_cell_bruhat_below d (G a) (hG a) (w a) Q hQ (hmem a)
  let F := conormalFrameFlag H (unitOfDet _ hH)
  let E (a : ι) := conormalFrameFlag (G a) (unitOfDet _ (hG a))
  have hrel (a) :
    SchubertRelativePosition (v a) (conormalFrameFlag (J a) (unitOfDet _ (hJ a))) (E a) :=
    (schubert_relativePosition_iff_cell _ _ _ _ _).mpr (hcell a)
  have hret (a) (i : Fin s) : (conormalFrameFlag (J a) (unitOfDet _ (hJ a))).step (d i) =
      F.step (d i) := congrArg Module.Grassmannian.toSubmodule
    ((partial_ofRingFlag_eq_iff (R := K) d _ _).mp (hP a) i)
  choose z T hz hzmin hzrel hT using fun a => partial_sorted_relativePosition d (hrel a)
  have hsteps (a) (i) := (hT a i).trans (hret a i)
  have hS (a) := retainedFlagSubspaces_congr (hsteps a)
  have hzle (a) := FinPermutation.strongBruhat_trans (hz a) (hle a)
  have hrank (a) :
      Module.finrank K
        (End ⧸ (chainStabilizer (retainedFlagSubspaces F d) ⊔ flagStabilizer (E a))) +
        (z a).length = partialFlagDimension d := by
    have e := partial_normal_finrank_add_length d (hzmin a) (hzrel a)
    rwa [hS a] at e
  have hrank' (a) :
      Module.finrank K
        (End ⧸ (chainStabilizer (retainedFlagSubspaces F d) ⊔ flagStabilizer (E a))) =
        partialFlagDimension d - (z a).length := by have h := hrank a; omega
  have hbound := partial_schubert_normal_codim_le (retainedFlagSubspaces F d) E ht
  simp only [hrank', partial_flag_tangent_finrank] at hbound
  have hsub (a) : partialFlagDimension d - (w a).length ≤ partialFlagDimension d - (z a).length :=
    Nat.sub_le_sub_left (FinPermutation.length_le_of_strongBruhatLE (hzle a)) _
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hsub a)
  rw [hdim] at hsum
  have heq := (Finset.sum_eq_sum_iff_of_le (fun a (_ : a ∈ Finset.univ) => hsub a)).mp
    (hdim.trans (le_antisymm hbound hsum).symm)
  have hzw (a) : z a = w a := by
    apply FinPermutation.eq_of_strongBruhatLE_of_length_eq (hzle a)
    have he := heq a (Finset.mem_univ _)
    have hv := hrank a
    let hGa : IsUnit (G a) := unitOfDet _ (hG a)
    let Fw := conormalFrameFlag (G a * permBlock (w a))
      (hGa.mul (conormal_permBlock_isUnit (w a)))
    have hwr : SchubertRelativePosition (w a) Fw (E a) := ⟨G a, hGa, rfl, rfl⟩
    have hb := partial_normal_finrank_add_length d (hw a) hwr
    omega
  intro a
  obtain ⟨C, hC, hTC⟩ := exists_conormalFrameFlag (T a)
  have hu := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have he : SchubertRelativePosition (w a) (conormalFrameFlag C hC) (E a) := by
    rw [← hzw a, hTC]
    exact hzrel a
  obtain ⟨x, hx⟩ := (schubert_relativePosition_iff_cell (G a) C (hG a) hu (w a)).mp he
  refine ⟨x, fun i => ?_⟩
  have hbase := (hsteps a i).symm.trans (congrArg (fun F => F.step (d i)) hTC.symm)
  exact hbase.trans (congrArg (fun P => (P.step (d i)).toSubmodule) hx)

end Counting
