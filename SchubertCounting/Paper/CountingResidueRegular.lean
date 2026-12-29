import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Regular.RegularSequence

/-! # Freeness from a regular sequence in the special fiber -/

namespace Counting

open IsLocalRing RingTheory.Sequence TensorProduct

variable {A S : Type*} [CommRing A] [CommRing S]

/-- A regular sequence after reduction generates an ideal whose intersection with the
reduction kernel is the product with the kernel. -/
theorem ofList_inf_ker_eq_mul_of_regular (φ : A →+* S) (hs : Function.Surjective φ)
    (f : List A) (hf : IsWeaklyRegular S (f.map φ)) :
    Ideal.ofList f ⊓ RingHom.ker φ = Ideal.ofList f * RingHom.ker φ := by
  refine le_antisymm ?_ Ideal.mul_le_inf
  induction f using List.reverseRecOn with
  | nil => simp
  | append_singleton f a ih =>
    let I := Ideal.ofList f
    let J := I.map φ
    let N := RingHom.ker φ
    have hSeq : IsWeaklyRegular S (f.map φ ++ [φ a]) := by simpa using hf
    obtain ⟨hf', hlast⟩ := (isWeaklyRegular_append_iff S _ _).mp hSeq
    have hreg := (isWeaklyRegular_singleton_iff _ _).mp hlast
    have hJ : (Ideal.ofList (f.map φ) • (⊤ : Submodule S S)) = J := by
      rw [← Ideal.map_ofList, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [hJ] at hreg
    simp only [Ideal.ofList_append, Ideal.ofList_singleton]
    change (I ⊔ Ideal.span {a}) ⊓ N ≤ (I ⊔ Ideal.span {a}) * N
    intro x hx
    obtain ⟨y, hy, z, hz, hxy⟩ := Submodule.mem_sup.mp (show x ∈ I ⊔ Ideal.span {a} from hx.1)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hzK : φ y + φ b * φ a = 0 := by
      rw [← map_mul, ← map_add, hxy]
      exact hx.2
    have hProd : φ a * φ b ∈ J := by
      rw [mul_comm, eq_neg_of_add_eq_zero_right hzK]
      exact J.neg_mem (Ideal.mem_map_of_mem _ hy)
    have hbQ : Ideal.Quotient.mk J (φ b) = 0 := by
      apply hreg
      change φ a • Ideal.Quotient.mk J (φ b) = φ a • (0 : S ⧸ J)
      rw [smul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hProd
    have hbI : b ∈ I ⊔ N := by
      rw [← Ideal.comap_map_of_surjective' φ hs]
      change φ b ∈ J
      exact Ideal.Quotient.eq_zero_iff_mem.mp hbQ
    obtain ⟨b₀, hb₀, b₁, hb₁, rfl⟩ := Submodule.mem_sup.mp hbI
    have hright : b₁ * a ∈ (I ⊔ Ideal.span {a}) * N := by
      rw [mul_comm b₁ a]
      have ha : a ∈ I ⊔ Ideal.span {a} := Submodule.mem_sup_right (Ideal.subset_span (by simp))
      exact Ideal.mul_mem_mul ha hb₁
    have hyb : y + b₀ * a ∈ I ⊓ N := by
      refine ⟨I.add_mem hy (I.mul_mem_right a hb₀), ?_⟩
      have he : y + b₀ * a = x - b₁ * a := by rw [← hxy]; ring
      rw [he]
      exact N.sub_mem hx.2 (N.mul_mem_right _ hb₁)
    rw [← hxy, add_mul, ← add_assoc]
    exact Ideal.add_mem _ (Ideal.mul_mono_left le_sup_left (ih hf' hyb)) hright

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- A finitely presented quotient of a flat module is free if its kernel still embeds
after base change to the residue field. -/
theorem quotient_free_of_residue_intersection [Module.Flat R M] (I : Submodule R M)
    [Module.FinitePresentation R (M ⧸ I)]
    (h : ∀ x : I, (x : M) ∈ maximalIdeal R • (⊤ : Submodule R M) →
      x ∈ maximalIdeal R • (⊤ : Submodule R I)) :
    Module.Free R (M ⧸ I) := by
  apply Module.free_of_maximalIdeal_rTensor_injective
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  apply lTensor_injective_of_exact_of_exact_of_rTensor_injective
    (LinearMap.exact_subtype_mkQ I) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ (maximalIdeal R)) (Submodule.mkQ_surjective _)
  · rw [← LinearMap.lTensor_inj_iff_rTensor_inj, injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective R I (R ⧸ maximalIdeal R)
      Ideal.Quotient.mk_surjective t
    have hx : (x : M) ∈ maximalIdeal R • (⊤ : Submodule R M) := by
      rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker]
      exact ht
    have hx' := h x hx
    rwa [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker] at hx'
  · exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective

variable [Algebra R A]

/-- If the residual equations are a regular sequence, a finitely presented quotient of a
flat algebra is free over the local base ring. -/
theorem regular_residue_quotient_free [Module.Flat R A] (f : List A)
    [Module.FinitePresentation R (A ⧸ Ideal.ofList f)]
    (hf : IsWeaklyRegular (A ⧸ (maximalIdeal R).map (algebraMap R A))
      (f.map (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R A))))) :
    Module.Free R (A ⧸ Ideal.ofList f) := by
  let I := Ideal.ofList f
  let N := (maximalIdeal R).map (algebraMap R A)
  let J := I.restrictScalars R
  let e := Submodule.Quotient.restrictScalarsEquiv R (I : Submodule A A)
  let _ := Module.FinitePresentation.of_equiv e.symm
  apply Module.Free.of_equiv' _ e
  apply quotient_free_of_residue_intersection
  intro x hx
  rw [Ideal.smul_top_eq_map] at hx
  have he := ofList_inf_ker_eq_mul_of_regular (Ideal.Quotient.mk N)
    Ideal.Quotient.mk_surjective f hf
  rw [Ideal.mk_ker, mul_comm, ← Ideal.smul_eq_mul] at he
  have hprod : (x : A) ∈ N • I := he ▸ ⟨x.property, hx⟩
  have hr : (x : A) ∈ (maximalIdeal R) • J := by
    rw [← Ideal.smul_restrictScalars]
    exact hprod
  rw [← Submodule.range_subtype (p := J), ← Submodule.map_top, ← Submodule.map_smul''] at hr
  obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hr
  rwa [show y = x from Subtype.ext heq] at hy

end Counting
