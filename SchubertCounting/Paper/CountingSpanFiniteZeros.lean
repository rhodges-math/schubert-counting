import Mathlib.RingTheory.Nullstellensatz

/-! # Descent of zeros of a finite polynomial system -/

namespace Counting

open MvPolynomial Set

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed K] [Finite σ]

/-- If an affine zero locus over an algebraically closed field is finite, every zero in a
field extension comes from one of its points over the base field. -/
theorem finite_zeroLocus_descend (I : Ideal (MvPolynomial σ K))
    (hfinite : (zeroLocus K I).Finite) {x : σ → E} (hx : x ∈ zeroLocus E I) :
    ∃ y ∈ zeroLocus K I, ∀ i, algebraMap K E (y i) = x i := by
  classical
  have hr (i : σ) : ∃ a : K, algebraMap K E a = x i := by
    let P : MvPolynomial σ K := ∏ y ∈ hfinite.toFinset, (X i - C (y i))
    have hP : P ∈ vanishingIdeal K (zeroLocus K I) := by
      rw [mem_vanishingIdeal_iff]
      intro y hy
      simp only [P, map_prod, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self_apply]
      exact Finset.prod_eq_zero_iff.mpr ⟨y, hfinite.mem_toFinset.mpr hy, sub_self _⟩
    have hPr : P ∈ I.radical := by
      rwa [vanishingIdeal_zeroLocus_eq_radical (K := K)] at hP
    have he : aeval x P = 0 :=
      (mem_vanishingIdeal_iff.mp (radical_le_vanishingIdeal_zeroLocus (K := E) I hPr)) x hx
    simp only [P, map_prod, map_sub, aeval_X, aeval_C] at he
    obtain ⟨y, -, hy⟩ := Finset.prod_eq_zero_iff.mp he
    exact ⟨y i, (sub_eq_zero.mp hy).symm⟩
  choose y hy using hr
  refine ⟨y, ?_, hy⟩
  intro P hP
  apply (algebraMap K E).injective
  rw [map_zero, aeval_def, eval₂_comp_left]
  have he : (algebraMap K E).comp (algebraMap K K) = algebraMap K E := by ext; simp
  rw [he, show algebraMap K E ∘ y = x from funext hy]
  exact hx P hP

end Counting
