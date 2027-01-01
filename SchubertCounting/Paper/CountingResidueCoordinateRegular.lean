module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import SchubertCounting.Paper.CountingResidueLaurentFiber
public import Mathlib.Algebra.MonoidAlgebra.Ideal
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Ring.Associator

/-! # Regular sequences of powers of polynomial coordinates -/

@[expose] public section

namespace Counting

open MvPolynomial RingTheory.Sequence

variable {R : Type*} [CommRing R] {d : ℕ}

/-- Powers of distinct polynomial variables form a weakly regular sequence. Each
multiplication shifts the current coordinate and preserves restrictions imposed by earlier
coordinates. -/
theorem coordinate_powers_weaklyRegular (m : Fin d → ℕ) :
    IsWeaklyRegular (MvPolynomial (Fin d) R)
      (List.ofFn fun i => (X i : MvPolynomial (Fin d) R) ^ m i) := by
  classical
  let P := MvPolynomial (Fin d) R
  let g (i : Fin d) := Finsupp.single i (m i)
  let f (i : Fin d) : P := monomial (g i) 1
  have hf (i : Fin d) : f i = (X i : P) ^ m i := X_pow_eq_monomial.symm
  simp only [← hf]
  apply (isWeaklyRegular_iff_fin _ _).mpr
  intro i
  have hi : i.val < d := by simpa using i.isLt
  let l : Fin d := ⟨i.val, hi⟩
  let j (x : Fin i.val) : Fin d := ⟨x.val, x.isLt.trans hi⟩
  let S := Set.range (g ∘ j)
  let I := Ideal.span ((fun s => monomial s (1 : R)) '' S)
  have hTake : (List.ofFn f).take i.val = List.ofFn (f ∘ j) := by
    apply List.ext_getElem <;> simp [j, Nat.min_eq_left hi.le]
  have hI : Ideal.ofList ((List.ofFn f).take i.val) = I := by
    rw [hTake]
    change Ideal.span _ = Ideal.span _
    congr 1
    ext x
    change x ∈ List.ofFn (f ∘ j) ↔ x ∈ (fun s => monomial s (1 : R)) '' S
    rw [List.mem_ofFn']
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨g (j a), ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  have hBefore : Ideal.ofList ((List.ofFn f).take i.val) • (⊤ : Submodule P P) = I := by
    rw [hI, Ideal.smul_eq_mul, Ideal.mul_top]
  have hElem : (List.ofFn f).get i = f l := by simp [l]
  change IsSMulRegular (P ⧸ (Ideal.ofList ((List.ofFn f).take i.val) •
    (⊤ : Submodule P P))) ((List.ofFn f).get i)
  rw [hBefore, hElem]
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hP : f l * p ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_mul]
    exact hx)
  apply mem_ideal_span_monomial_image.mpr
  intro b hb
  have hSupp : b + g l ∈ (f l * p).support := by
    rw [mem_support_iff, mul_comm]
    change ((p * monomial (g l) 1 : MvPolynomial (Fin d) R)).coeff (b + g l) ≠ 0
    rw [coeff_mul_monomial, mul_one]
    exact mem_support_iff.mp hb
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := mem_ideal_span_monomial_image.mp hP _ hSupp
  change Finsupp.single (j a) (m (j a)) ≤ b + Finsupp.single l (m l) at ha
  have hne : l ≠ j a := fun h => (Nat.ne_of_lt a.isLt) (congrArg Fin.val h).symm
  rw [Finsupp.single_le_iff, add_apply, Finsupp.single_eq_of_ne hne.symm, add_zero] at ha
  exact ⟨g (j a), ⟨a, rfl⟩, Finsupp.single_le_iff.mpr ha⟩

private noncomputable def coordinateTranslation (t : Fin d → R) :
    MvPolynomial (Fin d) R ≃ₐ[R] MvPolynomial (Fin d) R := by
  let P := MvPolynomial (Fin d) R
  let f : P →ₐ[R] P := aeval fun i => X i - C (t i)
  let g : P →ₐ[R] P := aeval fun i => X i + C (t i)
  have fX (i : Fin d) : f (X i) = X i - C (t i) := aeval_X _ _
  have gX (i : Fin d) : g (X i) = X i + C (t i) := aeval_X _ _
  have fC (r : R) : f (C r) = C r := f.commutes r
  have gC (r : R) : g (C r) = C r := g.commutes r
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply, gX, map_add, fX, fC, sub_add_cancel]
  · apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply, fX, map_sub, gX, gC, add_sub_cancel_right]

/-- Translating the variables to any fixed point preserves regularity of powers of
the coordinate differences. -/
theorem coordinate_diff_powers_weaklyRegular (t : Fin d → R) (m : Fin d → ℕ) :
    IsWeaklyRegular (MvPolynomial (Fin d) R)
      (List.ofFn fun i => (X i - C (t i) : MvPolynomial (Fin d) R) ^ m i) := by
  let e := coordinateTranslation t
  have h := (isWeaklyRegular_ringEquiv_iff e.toRingEquiv _).mp
    (coordinate_powers_weaklyRegular (R := R) m)
  have he (i : Fin d) : e.toRingEquiv (X i) = X i - C (t i) := aeval_X _ _
  rw [List.map_ofFn] at h
  convert h using 2
  funext i
  change (X i - C (t i)) ^ m i = e.toRingEquiv ((X i : MvPolynomial (Fin d) R) ^ m i)
  rw [map_pow, he]

end Counting
