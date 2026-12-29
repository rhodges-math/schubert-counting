import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing

/-! # Affine projection by elimination of the generic fibre -/

namespace Counting

universe u v w

/-- If a polynomial locus admits no point with algebraically independent base coordinates,
its projection vanishes on a nonzero base polynomial. A prime ideal disjoint from the nonzero
base polynomials would otherwise supply a point over its fraction field. -/
theorem exists_polynomial_of_no_generic {K : Type u} [Field K]
    {ι : Type v} {κ : Type w} (I : Ideal (MvPolynomial (ι ⊕ κ) K))
    (h : ∀ (L : Type (max u v w)) [Field L] [Algebra K L]
        (x : ι → L) (y : κ → L), AlgebraicIndependent K x →
      (∀ p ∈ I, MvPolynomial.aeval (Sum.elim x y) p = 0) → False) :
    ∃ q : MvPolynomial ι K, q ≠ 0 ∧
      MvPolynomial.rename (Sum.inl : ι → ι ⊕ κ) q ∈ I := by
  classical
  by_contra hnone
  let r : MvPolynomial ι K →ₐ[K] MvPolynomial (ι ⊕ κ) K := MvPolynomial.rename Sum.inl
  let S : Submonoid (MvPolynomial (ι ⊕ κ) K) :=
    (nonZeroDivisors (MvPolynomial ι K)).map r.toRingHom
  have hd : Disjoint (I : Set (MvPolynomial (ι ⊕ κ) K)) (S : Set _) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hp ⟨q, hq, rfl⟩
    exact hnone ⟨q, mem_nonZeroDivisors_iff_ne_zero.mp hq, hp⟩
  obtain ⟨P, hP, hIP, hPd⟩ := I.exists_le_prime_disjoint S hd
  let : P.IsPrime := hP
  let Q := MvPolynomial (ι ⊕ κ) K ⧸ P
  let L := FractionRing Q
  let f : MvPolynomial (ι ⊕ κ) K →ₐ[K] L :=
    (IsScalarTower.toAlgHom K Q L).comp (Ideal.Quotient.mkₐ K P)
  let x (i : ι) := f (MvPolynomial.X (Sum.inl i))
  let y (j : κ) := f (MvPolynomial.X (Sum.inr j))
  have hfx : MvPolynomial.aeval x = f.comp r :=
    MvPolynomial.algHom_ext fun i => by simp [x, r]
  have hf : MvPolynomial.aeval (Sum.elim x y) = f :=
    MvPolynomial.algHom_ext fun j => by cases j <;> simp [x, y]
  have hfr (q : MvPolynomial ι K) (hq : f (r q) = 0) : q = 0 := by
    by_contra hne
    have hmk : Ideal.Quotient.mk P (r q) = 0 := (IsFractionRing.injective Q L) (by
      change f (r q) = (algebraMap Q L) 0
      rwa [map_zero])
    exact Set.disjoint_left.mp hPd (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
      ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hne, rfl⟩
  have hx : AlgebraicIndependent K x := by
    change Function.Injective (MvPolynomial.aeval x)
    rw [hfx]
    exact (injective_iff_map_eq_zero _).mpr hfr
  apply h L x y hx
  intro p hp
  rw [hf]
  have hmk : Ideal.Quotient.mk P p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIP hp)
  change algebraMap Q L (Ideal.Quotient.mk P p) = 0
  rw [hmk, map_zero]

end Counting
