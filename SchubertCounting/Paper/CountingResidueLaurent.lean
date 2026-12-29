import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # Laurent coordinate rings as polynomial open charts -/

namespace Counting

open AddMonoidAlgebra MvPolynomial

variable {ι : Type*}

/-- Take an ordinary exponent vector as a Laurent exponent vector. -/
def ordinaryLaurentExponent : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun m i := m i
  map_zero' := rfl
  map_add' a b := by ext i; simp

private theorem ordinaryLaurentExponent_injective :
    Function.Injective (ordinaryLaurentExponent (ι := ι)) := by
  intro a b h
  ext i
  have h' : (a i : ℤ) = (b i : ℤ) := congrFun h i
  exact_mod_cast h'

variable (R : Type*) [CommRing R]

/-- The inclusion of the polynomial algebra into the Laurent coordinate algebra. -/
noncomputable def polynomialToLaurent : MvPolynomial ι R →ₐ[R] AddMonoidAlgebra R (ι → ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom R R ordinaryLaurentExponent

/-- A polynomial monomial becomes the Laurent monomial with the same exponents. -/
theorem polynomialToLaurent_monomial (m : ι →₀ ℕ) (c : R) :
    polynomialToLaurent R (monomial m c) = single (ordinaryLaurentExponent m) c :=
  AddMonoidAlgebra.mapDomain_single

/-- Polynomial inclusion in the Laurent algebra is injective. -/
theorem polynomialToLaurent_injective : Function.Injective (polynomialToLaurent R (ι := ι)) :=
  AddMonoidAlgebra.mapDomain_injective ordinaryLaurentExponent_injective

variable [Fintype ι]

/-- The product of the coordinate variables becomes the all-ones Laurent monomial. -/
theorem polynomialToLaurent_variableProduct :
    polynomialToLaurent R (∏ i : ι, (X i : MvPolynomial ι R)) =
      single (1 : ι → ℤ) (1 : R) := by
  classical
  rw [map_prod]
  simp only [X, polynomialToLaurent_monomial, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  congr 1
  ext j
  simp [ordinaryLaurentExponent, Finset.sum_apply, Finsupp.single_apply, eq_comm]

/-- The Laurent coordinate algebra is obtained from the polynomial algebra by inverting
the product of the coordinates. -/
theorem polynomialToLaurent_isLocalization :
    let _ := (polynomialToLaurent R (ι := ι)).toRingHom.toAlgebra
    IsLocalization.Away (∏ i : ι, (X i : MvPolynomial ι R)) (AddMonoidAlgebra R (ι → ℤ)) := by
  classical
  let P := MvPolynomial ι R
  let L := AddMonoidAlgebra R (ι → ℤ)
  let F := polynomialToLaurent R (ι := ι)
  let _ : Algebra P L := F.toRingHom.toAlgebra
  let u : P := ∏ i, X i
  have hu : F u = single (1 : ι → ℤ) (1 : R) := polynomialToLaurent_variableProduct R
  apply IsLocalization.Away.mk u
  · change IsUnit (F u)
    rw [hu]
    refine ⟨⟨single 1 1, single (-1) 1, ?_, ?_⟩, rfl⟩ <;>
      simp [AddMonoidAlgebra.one_def]
  · intro x
    let s := x.coeff.support
    let n := s.sup fun a => Finset.univ.sup fun i => (-a i).toNat
    let shift : ι → ℤ := fun _ => n
    let m (a : ι → ℤ) : ι →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun i => (a i + n).toNat
    have hm (a : ι → ℤ) (ha : a ∈ s) : ordinaryLaurentExponent (m a) = a + shift := by
      ext i
      have hi : (-a i).toNat ≤ n :=
        (Finset.le_sup (s := Finset.univ) (f := fun j => (-a j).toNat)
          (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun b : ι → ℤ => Finset.univ.sup fun j => (-b j).toNat) ha)
      have hNonneg : 0 ≤ a i + n := by omega
      simp [ordinaryLaurentExponent, m, shift, Int.toNat_of_nonneg hNonneg]
    have huPow : F u ^ n = single shift 1 := by
      rw [hu, AddMonoidAlgebra.single_pow, one_pow]
      congr 1
      ext i
      simp [shift]
    have hx : ∑ a ∈ s, single a (x.coeff a) = x := AddMonoidAlgebra.sum_coeff_single x
    refine ⟨n, ∑ a ∈ s, monomial (m a) (x.coeff a), ?_⟩
    change x * F u ^ n = F _
    rw [huPow, map_sum]
    conv_lhs => rw [← hx, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [single_mul_single, mul_one, polynomialToLaurent_monomial, hm a ha]
  · intro p q h
    have e : F p = F q := h
    exact ⟨0, by simp [polynomialToLaurent_injective R e]⟩

/-- Laurent coordinate algebras in finitely many variables are finitely presented. -/
theorem laurent_finitePresentation :
    Algebra.FinitePresentation R (AddMonoidAlgebra R (ι → ℤ)) := by
  let F := polynomialToLaurent R (ι := ι)
  let _ : Algebra (MvPolynomial ι R) (AddMonoidAlgebra R (ι → ℤ)) := F.toRingHom.toAlgebra
  let _ : IsScalarTower R (MvPolynomial ι R) (AddMonoidAlgebra R (ι → ℤ)) :=
    IsScalarTower.of_algebraMap_eq (fun r => (F.commutes r).symm)
  let _ : IsLocalization.Away (∏ i : ι, (X i : MvPolynomial ι R))
      (AddMonoidAlgebra R (ι → ℤ)) := polynomialToLaurent_isLocalization R
  exact Algebra.FinitePresentation.of_isLocalizationAway (∏ i : ι, (X i : MvPolynomial ι R))

/-- The multiplicative exponent-group presentation also gives a finitely presented
Laurent coordinate algebra. -/
theorem multiplicativeLaurent_finitePresentation :
    Algebra.FinitePresentation R (MonoidAlgebra R (Multiplicative (ι → ℤ))) :=
  (laurent_finitePresentation R).equiv (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R _)

end Counting
