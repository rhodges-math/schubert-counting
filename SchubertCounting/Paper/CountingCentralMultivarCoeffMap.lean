module

public import SchubertCounting.Paper.CountingCentralMultivarGauss
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! # Gauss values are preserved by injective coefficient maps -/

@[expose] public section

namespace Counting.CentralMultivar

open GaussSeries

noncomputable section

variable {D K ι : Type*} [DivisionRing D] [DivisionRing K] [Fintype ι]

local notation "E" => (ι →₀ ℕ)

/-- Extend an embedding of coefficient division rings while fixing all central variables. -/
def mapCoeffs (φ : D →+* K) : Frac D ι →+* Frac K ι := by
  let f : Polys D ι →+* Frac K ι := ofPoly.comp (AddMonoidAlgebra.mapRingHom E φ)
  have hf : Function.Injective f :=
    ofPoly_injective.comp (AddMonoidAlgebra.map_injective φ.toAddMonoidHom φ.injective)
  exact lift f fun _ hp => isUnit_iff_ne_zero.2 ((map_ne_zero_iff f hf).2 hp)

/-- The extended map acts on polynomials by mapping their coefficients. -/
@[simp] theorem mapCoeffs_ofPoly (φ : D →+* K) (p : Polys D ι) :
    mapCoeffs φ (ofPoly p) = ofPoly (AddMonoidAlgebra.mapRingHom E φ p) :=
  lift_ofPoly _ _ _

omit [Fintype ι] in
private theorem mapCoeffs_support (φ : D →+* K) (p : Polys D ι) :
    (AddMonoidAlgebra.mapRingHom E φ p).coeff.support = p.coeff.support := by
  ext e
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mapRingHom,
    map_ne_zero_iff φ φ.injective]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [LinearOrder ι] [WellFoundedLT ι]

/-- With trivial coefficient valuation, injective coefficient-field changes preserve
the Gauss value at arbitrary primary costs. -/
theorem fractionGaussValue_mapCoeffs (φ : D →+* K) (w : E →+ Γ) (x : Frac D ι) :
    fractionGaussValue w (mapCoeffs φ x) = fractionGaussValue w x := by
  obtain ⟨p, q, hq, hx⟩ := exists_clear_left x
  by_cases hp : p = 0
  · have hx0 : x = 0 := by
      rw [hp, map_zero] at hx
      exact (mul_eq_zero.mp hx).resolve_left ((map_ne_zero_iff ofPoly ofPoly_injective).2 hq)
    simp [hx0]
  · have hpn : p.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (fun h => hp (AddMonoidAlgebra.ext h))
    have hqn : q.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (fun h => hq (AddMonoidAlgebra.ext h))
    obtain ⟨a, ha, haMin, _⟩ := exists_gauss_minimum p.coeff.support hpn w
    obtain ⟨b, hb, hbMin, _⟩ := exists_gauss_minimum q.coeff.support hqn w
    let p' := AddMonoidAlgebra.mapRingHom E φ p
    let q' := AddMonoidAlgebra.mapRingHom E φ q
    have hP : p'.coeff.support = p.coeff.support := mapCoeffs_support φ p
    have hQ : q'.coeff.support = q.coeff.support := mapCoeffs_support φ q
    have hy : ofPoly q' * mapCoeffs φ x = ofPoly p' := by
      have h := congrArg (mapCoeffs φ) hx
      rw [map_mul, mapCoeffs_ofPoly, mapCoeffs_ofPoly] at h
      exact h
    exact (fractionGaussValue_clear w p' q' hy (hP.symm ▸ ha) (hQ.symm ▸ hb)
      (fun e he => haMin e (hP ▸ he)) (fun e he => hbMin e (hQ ▸ he))).trans
      (fractionGaussValue_clear w p q hx ha hb haMin hbMin).symm

end

end Counting.CentralMultivar
