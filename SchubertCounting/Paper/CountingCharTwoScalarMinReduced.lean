module

public import SchubertCounting.Paper.CountingCharTwoScalarMinGraph
public import SchubertCounting.Paper.CountingCharTwoScalarTest
public import SchubertCounting.Paper.CountingGaussTransferCommFraction
public import Mathlib.Algebra.Field.ZMod

/-! # Reading the reduced scalar test in a valued rational function field -/

@[expose] public section

namespace Counting

open MvPolynomial Finset GaussSeries
open WithTop.LinearOrderedAddCommGroup

variable {F σ : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

private theorem scalarPoly_map_primeReduce (f : MvPolynomial σ ℤ) :
    f.map (Int.castRingHom F) = (primeReduce p f).map (ZMod.castHom (dvd_refl p) F) := by
  have h : (ZMod.castHom (dvd_refl p) F).comp (Int.castRingHom (ZMod p)) = Int.castRingHom F :=
    Subsingleton.elim _ _
  rw [primeReduce, MvPolynomial.map_map, h]

private theorem scalarPoly_ne_zero_iff (f : MvPolynomial σ ℤ) :
    f.map (Int.castRingHom F) ≠ 0 ↔ primeReduce p f ≠ 0 := by
  rw [scalarPoly_map_primeReduce p]
  exact map_ne_zero_iff _ (MvPolynomial.map_injective _ (RingHom.injective _))

/-- The trivial Gauss value of the reduced polynomial is the least of the
weights of the monomials that survive reduction. -/
theorem weightedGauss_primeReduce (c : (σ →₀ ℕ) →+ ℝ) (f : MvPolynomial σ ℤ) :
    weightedGauss (zeroConstantValuation (K := F)) c (f.map (Int.castRingHom F)) =
      (primeReduce p f).support.inf (fun m => (c m : WithTop ℝ)) := by
  classical
  rw [weightedGauss, scalarPoly_map_primeReduce p,
    support_map_of_injective _ (RingHom.injective _)]
  refine Finset.inf_congr rfl fun m hm => ?_
  have he : (ZMod.castHom (dvd_refl p) F) ((primeReduce p f).coeff m) ≠ 0 :=
    (map_ne_zero _).mpr (mem_support_iff.mp hm)
  rw [weightedTerm, coeff_map, zeroConstantValuation_of_ne he, zero_add]

/-- If the reduction modulo `p` of an integral polynomial is nonzero, its weighted Gauss value
over the prime field is the least weight of a monomial of the reduction. -/
theorem weightedGauss_primeReduce_ne (c : (σ →₀ ℕ) →+ ℝ) (f : MvPolynomial σ ℤ)
    (hf : primeReduce p f ≠ 0) :
    weightedGauss (zeroConstantValuation (K := F)) c (f.map (Int.castRingHom F)) =
      ↑((primeReduce p f).support.inf' (support_nonempty.mpr hf) c) := by
  rw [weightedGauss_primeReduce p]
  have h := support_nonempty.mpr hf
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_inf' h c
  exact le_antisymm ((Finset.inf_le hm).trans (WithTop.coe_le_coe.mpr he.ge))
    (Finset.le_inf fun i hi => WithTop.coe_le_coe.mpr (Finset.inf'_le c hi))

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z))

local notation "V" => ScalarGraphVar a a' z
local notation "RF" => FractionRing (MvPolynomial (ScalarGraphVar a a' z) F)

/-- The scalar graph criterion at the original parameter costs is unchanged
by passing from the prime field to the coefficient field of a cyclic split. -/
theorem scalarMinGraphTest_iff_reduced
    (W : Fin (numParams a a' z) → ℝ) (T : AllowedPos z → ℝ) (ω : LowerPos n → ℝ) :
    let c := gaussCosts (Sum.elim W T)
    let ν := weightedGaussFrac zeroConstantValuation c
    let φ := scalarIntegralGraphMap (F := F) a a' z
    ScalarMinGraphTest ν ((scalarGraphInc a a' z).map φ) (anchorRows z L) T ω ↔
      reducedGraphTest p c (scalarGraphNum a a' z L) (scalarGraphDen a a' z L) ω := by
  classical
  let c := gaussCosts (Sum.elim W T)
  let ν : AddValuation RF (WithTop ℝ) := weightedGaussFrac zeroConstantValuation c
  let φ := scalarIntegralGraphMap (F := F) a a' z
  let D := scalarGraphDen a a' z L
  let N := scalarGraphNum a a' z L
  have hNZ (f : MvPolynomial V ℤ) : φ f ≠ 0 ↔ primeReduce p f ≠ 0 := by
    change (algebraMap (MvPolynomial V F) RF (f.map (Int.castRingHom F))) ≠ 0 ↔ _
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).trans (scalarPoly_ne_zero_iff p f)
  have hVal (f : MvPolynomial V ℤ) (hf : primeReduce p f ≠ 0) :
      ν (φ f) = ↑((primeReduce p f).support.inf' (support_nonempty.mpr hf) c) := by
    change weightedGaussFrac zeroConstantValuation c (algebraMap (MvPolynomial V F) RF
      (f.map (Int.castRingHom F))) = _
    rw [weightedGaussFrac_algebraMap, weightedGauss_primeReduce_ne p c f hf]
  apply (scalarMinGraphTest_iff_cramer a a' z L zeroConstantValuation W T ω).trans
  constructor
  · rintro ⟨hd, hv⟩
    have hd' : primeReduce p D ≠ 0 := (hNZ D).mp hd
    have hn' (e : LowerPos n) : primeReduce p (N e) ≠ 0 := by
      apply (hNZ _).mp
      intro hz
      have he := hv e
      change ν (φ (N e) / φ D) = ↑(ω e) at he
      rw [hz, zero_div, ν.map_zero] at he
      exact WithTop.top_ne_coe he
    refine ⟨hd', hn', fun e => ?_⟩
    have he := hv e
    change ν (φ (N e) / φ D) = ↑(ω e) at he
    rwa [ν.map_div, hVal (N e) (hn' e), hVal D hd', ← WithTop.LinearOrderedAddCommGroup.coe_sub,
      WithTop.coe_inj] at he
  · rintro ⟨hd, hn, hv⟩
    refine ⟨(hNZ D).mpr hd, fun e => ?_⟩
    change ν (φ (N e) / φ D) = ↑(ω e)
    rw [ν.map_div, hVal (N e) (hn e), hVal D hd, ← WithTop.LinearOrderedAddCommGroup.coe_sub,
      WithTop.coe_inj]
    exact hv e

end Counting
