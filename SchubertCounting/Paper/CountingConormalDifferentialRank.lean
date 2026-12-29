import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

/-! # Dimension of the derivations of a function field over a perfect field -/

namespace Counting

open scoped IntermediateField.algebraAdjoinAdjoin

/-- Over a perfect field the dimension of the derivations of a finitely generated
extension is its transcendence degree. The differentials of a separating transcendence
basis give the cotangent basis. -/
theorem finrank_derivation_eq_trdeg (K L : Type*) [Field K] [Field L] [Algebra K L]
    [PerfectField K] [Algebra.EssFiniteType K L] :
    Module.finrank L (Derivation K L L) = (Algebra.trdeg K L).toNat := by
  classical
  obtain ⟨s, hb, hs⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L
  let P := MvPolynomial s K
  let A := Algebra.adjoin K (s : Set L)
  let B := IntermediateField.adjoin K (s : Set L)
  have hsrange : Set.range ((↑) : s → L) = (s : Set L) := Subtype.range_coe
  let e : P ≃ₐ[K] A := hb.1.aevalEquiv.trans
    (Subalgebra.equivOfEq _ _ (congrArg (Algebra.adjoin K) hsrange))
  let f : P →ₐ[K] B :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin K (s : Set L))).comp
      e.toAlgHom
  let : Algebra P B := f.toAlgebra
  let : IsScalarTower K P B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let : IsFractionRing P B := IsFractionRing.of_ringEquiv_left e.toRingEquiv fun _ => rfl
  let : Algebra.FormallyEtale P B :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let : Algebra.IsSeparable B L := hs
  let : Algebra.FormallyEtale B L := Algebra.FormallyEtale.of_isSeparable B L
  let b₀ := ((KaehlerDifferential.mvPolynomialBasis K s).baseChange B).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K P B)
  let b₁ := (b₀.baseChange L).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B L)
  let b := b₁.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation K L)
  rw [Module.finrank_eq_card_basis b, ← hb.cardinalMk_eq_trdeg, Cardinal.mk_toNat_eq_card]

end Counting
