module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import SchubertCounting.Paper.CountingTorusBinomialLength
public import SchubertCounting.Paper.CountingValueLatticeQuotient

/-! # Characters and the torsor of simple residue lifts -/

@[expose] public section

namespace Counting.Label

open Matrix TorusEquations

variable {n d : ℕ} {L : Label n d} {k : Type*} [Field k]

/-- Characters of the exponent quotient. -/
abbrev ExponentCharacters (L : Label n d) (k : Type*) [Field k] :=
  AddChar ((Fin d → ℤ) ⧸ exponentRelations L) kˣ

/-- The torus of tuples satisfying the homogeneous residue equations. -/
noncomputable abbrev ExponentKernel (L : Label n d) (k : Type*) [Field k] :=
  (monomialHom (M := kˣ) L.exponentMatrix).ker

/-- A character's values on the coordinate classes. -/
noncomputable def characterParameters (χ : ExponentCharacters L k) : Fin d → kˣ :=
  fun i => χ (QuotientAddGroup.mk (Pi.single i 1))

private theorem character_eval (χ : ExponentCharacters L k) (x : Fin d → ℤ) :
    χ (QuotientAddGroup.mk x) = torusExponentChar (characterParameters χ) (.ofAdd x) := by
  let f := χ.compAddMonoidHom (QuotientAddGroup.mk' (exponentRelations L))
  have hx : x = ∑ j, x j • Pi.single j (1 : ℤ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  change f x = ∏ j, characterParameters χ j ^ x j
  calc
    f x = f (∑ j, x j • Pi.single j 1) := congrArg f hx
    _ = ∏ j, f (x j • Pi.single j 1) :=
      congrArg Additive.toMul (map_sum f.toAddMonoidHom _ _)
    _ = _ := by
      simp only [AddChar.map_zsmul_eq_zpow]
      rfl

/-- The additive character of the integer exponent group defined by a torus point. -/
noncomputable def torusAddChar (x : Fin d → kˣ) : AddChar (Fin d → ℤ) kˣ :=
  AddChar.toMonoidHomEquiv.symm (torusExponentChar x)

/-- The character of a point of the exponent kernel is trivial on the exponent relations. -/
theorem torusAddChar_eq_one (x : ExponentKernel L k) :
    exponentRelations L ≤ (torusAddChar x.val).toAddMonoidHom.ker := by
  change (LinearMap.range L.exponentMatrix.vecMulLinear).toAddSubgroup ≤ _
  rw [range_vecMulLinear, Submodule.span_int_eq_addSubgroupClosure]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  change monomialMap L.exponentMatrix x.val i = (1 : kˣ)
  exact congrFun (MonoidHom.mem_ker.mp x.property) i

/-- Evaluating on the coordinate classes identifies the character group with the homogeneous
monomial equations, with their pointwise multiplication. -/
noncomputable def exponentCharacterEquiv (L : Label n d) (k : Type*) [Field k] :
    ExponentCharacters L k ≃* ExponentKernel L k where
  toFun χ := ⟨characterParameters χ, by
    apply MonoidHom.mem_ker.mpr
    funext i
    have hi : L.exponentMatrix.row i ∈ exponentRelations L := by
      change L.exponentMatrix.row i ∈
        (LinearMap.range L.exponentMatrix.vecMulLinear).toAddSubgroup
      rw [range_vecMulLinear]
      exact Submodule.subset_span (Set.mem_range_self i)
    have he := character_eval χ (L.exponentMatrix.row i)
    rw [(QuotientAddGroup.eq_zero_iff _).mpr hi, AddChar.map_zero_eq_one] at he
    exact he.symm⟩
  invFun x := AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift _ (torusAddChar x.val).toAddMonoidHom (torusAddChar_eq_one x))
  left_inv χ := by
    apply DFunLike.ext
    intro x
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (character_eval χ v).symm
  right_inv x := by
    apply Subtype.ext
    funext i
    change (∏ j, x.val j ^ (Pi.single i 1 : Fin d → ℤ) j) = x.val i
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  map_mul' ψ χ := by
    apply Subtype.ext
    funext i
    rfl

section Torsor

variable {Ω : Type*}

/-- A bijection from the solutions to the normalized residues transports the regular
character action to the solutions. -/
@[instance_reducible]
noncomputable def exponentCharacterAction (e : Ω ≃ ExponentKernel L k) :
    MulAction (ExponentCharacters L k) Ω where
  smul χ q := e.symm (exponentCharacterEquiv L k χ * e q)
  one_smul q := by
    change e.symm (exponentCharacterEquiv L k 1 * e q) = q
    rw [map_one, one_mul, e.symm_apply_apply]
  mul_smul ψ χ q := by
    change e.symm (exponentCharacterEquiv L k (ψ * χ) * e q) =
      e.symm (exponentCharacterEquiv L k ψ * e (e.symm (exponentCharacterEquiv L k χ * e q)))
    rw [(exponentCharacterEquiv L k).map_mul, e.apply_symm_apply, mul_assoc]

/-- Every orbit map of the transported action is bijective. -/
theorem exponentCharacter_orbit_bijective (e : Ω ≃ ExponentKernel L k) (q : Ω) :
    Function.Bijective (fun χ => (exponentCharacterAction e).smul χ q) :=
  e.symm.bijective.comp ((Equiv.mulRight (e q)).bijective.comp
    (exponentCharacterEquiv L k).bijective)

/-- The transported action realizes the prescribed coordinate ratios. -/
theorem exponentCharacterAction_ratio (e : Ω ≃ ExponentKernel L k)
    (base : Ω) (ratio : Ω → Ω → Fin d → kˣ)
    (hre : ∀ r, (e r : Fin d → kˣ) = ratio base r)
    (hmul : ∀ q r, ratio base q * ratio q r = ratio base r)
    (χ : ExponentCharacters L k) (q : Ω) :
    ratio q ((exponentCharacterAction e).smul χ q) = characterParameters χ := by
  let r := (exponentCharacterAction e).smul χ q
  have he : e r = exponentCharacterEquiv L k χ * e q := e.apply_symm_apply _
  have h : ratio base r = ratio base q * characterParameters χ := by
    rw [← hre r, he, ← hre q]
    exact mul_comm _ _
  exact mul_left_cancel ((hmul q r).trans h)

end Torsor
end Counting.Label
