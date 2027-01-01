module

public import SchubertCounting.Paper.CountingGenRealExtension
public import SchubertCounting.Paper.CountingSquareTestDeform

/-! # The division algebra of Proposition 5.31 under changes of the constants

For a field `k`, `realAlg k m T` is the division algebra `D = cycText k m T ⊆ Mat_h(K(T))` of
Proposition 5.31, `h = m + 1`. This module provides what §7.3 asks of `𝔅 = D`.

* `realConst`: the constants `k → D`, central (`realConst_commute`).
* `realMap`: for a homomorphism `k → k'` (an algebra `k'` over `k`), the map `D_k → D_{k'}` applying
  `k → k'` to the coefficients of every entry; `realMap_comp`, `realMap_realConst`.
* `realAlg_center_finite`: `D` is finite dimensional over its center.
* `realMap_basis_bijective`: **Proposition 5.31(iii)**. For a finite extension `k'/k` with basis
  `b`, every element of `D_{k'}` is uniquely `∑_j realMap(v_j) b_j` with `v_j ∈ D_k`, since
  `D_k ⊗_k k' ≅ D_{k'}` (`extension_text_equiv`).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix CyclicText GenReal TensorProduct

noncomputable section

/-- A division ring finite dimensional over its center, the standing hypothesis of §7.3 on `𝔅`. -/
abbrev CenterFinite (E : Type) [DivisionRing E] : Prop := FiniteDimensional (Subring.center E) E

/-- A division ring spanned over its center by finitely many elements is finite dimensional over
its center. -/
theorem centerFinite_of_span {E : Type} [DivisionRing E] {ι : Type} [Fintype ι] (β : ι → E)
    (hβ : ∀ x : E, ∃ c : ι → Subring.center E, x = ∑ i, (c i : E) * β i) : CenterFinite E := by
  classical
  refine ⟨⟨Finset.univ.image β, eq_top_iff.mpr fun x _ => ?_⟩⟩
  obtain ⟨c, rfl⟩ := hβ x
  refine Submodule.sum_mem _ fun i _ => ?_
  have he : (c i : E) * β i = c i • β i := rfl
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

section Const

variable (k : Type) [Field k] (m : ℕ) (T : Type)

/-- The constants `k → D`, `c ↦ c Id_h`. -/
def realConst : k →+* realAlg k m T := (realCentral k m T).comp (kFixed k m T)

/-- The constant `c` is the scalar matrix `c Id_h`. -/
theorem realIota_realConst (c : k) : realIota k m T (realConst k m T c) =
    Matrix.scalar (Fin (m + 1)) (algebraMap k (CycField k m T) c) := by
  rw [realConst, RingHom.comp_apply, realIota_central, algebraMap_eq_diagonal, Matrix.scalar_apply]
  rfl

/-- The constants are central in `D`. -/
theorem realConst_commute (c : k) (x : realAlg k m T) :
    realConst k m T c * x = x * realConst k m T c :=
  realCentral_commute k m T _ x

/-- `D` as an algebra over its constants `k`. -/
abbrev realConstAlgebra : Algebra k (realAlg k m T) :=
  (realConst k m T).toAlgebra' fun c x => realConst_commute k m T c x

/-- `D` is finite dimensional over its center. -/
theorem realAlg_center_finite : CenterFinite (realAlg k m T) := by
  classical
  let β := (cycTextBasis k m T).map (realAlgEquiv k m T)
  refine centerFinite_of_span β fun x => ?_
  have hc : ∀ b, realCentral k m T (β.repr x b) ∈ Subring.center (realAlg k m T) := fun b =>
    Subring.mem_center_iff.mpr fun y => (realCentral_commute k m T _ y).symm
  refine ⟨fun b => ⟨_, hc b⟩, ?_⟩
  conv_lhs => rw [← β.sum_repr x]
  rfl

end Const

section Map

variable (k k' : Type) [Field k] [Field k'] [Algebra k k'] (m : ℕ) (T : Type)

/-- `D_k → D_{k'}`, applying `k → k'` to the coefficients of every entry. -/
def realMap : realAlg k m T →+* realAlg k' m T where
  toFun x := realMk k' m T ((realIota k m T x).map (constExt k k' m T))
    (map_constExt_mem k k' m T (realIota_mem k m T x))
  map_one' := realIota_injective k' m T (by
    rw [realIota_mk, map_one, map_one]
    exact Matrix.map_one _ (map_zero _) (map_one _))
  map_mul' x y := realIota_injective k' m T (by
    rw [realIota_mk, map_mul, map_mul, realIota_mk, realIota_mk]
    exact Matrix.map_mul)
  map_zero' := realIota_injective k' m T (by
    rw [realIota_mk, map_zero, map_zero]
    exact Matrix.map_zero _ (map_zero _))
  map_add' x y := realIota_injective k' m T (by
    rw [realIota_mk, map_add, map_add, realIota_mk, realIota_mk]
    exact Matrix.map_add _ (map_add _) _ _)

/-- `realMap` acts entrywise. -/
theorem realIota_realMap (x : realAlg k m T) :
    realIota k' m T (realMap k k' m T x) = (realIota k m T x).map (constExt k k' m T) :=
  rfl

/-- `realMap` sends the constant `c` to the constant `c`. -/
theorem realMap_realConst (c : k) :
    realMap k k' m T (realConst k m T c) = realConst k' m T (algebraMap k k' c) := by
  apply realIota_injective
  rw [realIota_realMap, realIota_realConst, realIota_realConst, Matrix.scalar_apply,
    Matrix.scalar_apply, diagonal_map (map_zero _), constExt_const]

/-- The coefficient maps compose. -/
theorem constExt_comp (k'' : Type) [Field k''] [Algebra k' k''] [Algebra k k'']
    [IsScalarTower k k' k''] :
    (constExt k' k'' m T).comp (constExt k k' m T) = constExt k k'' m T := by
  refine IsFractionRing.ringHom_ext (A := MvPolynomial (CycVar m T) k) fun p => ?_
  rw [RingHom.comp_apply, constExt_algebraMap, constExt_algebraMap, constExt_algebraMap,
    MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]

/-- `realMap` composes along a tower `k ⊆ k' ⊆ k''`. -/
theorem realMap_comp (k'' : Type) [Field k''] [Algebra k' k''] [Algebra k k'']
    [IsScalarTower k k' k''] (x : realAlg k m T) :
    realMap k' k'' m T (realMap k k' m T x) = realMap k k'' m T x := by
  apply realIota_injective
  rw [realIota_realMap, realIota_realMap, realIota_realMap, Matrix.map_map, ← RingHom.coe_comp,
    constExt_comp]

attribute [local instance low] kAlgD

/-- **Proposition 5.31(iii).** For a finite extension `k'/k` with basis `b`, the map
`(v_j) ↦ ∑_j realMap(v_j) b_j` from `D_k^d` to `D_{k'}` is bijective. -/
theorem realMap_basis_bijective [FiniteDimensional k k'] {ι : Type} [Fintype ι]
    (b : Module.Basis ι k k') :
    Function.Bijective fun v : ι → realAlg k m T =>
      ∑ j, realMap k k' m T (v j) * realConst k' m T (b j) := by
  classical
  obtain ⟨φ, hφ⟩ := extension_text_equiv k k' m T
  let β := Algebra.TensorProduct.basis (cycText k m T) b
  have key : (fun v : ι → realAlg k m T =>
      ∑ j, realMap k k' m T (v j) * realConst k' m T (b j)) =
      fun v => realRingEquiv k' m T (φ (β.equivFun.symm fun j => show cycText k m T from v j)) := by
    funext v
    apply realIota_injective
    let w : ι → cycText k m T := fun j => v j
    have hs : β.equivFun.symm w = ∑ j, w j ⊗ₜ[k] b j := by
      rw [Module.Basis.equivFun_symm_apply]
      exact Finset.sum_congr rfl fun j _ => Algebra.TensorProduct.basis_repr_symm_apply' b (w j) j
    have hR : ∀ y : cycText k' m T, realIota k' m T (realRingEquiv k' m T y) =
        (y : Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k' m T)) := fun _ => rfl
    change _ = realIota k' m T (realRingEquiv k' m T (φ (β.equivFun.symm w)))
    rw [hR, hs, φ.map_sum,
      AddSubmonoidClass.coe_finsetSum, map_sum (realIota k' m T)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ((φ (w j ⊗ₜ[k] b j) : cycText k' m T) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k' m T))
    rw [hφ, map_mul, realIota_realMap, realIota_realConst, Matrix.scalar_apply,
      algebraMap_eq_diagonal]
    rfl
  have hb : Function.Bijective fun v : ι → cycText k m T =>
      realRingEquiv k' m T (φ (β.equivFun.symm v)) :=
    (realRingEquiv k' m T).bijective.comp (φ.bijective.comp β.equivFun.symm.bijective)
  rw [key]
  exact hb

end Map

end

end Counting.ProbePair
