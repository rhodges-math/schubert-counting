module

public import SchubertCounting.Paper.CountingCyclicTextVariables

/-! # The fixed field of `σ` on `K(T)` is `F(T)`

For Lemma 5.28: the fixed field of `σ` on `K(T)` is the rational function field `F(T)`.

* `evalF`: `F[T] → K(T)^σ`; `evalF_injective` and `exists_evalF_div` (every element is
  `P(T)/f(T)` with `P, f ∈ F[T]`, by clearing the denominator with its norm `∏_i σ^i(q)`).
* `isFractionRing_evalF`: `K(T)^σ` is the rational function field `F(T)`.
* `baseChangeHom_bijective`: a map `D₁ → D₂` carrying an `R`-basis to an `S`-basis gives
  `S ⊗_R D₁ ≅ D₂`.
-/

@[expose] public section

namespace Counting.CyclicText

open MvPolynomial TensorProduct

section TensorBasis

variable {R S D₁ D₂ ι : Type*} [Field R] [Field S] [Algebra R S] [Ring D₁] [Algebra R D₁]
  [Ring D₂] [Algebra S D₂] [Algebra R D₂] [IsScalarTower R S D₂]

/-- `S ⊗_R D₁ → D₂`, `c ⊗ A ↦ c g(A)`. -/
noncomputable def baseChangeHom (g : D₁ →ₐ[R] D₂) : S ⊗[R] D₁ →ₐ[S] D₂ :=
  Algebra.TensorProduct.lift (Algebra.ofId S D₂) g fun c x =>
    show Commute (Algebra.ofId S D₂ c) (g x) from Algebra.commute_algebraMap_left c _

/-- The map `S ⊗_R D₁ → D₂` sends `c ⊗ x` to `c g(x)`. -/
theorem baseChangeHom_tmul (g : D₁ →ₐ[R] D₂) (c : S) (x : D₁) :
    baseChangeHom g (c ⊗ₜ x) = c • g x := by
  rw [baseChangeHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def]

/-- A homomorphism carrying an `R`-basis of `D₁` to an `S`-basis of `D₂` gives
`S ⊗_R D₁ ≅ D₂`. -/
theorem baseChangeHom_bijective (g : D₁ →ₐ[R] D₂) (b₁ : Module.Basis ι R D₁)
    (b₂ : Module.Basis ι S D₂) (hg : ∀ i, g (b₁ i) = b₂ i) :
    Function.Bijective (baseChangeHom (S := S) g) := by
  have h : (baseChangeHom (S := S) g).toLinearMap =
      ((Algebra.TensorProduct.basis S b₁).equiv b₂ (Equiv.refl ι)).toLinearMap := by
    refine (Algebra.TensorProduct.basis S b₁).ext fun r => ?_
    rw [AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply,
      Equiv.refl_apply, Algebra.TensorProduct.basis_apply, baseChangeHom_tmul, one_smul, hg]
  have h2 : ⇑(baseChangeHom (S := S) g) =
      ⇑((Algebra.TensorProduct.basis S b₁).equiv b₂ (Equiv.refl ι)) :=
    congrArg DFunLike.coe h
  rw [h2]
  exact LinearEquiv.bijective _

end TensorBasis

variable (k : Type) [Field k] (m : ℕ) (T : Type)

local notation "K₀" => CycField k m Empty
local notation "F₀" => CycFixed k m Empty
local notation "KT" => CycField k m T
local notation "FT" => CycFixed k m T
local notation "RT" => MvPolynomial (CycVar m T) k
local notation "σT" => cycAut k m T

/-- The further indeterminates `t ∈ T` lie in `K(T)^σ`. -/
theorem tVar_mem_fixed (t : T) : tVar k m T t ∈ FT :=
  (mem_cycFixed_iff k m T _).mpr (cycAut_tVar k m T t)

/-- `F[T] → K(T)^σ`. -/
noncomputable def evalF : MvPolynomial T F₀ →+* FT :=
  eval₂Hom (inclF k m T) fun t => ⟨tVar k m T t, tVar_mem_fixed k m T t⟩

/-- Evaluation `F[T] → K(T)^σ` is evaluation `K[T] → K(T)` on polynomials with coefficients in `F`.
-/
theorem coe_evalF (P : MvPolynomial T F₀) :
    (evalF k m T P : KT) = evalK k m T (map (CycFixed k m Empty).subtype P) := by
  have h : (CycFixed k m T).subtype.comp (evalF k m T) =
      (evalK k m T).comp (map (CycFixed k m Empty).subtype) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [evalF, evalK, inclF_coe]
    · intro t
      simp [evalF, evalK]
  exact RingHom.congr_fun h P

/-- The indeterminates `T` are algebraically independent over `F`. -/
theorem evalF_injective : Function.Injective (evalF k m T) := by
  intro P Q h
  have h1 := congrArg Subtype.val h
  rw [coe_evalF, coe_evalF] at h1
  exact map_injective _ Subtype.val_injective (evalK_injective k m T h1)

/-- The `h`-th power of the rotation of the indeterminates is the identity. -/
theorem cycVarPerm_pow_card : cycVarPerm m T ^ (m + 1) = 1 := by
  apply rationalVarPerm_injective ℚ
  rw [map_pow, map_one, ← cycAut, ← orderOf_cycAut ℚ m T, pow_orderOf_eq_one]

private theorem cycAut_algebraMap (p : RT) :
    σT (algebraMap RT KT p) = algebraMap RT KT (rename (cycVarPerm m T) p) :=
  rationalVarPerm_poly k _ _ p

/-- (Lemma 5.28.) Every element of `K(T)^σ` is `P(T)/f(T)` with `P, f ∈ F[T]`, `f ≠ 0`: write it
as `p/q` and multiply both by `∏_{0<i<h} σ^i(q)`, so that the denominator is the norm of `q`. -/
theorem exists_evalF_div (x : FT) :
    ∃ P f : MvPolynomial T F₀, f ≠ 0 ∧ x * evalF k m T f = evalF k m T P := by
  obtain ⟨p, q, hq, hx⟩ := IsFractionRing.div_surjective (A := RT) (x : KT)
  set e := cycVarPerm m T
  let G : ℕ → RT := fun i => rename ⇑(e ^ i) q
  have hG (i : ℕ) : rename e (G i) = G (i + 1) := by
    simp only [G, rename_rename, pow_succ', Equiv.Perm.coe_mul]
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hG0 (i : ℕ) : G i ≠ 0 := fun h =>
    hq0 (rename_injective _ (e ^ i).injective (h.trans (map_zero _).symm))
  set q' := ∏ i ∈ Finset.range m, G (i + 1)
  set N := q' * q
  have hN : N = ∏ i ∈ Finset.range (m + 1), G i := by
    rw [Finset.prod_range_succ']
    simp [N, q', G]
  have hNfix : rename e N = N := by
    rw [hN, map_prod]
    simp only [hG]
    rw [Finset.prod_range_succ, Finset.prod_range_succ' G]
    congr 1
    simp [G, cycVarPerm_pow_card, e]
  have hN0 : algebraMap RT KT N ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _), hN]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hG0 i
  have hq'0 : algebraMap RT KT q' ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hG0 (i + 1)
  have hxN : (x : KT) * algebraMap RT KT N = algebraMap RT KT (p * q') := by
    rw [← hx, map_mul, map_mul]
    have hq1 : algebraMap RT KT q ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact hq0
    field_simp
  have hpfix : rename e (p * q') = p * q' := by
    apply IsFractionRing.injective RT KT
    rw [← cycAut_algebraMap, ← hxN, map_mul, cycAut_fixed, cycAut_algebraMap, hNfix]
  obtain ⟨P₁, hP₁⟩ := exists_fixedPoly_of_rename k m T hpfix
  obtain ⟨P₂, hP₂⟩ := exists_fixedPoly_of_rename k m T hNfix
  refine ⟨P₁, P₂, fun h => hN0 ?_, Subtype.ext ?_⟩
  · rw [← hP₂, h, map_zero, map_zero]
  · rw [Subfield.coe_mul, coe_evalF, coe_evalF, hP₁, hP₂, hxN]

/-- (Lemma 5.28.) `K(T)^σ` is the rational function field `F(T)`. -/
theorem isFractionRing_evalF :
    letI := (evalF k m T).toAlgebra
    IsFractionRing (MvPolynomial T F₀) FT := by
  let _ := (evalF k m T).toAlgebra
  have : FaithfulSMul (MvPolynomial T F₀) FT :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (evalF_injective k m T)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨P, f, hf, h⟩ := exists_evalF_div k m T z
  have hf' : evalF k m T f ≠ 0 := fun h0 =>
    hf (evalF_injective k m T (h0.trans (map_zero _).symm))
  exact ⟨P, f, (eq_div_iff hf').mpr h⟩

end Counting.CyclicText
