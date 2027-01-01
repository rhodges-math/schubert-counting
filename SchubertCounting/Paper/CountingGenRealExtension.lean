module

public import SchubertCounting.Paper.CountingCyclicTextExtension
public import SchubertCounting.Paper.CountingGenRealAlg

/-! # Proposition 5.31(iii): `D ⊗_K K₁` after a finite extension `K₁/K`

`D = cycText k m T` is a `k`-algebra through the constants `k ⊆ F` (`kAlgD`). For a finite
extension `k'/k` with `k`-basis `e`, `D' = cycText k' m T` is the algebra built over `k'`.

* `fixedBasis`: `e` is an `F`-basis of `F' = k'F`; `fixedTensor_bijective`: `F ⊗_k k' ≅ F'`.
* `extTensor`: `D ⊗_k k' → D'`, `A ⊗ c ↦ c A`; `extTensor_bijective`: it is bijective, being
  `D ⊗_k k' ≅ D ⊗_F (F ⊗_k k') ≅ D ⊗_F F' ≅ F' ⊗_F D ≅ D'`.
* `extText`: the ring `D ⊗_k k'`; `realization_extension_text`: it is isomorphic to the division
  ring `D'`, a central division algebra of dimension `h²` over its center `F'`.
-/

@[expose] public section

namespace Counting.GenReal

open Matrix TensorProduct CyclicText

noncomputable section

variable (k k' : Type) [Field k] [Field k'] [Algebra k k'] (m : ℕ) (T : Type)

local notation "K" => CycField k m T
local notation "K'" => CycField k' m T
local notation "F" => CycFixed k m T
local notation "F'" => CycFixed k' m T
local notation "𝒟" => cycText k m T
local notation "𝒟'" => cycText k' m T
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m T)
local notation "Mat'" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k' m T)

omit [Field k'] [Algebra k k'] in
/-- The constants `k ⊆ K` are fixed by `σ`. -/
theorem const_mem_fixed (c : k) : algebraMap k K c ∈ F :=
  (mem_cycFixed_iff k m T _).mpr ((cycAut k m T).commutes c)

omit [Field k'] [Algebra k k'] in
/-- The constants `k → F`. -/
def kFixed : k →+* F :=
  (algebraMap k K).codRestrict (CycFixed k m T) (const_mem_fixed k m T)

omit [Field k'] [Algebra k k'] in
/-- `F` as a `k`-algebra. -/
abbrev kAlgF : Algebra k F := (kFixed k m T).toAlgebra

omit [Field k'] [Algebra k k'] in
/-- `𝒟` as a `k`-algebra, through `F`. -/
abbrev kAlgD : Algebra k 𝒟 :=
  ((algebraMap F 𝒟).comp (kFixed k m T)).toAlgebra' fun c x =>
    Algebra.commutes (kFixed k m T c) x

attribute [local instance low] kAlgF kAlgD

omit [Field k'] [Algebra k k'] in
/-- `k → F → D` is a scalar tower. -/
theorem kTowerD : IsScalarTower k F 𝒟 := IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `F'` as a `k`-algebra, through `k'`. -/
abbrev extAlgF : Algebra k F' := ((kFixed k' m T).comp (algebraMap k k')).toAlgebra

/-- `𝒟'` as a `k`-algebra, through `k'`. -/
abbrev extAlgD : Algebra k 𝒟' :=
  ((algebraMap F' 𝒟').comp ((kFixed k' m T).comp (algebraMap k k'))).toAlgebra' fun c x =>
    Algebra.commutes (kFixed k' m T (algebraMap k k' c)) x

attribute [local instance low] kTowerD extAlgF extAlgD constAlgebra constFixedAlgebra
  constTextAlgebra constTower

/-- `k → F → F'` is a scalar tower. -/
theorem kTowerF : IsScalarTower k F F' :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (constExt_const k k' m T c).symm

attribute [local instance low] kTowerF

/-- The constants `k' → F'` as a homomorphism of `k`-algebras. -/
def fixedHom : k' →ₐ[k] F' := { kFixed k' m T with commutes' := fun _ => rfl }

/-- The constants `k' → 𝒟'` as a homomorphism of `k`-algebras. -/
def textConstHom : k' →ₐ[k] 𝒟' :=
  { (algebraMap F' 𝒟').comp (kFixed k' m T) with commutes' := fun _ => rfl }

/-- `𝒟 → 𝒟'` as a homomorphism of `k`-algebras. -/
def constDk : 𝒟 →ₐ[k] 𝒟' :=
  { CyclicText.constD k k' m T with
    commutes' := fun c => by
      change CyclicText.constD k k' m T (algebraMap F 𝒟 (kFixed k m T c)) = _
      rw [CyclicText.constD_algebraMap]
      exact congrArg (algebraMap F' 𝒟') (Subtype.ext (constExt_const k k' m T c)) }

variable {k k'} {ι : Type} [Fintype ι] (e : Module.Basis ι k k')

/-- The action of `F` on `F'` is multiplication in `K'`. -/
theorem coe_smul_fixed (c : F) (x : F') :
    ((c • x : F') : K') = (c : K) • (x : K') := by
  rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    RingHom.algebraMap_toAlgebra]
  rfl

/-- The basis vectors `e_i ∈ k' ⊆ F'` are linearly independent over `F`. -/
theorem fixedVec_li : LinearIndependent F fun i => fixedHom k k' m T (e i) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hK : ∑ j ∈ s, (g j : K) • constBasis m T e j = 0 := by
    have h1 := congrArg (fun x : F' => (x : K')) hg
    simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, coe_smul_fixed] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [constBasis_apply]
    rfl
  exact Subtype.ext ((linearIndependent_iff'.mp (constBasis m T e).linearIndependent) s
    (fun j => (g j : K)) hK i hi)

/-- The vectors `e_i` span `F'` over `F`: every coordinate of `x ∈ F'` lies in `F`. -/
theorem fixedVec_span : ⊤ ≤ Submodule.span F (Set.range fun i => fixedHom k k' m T (e i)) := by
  intro x _
  have hx := (mem_cycFixed_iff_repr m T e x.1).mp x.2
  have hsum : x = ∑ i, (⟨_, hx i⟩ : F) • fixedHom k k' m T (e i) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [← (constBasis m T e).sum_repr x.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coe_smul_fixed, constBasis_apply]
    rfl
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- A `k`-basis `e` of `k'` is an `F`-basis of `F' = k'F`. -/
def fixedBasis : Module.Basis ι F F' :=
  Module.Basis.mk (fixedVec_li m T e) (fixedVec_span m T e)

/-- The vectors of `fixedBasis` are the `e_i`. -/
theorem fixedBasis_apply (i : ι) : fixedBasis m T e i = fixedHom k k' m T (e i) := by
  rw [fixedBasis, Module.Basis.mk_apply]

include e in
/-- `F ⊗_k k' → F'`, `c ⊗ a ↦ ca`, is bijective. -/
theorem fixedTensor_bijective :
    Function.Bijective (baseChangeHom (S := F) (fixedHom k k' m T)) :=
  baseChangeHom_bijective _ e (fixedBasis m T e) fun i => (fixedBasis_apply m T e i).symm

variable (k k') in
/-- `D ⊗_k k' → D'`, `A ⊗ c ↦ c A`. -/
def extTensor : 𝒟 ⊗[k] k' →ₐ[k] 𝒟' :=
  Algebra.TensorProduct.lift (constDk k k' m T) (textConstHom k k' m T) fun A c =>
    show constDk k k' m T A * algebraMap F' 𝒟' (kFixed k' m T c) =
      algebraMap F' 𝒟' (kFixed k' m T c) * constDk k k' m T A from
    (Algebra.commutes (kFixed k' m T c) (constDk k k' m T A)).symm

variable (k k') in
/-- `extTensor (A ⊗ c) = A' c`, `A'` the image of `A` in `D'`. -/
theorem extTensor_tmul (A : 𝒟) (c : k') :
    extTensor k k' m T (A ⊗ₜ c) = constDk k k' m T A * textConstHom k k' m T c :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- `F ⊗_k k' ≅ F'`. -/
def fixedTensorEquiv : F ⊗[k] k' ≃ₗ[F] F' :=
  LinearEquiv.ofBijective (baseChangeHom (S := F) (fixedHom k k' m T)).toLinearMap
    (fixedTensor_bijective m T e)

/-- `F ⊗_k k' ≅ F'` sends `1 ⊗ c` to `c`. -/
theorem fixedTensorEquiv_tmul (c : k') : fixedTensorEquiv m T e (1 ⊗ₜ c) = fixedHom k k' m T c := by
  change baseChangeHom (S := F) (fixedHom k k' m T) (1 ⊗ₜ c) = _
  rw [baseChangeHom_tmul, one_smul]

/-- `D ⊗_k k' ≅ D ⊗_F (F ⊗_k k')`. -/
def tensorStep₁ : 𝒟 ⊗[k] k' ≃ₗ[F] 𝒟 ⊗[F] (F ⊗[k] k') :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange k F F 𝒟 k').symm

/-- `D ⊗_F (F ⊗_k k') ≅ F' ⊗_F D`. -/
def tensorStep₂ : 𝒟 ⊗[F] (F ⊗[k] k') ≃ₗ[F] F' ⊗[F] 𝒟 :=
  TensorProduct.congr (LinearEquiv.refl F 𝒟) (fixedTensorEquiv m T e) ≪≫ₗ
    TensorProduct.comm F 𝒟 F'

/-- `D ⊗_k k' ≅ F' ⊗_F D` sends `A ⊗ c` to `c ⊗ A`. -/
theorem tensorStep_tmul (A : 𝒟) (c : k') :
    tensorStep₂ m T e (tensorStep₁ (k := k) (k' := k') m T (A ⊗ₜ c)) =
      fixedHom k k' m T c ⊗ₜ A := by
  change tensorStep₂ m T e (A ⊗ₜ (1 ⊗ₜ c)) = _
  change TensorProduct.comm F 𝒟 F' (A ⊗ₜ fixedTensorEquiv m T e (1 ⊗ₜ c)) = _
  rw [fixedTensorEquiv_tmul]
  rfl

/-- `D ⊗_k k' ≅ F' ⊗_F D`. -/
def tensorChain : 𝒟 ⊗[k] k' ≃ₗ[F] F' ⊗[F] 𝒟 := tensorStep₁ m T ≪≫ₗ tensorStep₂ m T e

/-- `tensorChain (A ⊗ c) = c ⊗ A`. -/
theorem tensorChain_tmul (A : 𝒟) (c : k') :
    tensorChain m T e (A ⊗ₜ c) = fixedHom k k' m T c ⊗ₜ A :=
  tensorStep_tmul m T e A c

/-- `extTensor` is `D ⊗_k k' ≅ F' ⊗_F D` followed by `F' ⊗_F D ≅ D'`. -/
theorem extTensor_eq (x : 𝒟 ⊗[k] k') : extTensor k k' m T x =
    baseChangeHom (S := F') (constDAlg k k' m T) (tensorChain m T e x) := by
  induction x with
  | tmul A c =>
    rw [tensorChain_tmul, baseChangeHom_tmul, extTensor_tmul, Algebra.smul_def]
    exact (Algebra.commutes (kFixed k' m T c) (constDk k k' m T A)).symm
  | add x y hx hy =>
    have h2 := congrArg (baseChangeHom (S := F') (constDAlg k k' m T))
      ((tensorChain m T e).map_add x y)
    have h3 := (baseChangeHom (S := F') (constDAlg k k' m T)).map_add'
      (tensorChain m T e x) (tensorChain m T e y)
    have h4 := (extTensor k k' m T).map_add' x y
    exact h4.trans ((congrArg₂ (· + ·) hx hy).trans (h3.symm.trans h2.symm))

include e in
/-- `D ⊗_k k' → D'` is bijective: it is the composite
`D ⊗_k k' ≅ D ⊗_F (F ⊗_k k') ≅ F' ⊗_F D ≅ D'`. -/
theorem extTensor_bijective : Function.Bijective (extTensor k k' m T) := by
  rw [show ⇑(extTensor k k' m T) = fun x => baseChangeHom (S := F') (constDAlg k k' m T)
    (tensorChain m T e x) from funext (extTensor_eq m T e)]
  exact (constTensor_bijective k k' m T).comp (tensorChain m T e).bijective

variable (k k') in
/-- `D ⊗_k k' ≅ D'` by `A ⊗ c ↦ cA`. -/
theorem extension_text_equiv [FiniteDimensional k k'] :
    ∃ φ : 𝒟 ⊗[k] k' ≃+* 𝒟', ∀ (A : 𝒟) (c : k'), (φ (A ⊗ₜ c) : Mat') =
      (A : Mat).map (constExt k k' m T) * algebraMap k' Mat' c := by
  refine ⟨RingEquiv.ofBijective (extTensor k k' m T)
    (extTensor_bijective m T (Module.finBasis k k')), fun A c => ?_⟩
  change ((extTensor k k' m T (A ⊗ₜ c) : 𝒟') : Mat') = _
  rw [extTensor_tmul]
  change (A : Mat).map (constExt k k' m T) * algebraMap F' Mat' (kFixed k' m T c) = _
  rw [algebraMap_eq_diagonal, algebraMap_eq_diagonal]
  rfl

variable (k k') in
/-- The ring `D ⊗_k k'`, `k` acting on `D = cycText k m T` through the constants of `F`. -/
def extText : Type := 𝒟 ⊗[k] k'

/-- The ring structure of `D ⊗_k k'`. -/
instance : Ring (extText k k' m T) := inferInstanceAs (Ring (𝒟 ⊗[k] k'))

variable (k k') in
/-- `A ⊗ c ∈ D ⊗_k k'`. -/
def extMk (A : 𝒟) (c : k') : extText k k' m T := A ⊗ₜ c

variable (k k') in
/-- The identity `𝒟' → realAlg k' m T` as a ring isomorphism. -/
def realRingEquiv : 𝒟' ≃+* realAlg k' m T :=
  { Equiv.refl _ with map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }

variable (k k') in
/-- **Proposition 5.31(iii)** for `D = cycText k m T`. For a finite extension `k'/k`,
`D ⊗_k k'` is isomorphic, by `A ⊗ c ↦ cA`, to the division ring `D' = realAlg k' m T` built
over `k'` (the matrices `cycText k' m T`), a central division algebra of dimension `h²` over
its center `F' = k'F`. -/
theorem realization_extension_text [FiniteDimensional k k'] :
    ∃ φ : extText k k' m T ≃+* realAlg k' m T,
      (∀ (A : 𝒟) (c : k'), realIota k' m T (φ (extMk k k' m T A c)) =
        (A : Mat).map (constExt k k' m T) * algebraMap k' Mat' c) ∧
      Algebra.IsCentral F' 𝒟' ∧ Module.finrank F' 𝒟' = (m + 1) ^ 2 := by
  obtain ⟨φ, hφ⟩ := extension_text_equiv k k' m T
  exact ⟨φ.trans (realRingEquiv k' m T), hφ, cycText_isCentral k' m T,
    finrank_cycText k' m T⟩

end

end Counting.GenReal
