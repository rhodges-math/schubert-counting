module

public import SchubertCounting.Paper.CountingGenTextDivision
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Lemma 5.28: the splitting field of `𝒟_T`

Let `D` be a central division algebra over `F` with splitting field `F_spl`, given by an
isomorphism `e : F_spl ⊗_F D ≅ Mat_h(F_spl)` of `F_spl`-algebras. Write `F_spl(T)` for
`FractionRing (MvPolynomial T F_spl)`.

* `fracMapT`: the inclusion `F(T) → F_spl(T)`; `fracAlgebraT` makes `F_spl(T)` an
  `F(T)`-algebra.
* `splitD`: `D → Mat_h(F_spl(T))`, `d ↦ e(1 ⊗ d)`.
* `splitHomT`: `F_spl(T) ⊗_{F(T)} 𝒟_T → Mat_h(F_spl(T))`, extending `e`.
* `splitHomT_bijective`: it is an isomorphism; `F_spl(T)` splits `𝒟_T`.
* `finrank_of_split`: `dim_F D = h²`.
* `transcendental_extension_gen`: **Lemma 5.28**.
-/

@[expose] public section

namespace Counting.GenText

open TensorProduct MvPolynomial CentralMultivar

noncomputable section

section Scalars

variable (F T Fs : Type*) [Field F] [Field Fs] [Algebra F Fs]

/-- The inclusion `F(T) → F_spl(T)`. -/
def fracMapT : FractionRing (MvPolynomial T F) →+* FractionRing (MvPolynomial T Fs) :=
  IsFractionRing.lift (A := MvPolynomial T F)
    (g := (algebraMap (MvPolynomial T Fs) (FractionRing (MvPolynomial T Fs))).comp
      (MvPolynomial.map (algebraMap F Fs)))
    ((IsFractionRing.injective _ _).comp
      (MvPolynomial.map_injective _ (algebraMap F Fs).injective))

/-- `F_spl(T)` as an `F(T)`-algebra through `fracMapT`. -/
abbrev fracAlgebraT :
    Algebra (FractionRing (MvPolynomial T F)) (FractionRing (MvPolynomial T Fs)) :=
  (fracMapT F T Fs).toAlgebra

variable {F T Fs}

/-- `F(T) → F_spl(T)` restricts to `F → F_spl` on constants. -/
theorem fracMapT_algebraMap (c : F) :
    fracMapT F T Fs (algebraMap F (FractionRing (MvPolynomial T F)) c) =
      algebraMap F (FractionRing (MvPolynomial T Fs)) c := by
  rw [IsScalarTower.algebraMap_apply F (MvPolynomial T F), fracMapT, IsFractionRing.lift_algebraMap,
    RingHom.comp_apply, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
    IsScalarTower.algebraMap_apply F (MvPolynomial T Fs) (FractionRing (MvPolynomial T Fs)),
    MvPolynomial.algebraMap_apply]

attribute [local instance] fracAlgebraT

/-- The scalars `F → F(T) → F_spl(T)` form a scalar tower. -/
theorem towerT :
    IsScalarTower F (FractionRing (MvPolynomial T F)) (FractionRing (MvPolynomial T Fs)) :=
  IsScalarTower.of_algebraMap_eq fun c => (fracMapT_algebraMap c).symm

end Scalars

variable {F D Fs : Type*} [Field F] [DivisionRing D] [Algebra F D] [Field Fs] [Algebra F Fs]
variable (T : Type*) {h : ℕ}

local notation "FT" => FractionRing (MvPolynomial T F)
local notation "FsT" => FractionRing (MvPolynomial T Fs)
local notation "DT" => FT ⊗[F] D
local notation "Mat" => Matrix (Fin h) (Fin h) (FractionRing (MvPolynomial T Fs))

attribute [local instance] fracAlgebraT towerT

/-- `D → Mat_h(F_spl(T))`, `d ↦ e(1 ⊗ d)` with entries in `F_spl ⊂ F_spl(T)`. -/
def splitD (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) : D →ₐ[F] Mat :=
  (((Algebra.ofId Fs FsT).mapMatrix).restrictScalars F).comp
    ((e.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight)

/-- `𝒟_T → Mat_h(F_spl(T))`, `c ⊗ d ↦ c e(1 ⊗ d)`. -/
def splitDT (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) : DT →ₐ[FT] Mat :=
  Algebra.TensorProduct.lift (Algebra.ofId FT Mat) (splitD T e)
    fun x y => Algebra.commute_algebraMap_left x (splitD T e y)

/-- `F_spl(T) ⊗_{F(T)} 𝒟_T → Mat_h(F_spl(T))`, `a ⊗ c ⊗ d ↦ a c e(1 ⊗ d)`, extending the
splitting isomorphism `e`. -/
def splitHomT (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) : FsT ⊗[FT] DT →ₐ[FsT] Mat :=
  Algebra.TensorProduct.lift (Algebra.ofId FsT Mat) (splitDT T e)
    fun x y => Algebra.commute_algebraMap_left x (splitDT T e y)

/-- The extended splitting map on `a ⊗ (c ⊗ d)`. -/
theorem splitHomT_tmul (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) (a : FsT) (c : FT)
    (d : D) : splitHomT T e (a ⊗ₜ (c ⊗ₜ d)) =
      algebraMap FsT Mat a * (algebraMap FT Mat c * (e (1 ⊗ₜ d)).map (algebraMap Fs FsT)) :=
  rfl

/-- The extended splitting map sends `1 ⊗ (1 ⊗ d)` to `e(1 ⊗ d)`. -/
theorem splitHomT_one_tmul (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) (d : D) :
    splitHomT T e (1 ⊗ₜ (1 ⊗ₜ d)) = (e (1 ⊗ₜ d)).map (algebraMap Fs FsT) := by
  rw [splitHomT_tmul, map_one, map_one, one_mul, one_mul]

/-- Every matrix `e(z)` with entries in `F_spl` lies in the image of the extended splitting
map. -/
theorem exists_splitHomT_eq (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs)
    (z : Fs ⊗[F] D) : ∃ w, splitHomT T e w = (e z).map (algebraMap Fs FsT) := by
  induction z using TensorProduct.inductionOn with
  | tmul c d =>
    refine ⟨algebraMap Fs FsT c ⊗ₜ (1 ⊗ₜ d), ?_⟩
    rw [splitHomT_tmul, map_one, one_mul, ← Algebra.smul_def]
    have hc : c ⊗ₜ[F] d = c • (1 ⊗ₜ[F] d : Fs ⊗[F] D) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul]
    ext i j
    simp [Matrix.map_apply, smul_eq_mul, map_mul]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨w₁, hw₁⟩ := h₁
    obtain ⟨w₂, hw₂⟩ := h₂
    exact ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂, map_add, Matrix.map_add _ (map_add _)]⟩

/-- The extended splitting map is surjective. -/
theorem splitHomT_surjective (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) :
    Function.Surjective (splitHomT T e) := by
  intro M
  choose w hw using fun ij : Fin h × Fin h =>
    exists_splitHomT_eq T e (e.symm (Matrix.single ij.1 ij.2 1))
  refine ⟨∑ i, ∑ j, M i j • w (i, j), ?_⟩
  rw [map_sum]
  conv_rhs => rw [Matrix.matrix_eq_sum_single M]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hw, AlgEquiv.apply_symm_apply, Matrix.map_single, map_one, Matrix.smul_single,
    smul_eq_mul, mul_one]

/-- A splitting isomorphism `F_spl ⊗_F D ≅ Mat_h(F_spl)` forces `dim_F D = h²`. -/
theorem finrank_of_split (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) :
    Module.finrank F D = h ^ 2 := by
  rw [← Module.finrank_baseChange (R := Fs), e.toLinearEquiv.finrank_eq, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one, sq]

variable [FiniteDimensional F D]

/-- The extended splitting map is an isomorphism: `F_spl(T)` splits `𝒟_T`. -/
theorem splitHomT_bijective (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) :
    Function.Bijective (splitHomT T e) := by
  have hdim : Module.finrank FsT (FsT ⊗[FT] DT) = Module.finrank FsT Mat := by
    rw [Module.finrank_baseChange, finrank_T, finrank_of_split e, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one, sq]
  have hs := splitHomT_surjective T e
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (splitHomT T e).toLinearMap)).mpr hs, hs⟩

end

end Counting.GenText
