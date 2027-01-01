module

public import SchubertCounting.Paper.CountingGaussTransferCommFraction
public import SchubertCounting.Paper.CountingGaussTransferReal
public import SchubertCounting.Paper.CountingAdmissible
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Objects for the specialization of the anchor equations

The objects of §5.2 used by Corollary 5.8, Lemma 5.9, Lemma 5.13 and Lemma 5.15.

* `PiecewiseAffineOn`, `PiecewiseAffineFamilyOn`: continuous and piecewise affine with finitely
  many pieces on an interval.
* `scaledValuation ord τ`: the valuation `τ · ord` (for `τ ≥ 0`).
* `trivialValuation Γ`, `lexGauss c`: the Gauss valuation `ν : K(z)^× → ℚ^b` trivial on `K`
  with `ν(z_i) = c_i`, compared lexicographically.
* `specGauss ord γ τ`: the Gauss valuation `ν_τ` on `K(q)` with `ν_τ(c) = τ ord(c)` and
  `ν_τ(q) = γ`.
* `genFrac`, `spFrac`: the maps `𝕀[q] → K_gen(q)` and `f ↦ f̄ ∈ K_sp(q)`.
* `specRing`: the ring `𝒪_sp` of fractions `f₁/f₂` with `f̄₂ ≠ 0`; `specMap`: the
  specialization map `sp : 𝒪_sp → K_sp(q)`, `f₁/f₂ ↦ f̄₁/f̄₂`.
* `blockRows P I`: the block rows `P_I` of an array of `r × r` blocks.
* `blockAnchorMin ν B c p`: `min_a {min_{i,j} ν([B_{p,a}]_{ij}) + c_a}`, the minimum (5.16);
  `anchorSpecMin`: the minimum `d_p(τ)` of (5.16) for `B = P P_𝒜⁻¹`.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Matrix GaussSeries

noncomputable section

section Piecewise

/-- A real function is **continuous and piecewise affine with finitely many pieces** on `I`:
it is continuous on `I`, and `I` is the union of finitely many intervals on each of which it is
affine. -/
def PiecewiseAffineOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f I ∧ ∃ (m : ℕ) (J : Fin m → Set ℝ) (s c : Fin m → ℝ),
    (∀ j, (J j).OrdConnected) ∧ I = ⋃ j, J j ∧ ∀ j, ∀ τ ∈ J j, f τ = s j * τ + c j

/-- A family of real functions is **continuous and piecewise affine with finitely many pieces**
on `I`: it is continuous on `I`, and `I` is the union of finitely many intervals on each of
which every coordinate is affine. -/
def PiecewiseAffineFamilyOn {ι : Type*} (I : Set ℝ) (v : ℝ → ι → ℝ) : Prop :=
  ContinuousOn v I ∧ ∃ (m : ℕ) (J : Fin m → Set ℝ) (s c : Fin m → ι → ℝ),
    (∀ j, (J j).OrdConnected) ∧ I = ⋃ j, J j ∧
      ∀ j, ∀ τ ∈ J j, v τ = fun i => s j i * τ + c j i

end Piecewise

section Scaled

variable {K : Type*} [Field K]

/-- Multiplication by `max c 0` on `ℝ ∪ {+∞}`, which fixes `+∞`. -/
def realScaleHom (c : ℝ) : WithTop ℝ →+o WithTop ℝ where
  toFun := WithTop.map (max c 0 * ·)
  map_zero' := by simp
  map_add' x y := by
    cases x using WithTop.recTopCoe
    · simp
    cases y using WithTop.recTopCoe
    · simp
    rw [← WithTop.coe_add, WithTop.map_coe, WithTop.map_coe, WithTop.map_coe, ← WithTop.coe_add,
      mul_add]
  monotone' := by
    intro x y hxy
    cases y using WithTop.recTopCoe
    · simp
    cases x using WithTop.recTopCoe
    · simp at hxy
    simp only [WithTop.map_coe, WithTop.coe_le_coe] at hxy ⊢
    exact mul_le_mul_of_nonneg_left hxy (le_max_right _ _)

/-- On `ℝ ∪ {+∞}`, `realScaleHom c` is multiplication by `max c 0`. -/
theorem realScaleHom_apply (c : ℝ) (x : WithTop ℝ) :
    realScaleHom c x = WithTop.map (max c 0 * ·) x := rfl

/-- **The valuation `τ · ord`** on `K` for `τ ≥ 0` (it is `0 · ord` for `τ < 0`). -/
def scaledValuation (ord : AddValuation K (WithTop ℝ)) (τ : ℝ) : AddValuation K (WithTop ℝ) :=
  ord.map (realScaleHom τ) (by rw [realScaleHom_apply]; rfl)

/-- For `τ ≥ 0` and `x ≠ 0`, `(τ · ord)(x) = τ ord(x)`. -/
theorem scaledValuation_apply (ord : AddValuation K (WithTop ℝ)) {τ : ℝ} (hτ : 0 ≤ τ)
    {x : K} (hx : x ≠ 0) : scaledValuation ord τ x = ↑(τ * val0 ord x) := by
  rw [scaledValuation, AddValuation.map_apply, ← coe_val0 ord hx]
  rw [realScaleHom_apply, WithTop.map_coe, max_eq_left hτ]

variable {σ : Type*} [Fintype σ]

/-- **The Gauss valuation `ν_τ`** on `K(q)`: `ν_τ(c) = τ ord(c)` on `K` and `ν_τ(q_i) = γ_i`. -/
def specGauss (ord : AddValuation K (WithTop ℝ)) (γ : σ → ℝ) (τ : ℝ) :
    AddValuation (FractionRing (MvPolynomial σ K)) (WithTop ℝ) :=
  weightedGaussFrac (scaledValuation ord τ) (gaussCosts γ)

/-- **The Gauss valuation trivial on `K`** with `ν(q_i) = γ_i` on `K(q)`. -/
def trivialGauss (γ : σ → ℝ) : AddValuation (FractionRing (MvPolynomial σ K)) (WithTop ℝ) :=
  weightedGaussFrac zeroConstantValuation (gaussCosts γ)

/-- The valuation trivial on `K` with values in `Γ ∪ {+∞}`. -/
def trivialValuation (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] :
    AddValuation K (WithTop Γ) :=
  AddValuation.of (fun a : K =>
    open scoped Classical in
    if a = 0 then ⊤ else 0)
    (by simp)
    (by simp)
    (by
      classical
      intro x y
      by_cases hx : x = 0
      · subst x
        simp
      by_cases hy : y = 0
      · subst y
        simp
      simp only [ite_eq_right hx, ite_eq_right hy, min_self]
      split_ifs <;> simp)
    (by
      classical
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp [hx, hy, mul_ne_zero hx hy])

/-- The trivial valuation of a nonzero element is `0`. -/
@[simp] theorem trivialValuation_of_ne (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {a : K} (ha : a ≠ 0) : trivialValuation (K := K) Γ a = 0 := by
  classical
  change (if a = 0 then (⊤ : WithTop Γ) else 0) = 0
  simp [ha]

/-- **The Gauss valuation `ν : K(z)^× → ℚ^b`** trivial on `K`, with `ν(z_i) = c_i` compared
lexicographically. -/
def lexGauss {b : ℕ} (c : σ → Fin b → ℚ) :
    AddValuation (FractionRing (MvPolynomial σ K)) (WithTop (Lex (Fin b → ℚ))) :=
  weightedGaussFrac (trivialValuation _) (gaussCosts (toLex ∘ c))

end Scaled

section Specialization

variable {𝕀 : Type*} [CommRing 𝕀] (K : Type*) [Field K] [Algebra 𝕀 K]
  [IsFractionRing 𝕀 K] {Ksp : Type*} [Field Ksp] (φ : 𝕀 →+* Ksp) (σ : Type*)

/-- The map `𝕀[q] → K_gen(q)`. -/
def genFrac : MvPolynomial σ 𝕀 →+* FractionRing (MvPolynomial σ K) :=
  (algebraMap _ _).comp (MvPolynomial.map (algebraMap 𝕀 K))

/-- The specialization `f ↦ f̄` of `𝕀[q]` in `K_sp(q)`. -/
def spFrac : MvPolynomial σ 𝕀 →+* FractionRing (MvPolynomial σ Ksp) :=
  (algebraMap _ _).comp (MvPolynomial.map φ)

/-- The map `𝕀[q] → K_gen(q)` is injective. -/
theorem genFrac_injective : Function.Injective (genFrac K σ (𝕀 := 𝕀)) :=
  (IsFractionRing.injective _ _).comp
    (MvPolynomial.map_injective _ (IsFractionRing.injective 𝕀 K))

variable {K} in
/-- A polynomial with nonzero specialization is nonzero in `K_gen(q)`. -/
theorem genFrac_ne_zero {f : MvPolynomial σ 𝕀} (hf : MvPolynomial.map φ f ≠ 0) :
    genFrac K σ f ≠ 0 :=
  (map_ne_zero_iff _ (genFrac_injective K σ)).mpr fun h => hf (by rw [h, map_zero])

/-- A polynomial with nonzero specialization has nonzero image in `K_sp(q)`. -/
theorem spFrac_ne_zero {f : MvPolynomial σ 𝕀} (hf : MvPolynomial.map φ f ≠ 0) :
    spFrac φ σ f ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf

/-- **The ring `𝒪_sp`** of the fractions `f₁/f₂` with `f₁, f₂ ∈ 𝕀[q]` and `f̄₂ ≠ 0`. -/
def specRing : Subring (FractionRing (MvPolynomial σ K)) where
  carrier := {x | ∃ f₁ f₂ : MvPolynomial σ 𝕀, MvPolynomial.map φ f₂ ≠ 0 ∧
    x = genFrac K σ f₁ / genFrac K σ f₂}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f₁, f₂, hf, rfl⟩ ⟨g₁, g₂, hg, rfl⟩
    refine ⟨f₁ * g₂ + f₂ * g₁, f₂ * g₂, by simpa using And.intro hf hg, ?_⟩
    rw [div_add_div _ _ (genFrac_ne_zero φ σ hf) (genFrac_ne_zero φ σ hg)]
    simp [map_add, map_mul]
  mul_mem' := by
    rintro _ _ ⟨f₁, f₂, hf, rfl⟩ ⟨g₁, g₂, hg, rfl⟩
    exact ⟨f₁ * g₁, f₂ * g₂, by simpa using And.intro hf hg, by
      rw [div_mul_div_comm, map_mul, map_mul]⟩
  neg_mem' := by
    rintro _ ⟨f₁, f₂, hf, rfl⟩
    exact ⟨-f₁, f₂, hf, by rw [map_neg, neg_div]⟩

variable {K φ σ}

/-- Cross multiplication: the specialization of a fraction does not depend on its
representation. -/
theorem spFrac_div_congr {f₁ f₂ g₁ g₂ : MvPolynomial σ 𝕀} (hf : MvPolynomial.map φ f₂ ≠ 0)
    (hg : MvPolynomial.map φ g₂ ≠ 0)
    (h : genFrac K σ f₁ / genFrac K σ f₂ = genFrac K σ g₁ / genFrac K σ g₂) :
    spFrac φ σ f₁ / spFrac φ σ f₂ = spFrac φ σ g₁ / spFrac φ σ g₂ := by
  rw [div_eq_div_iff (genFrac_ne_zero φ σ hf) (genFrac_ne_zero φ σ hg), ← map_mul,
    ← map_mul] at h
  rw [div_eq_div_iff (spFrac_ne_zero φ σ hf) (spFrac_ne_zero φ σ hg), ← map_mul, ← map_mul,
    genFrac_injective K σ h]

variable (K φ σ)

/-- A representation `x = f₁/f₂` of an element of `𝒪_sp` with `f̄₂ ≠ 0`. -/
theorem specRing_rep (x : specRing K φ σ) : ∃ f₁ f₂ : MvPolynomial σ 𝕀,
    MvPolynomial.map φ f₂ ≠ 0 ∧ (x : FractionRing (MvPolynomial σ K)) =
      genFrac K σ f₁ / genFrac K σ f₂ := x.2

/-- The value of the specialization map on a chosen representation. -/
def specValue (x : specRing K φ σ) : FractionRing (MvPolynomial σ Ksp) :=
  spFrac φ σ (specRing_rep K φ σ x).choose / spFrac φ σ (specRing_rep K φ σ x).choose_spec.choose

variable {K φ σ}

/-- The specialization of `x = f₁/f₂` is `f̄₁/f̄₂` for every representation. -/
theorem specValue_eq {x : specRing K φ σ} {f₁ f₂ : MvPolynomial σ 𝕀}
    (hf : MvPolynomial.map φ f₂ ≠ 0)
    (hx : (x : FractionRing (MvPolynomial σ K)) = genFrac K σ f₁ / genFrac K σ f₂) :
    specValue K φ σ x = spFrac φ σ f₁ / spFrac φ σ f₂ := by
  have h := (specRing_rep K φ σ x).choose_spec.choose_spec
  exact spFrac_div_congr h.1 hf (h.2.symm.trans hx)

variable (K φ σ)

/-- **The specialization map** `sp : 𝒪_sp → K_sp(q)`, `f₁/f₂ ↦ f̄₁/f̄₂`, a ring homomorphism. -/
def specMap : specRing K φ σ →+* FractionRing (MvPolynomial σ Ksp) where
  toFun := specValue K φ σ
  map_one' := by
    rw [specValue_eq (f₁ := 1) (f₂ := 1) (by simp) (by simp)]
    simp
  map_mul' x y := by
    obtain ⟨f₁, f₂, hf, hx⟩ := specRing_rep K φ σ x
    obtain ⟨g₁, g₂, hg, hy⟩ := specRing_rep K φ σ y
    rw [specValue_eq hf hx, specValue_eq hg hy, specValue_eq (f₁ := f₁ * g₁) (f₂ := f₂ * g₂)
      (by simpa using And.intro hf hg) (by rw [Subring.coe_mul, hx, hy, div_mul_div_comm,
        map_mul, map_mul]), map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [specValue_eq (f₁ := 0) (f₂ := 1) (by simp) (by simp)]
    simp
  map_add' x y := by
    obtain ⟨f₁, f₂, hf, hx⟩ := specRing_rep K φ σ x
    obtain ⟨g₁, g₂, hg, hy⟩ := specRing_rep K φ σ y
    rw [specValue_eq hf hx, specValue_eq hg hy,
      specValue_eq (f₁ := f₁ * g₂ + f₂ * g₁) (f₂ := f₂ * g₂) (by simpa using And.intro hf hg)
      (by rw [Subring.coe_add, hx, hy, div_add_div _ _ (genFrac_ne_zero φ σ hf)
        (genFrac_ne_zero φ σ hg)]; simp [map_add, map_mul]),
      div_add_div _ _ (spFrac_ne_zero φ σ hf) (spFrac_ne_zero φ σ hg)]
    simp [map_add, map_mul]

variable {K φ σ}

/-- `sp(f₁/f₂) = f̄₁/f̄₂`. -/
theorem specMap_eq {x : specRing K φ σ} {f₁ f₂ : MvPolynomial σ 𝕀}
    (hf : MvPolynomial.map φ f₂ ≠ 0)
    (hx : (x : FractionRing (MvPolynomial σ K)) = genFrac K σ f₁ / genFrac K σ f₂) :
    specMap K φ σ x = spFrac φ σ f₁ / spFrac φ σ f₂ :=
  specValue_eq hf hx

end Specialization

section Blocks

variable {ρ κ α R : Type*} {r : ℕ}

/-- **The block rows `P_I`** of an array `P` of `r × r` blocks, for an indexing `I` of the
block rows. -/
def blockRows (P : Matrix (ρ × Fin r) κ R) (I : α → ρ) : Matrix (α × Fin r) κ R :=
  P.submatrix (fun x => (I x.1, x.2)) id

variable {F : Type*} [Field F] [Fintype κ]

/-- **The minimum (5.16)** `min_a {min_{i,j} ν([B_{p,a}]_{ij}) + c_a}` over the block columns
`a` of an array `B` of `r × r` blocks. -/
def blockAnchorMin (ν : AddValuation F (WithTop ℝ)) (B : Matrix (ρ × Fin r) (κ × Fin r) F)
    (c : κ → ℝ) (p : ρ) : WithTop ℝ :=
  Finset.univ.inf fun a : κ =>
    (Finset.univ.inf fun ij : Fin r × Fin r => ν (B (p, ij.1) (a, ij.2))) + ↑(c a)

variable {𝕀 : Type*} [CommRing 𝕀] (K : Type*) [Field K] [Algebra 𝕀 K] [IsFractionRing 𝕀 K]
  {σ : Type*} [Fintype σ] [DecidableEq κ]

/-- **The minimum `d_p(τ)` of (5.16)** for an array `P` of `r × r` blocks over `𝕀[q]`, the
block-row indexing `A` of the anchors, the Gauss valuation `ν_τ = specGauss ord γ τ` on
`K_gen(q)` and the anchor values `c`: `d_p(τ) = min_a {min_{i,j} ν_τ([(P P_𝒜⁻¹)_{p,a}]_{ij}) +
c_a}`. -/
def anchorSpecMin (ord : AddValuation K (WithTop ℝ)) (γ : σ → ℝ)
    (P : Matrix (ρ × Fin r) (κ × Fin r) (MvPolynomial σ 𝕀)) (A : κ → ρ) (c : κ → ℝ) (τ : ℝ)
    (p : ρ) : WithTop ℝ :=
  blockAnchorMin (specGauss ord γ τ)
    (P.map (genFrac K σ) * (blockRows (P.map (genFrac K σ)) A)⁻¹) c p

end Blocks

end

end Counting.Spec
