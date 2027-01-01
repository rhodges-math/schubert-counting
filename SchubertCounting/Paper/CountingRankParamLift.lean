module

public import SchubertCounting.Paper.CountingRankParamChoose
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The determinant before specialization (the common domain with parameters)

The specialized square has an invertible matrix evaluation by the common domain, so the determinant
at that size before specialization is nonzero as well.

Let `k ≅ 𝕜(Y)`, let `y₀ ∈ K'^σ` be a point at which the coefficients of a pencil are defined,
and let `Z_i ∈ Mat_ℓ(K)`, `K ⊇ K'` finite, be an invertible evaluation of the specialized
pencil. In `L = K(Y)` the pencil over `k` evaluated at the same `Z_i` has entries defined at
`y₀`, and specializing them gives the specialized pencil at `Z_i`. Its determinant is therefore
nonzero (`Counting.isUnit_pencilAt_lift`). The entries of the `Z_i` generate a finite extension
`K₁` of `k` inside `L` (every element of the finite field `K` is a root of `X^q - X`), and the
pencil is invertible at the `Z_i` over `K₁` (`Counting.exists_lift_pencil`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix MvPolynomial

variable {𝕜 σ : Type} [Field 𝕜] {k : Type} [Field k]
  (e : k ≃+* FractionRing (MvPolynomial σ 𝕜)) {K' : Type} [Field K'] [Algebra 𝕜 K']
  (y₀ : σ → K') {K : Type} [Field K] [Algebra K' K]

variable (𝕜 σ K' K) in
/-- The constants `𝕜 → K` through `K'`. -/
noncomputable abbrev liftConst : 𝕜 →+* K := (algebraMap K' K).comp (algebraMap 𝕜 K')

variable (𝕜 σ K' K) in
/-- The extension of constants of polynomials is injective. -/
theorem liftPoly_injective :
    Function.Injective ((algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).comp
      (MvPolynomial.map (liftConst 𝕜 K' K))) := by
  have h1 := IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  have h2 := MvPolynomial.map_injective (σ := σ) _ (liftConst 𝕜 K' K).injective
  exact h1.comp h2

variable (𝕜 σ K' K) in
/-- The inclusion `𝕜(Y) → K(Y)`. -/
noncomputable def liftFrac :
    FractionRing (MvPolynomial σ 𝕜) →+* FractionRing (MvPolynomial σ K) :=
  IsFractionRing.lift (liftPoly_injective 𝕜 σ K' K)

variable (K) in
/-- The point `y₀` in `K^σ`. -/
def liftPoint : σ → K := fun v => algebraMap K' K (y₀ v)

/-- Evaluation at the lifted point. -/
theorem aeval_liftPoint (p : MvPolynomial σ 𝕜) :
    aeval (liftPoint y₀ K) (MvPolynomial.map (liftConst 𝕜 K' K) p) =
      algebraMap K' K (aeval y₀ p) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left, Algebra.algebraMap_self,
    RingHom.id_comp]
  rfl

/-- Lifted fractions defined at the point. -/
theorem liftFrac_mem {z : FractionRing (MvPolynomial σ 𝕜)} (hz : z ∈ specSub 𝕜 y₀) :
    liftFrac 𝕜 σ K' K z ∈ specSub K (liftPoint y₀ K) ∧
      ∀ h, specHom K (liftPoint y₀ K) ⟨liftFrac 𝕜 σ K' K z, h⟩ =
        algebraMap K' K (specHom 𝕜 y₀ ⟨z, hz⟩) := by
  obtain ⟨p, q, hq, hpq⟩ := hz
  have hq' : aeval (liftPoint y₀ K) (MvPolynomial.map (liftConst 𝕜 K' K) q) ≠ 0 := by
    rw [aeval_liftPoint]
    exact (map_ne_zero _).mpr hq
  have hm : liftFrac 𝕜 σ K' K z *
      algebraMap _ (FractionRing (MvPolynomial σ K)) (MvPolynomial.map (liftConst 𝕜 K' K) q) =
      algebraMap _ _ (MvPolynomial.map (liftConst 𝕜 K' K) p) := by
    have := congrArg (liftFrac 𝕜 σ K' K) hpq
    rwa [map_mul, liftFrac, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at this
  refine ⟨⟨_, _, hq', hm⟩, fun h => ?_⟩
  rw [specHom_eq _ hq' hm, specHom_eq _ hq hpq, aeval_liftPoint, aeval_liftPoint, map_div₀]

variable (σ K) in
/-- The constants `K → K(Y)`. -/
noncomputable abbrev constFrac : K →+* FractionRing (MvPolynomial σ K) :=
  (algebraMap (MvPolynomial σ K) _).comp MvPolynomial.C

/-- Constants are defined at every point. -/
theorem constFrac_mem (z : K) :
    constFrac σ K z ∈ specSub K (liftPoint y₀ K) ∧
      ∀ h, specHom K (liftPoint y₀ K) ⟨constFrac σ K z, h⟩ = z := by
  refine ⟨algebraMap_mem_specSub _, fun h => ?_⟩
  refine (specHom_algebraMap (F := K) (y₀ := liftPoint y₀ K) (MvPolynomial.C z)).trans ?_
  simp

/-- A pencil at matrices, as a sum over `Option (Fin r)` (`none` for the identity). -/
theorem pencilAt_eq_sum {F : Type*} [Field F] [Algebra k F] {r m n ℓ : ℕ}
    (B : Option (Fin r) → Matrix (Fin m) (Fin n) k) (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) F)
    (p : Fin m × Fin ℓ) (q : Fin n × Fin ℓ) :
    pencilAt B Z p q = ∑ j : Option (Fin r), algebraMap k F (B j p.1 q.1) *
      Option.elim j ((1 : Matrix (Fin ℓ) (Fin ℓ) F) p.2 q.2) (fun i => Z i p.2 q.2) := by
  rw [Fintype.sum_option]
  rfl

/-- **The determinant before specialization**, and a finite extension of `k` carrying the
evaluation: if the specialized pencils are invertible at `Z_i ∈ Mat_ℓ(K)` (`K ⊇ K'` finite),
the pencils over `k` are invertible at the same matrices over a finite extension of `k`. -/
theorem exists_lift_pencil [Finite K] {r : ℕ} {κ : Type} {m : κ → ℕ}
    (B : (t : κ) → Option (Fin r) → Matrix (Fin (m t)) (Fin (m t)) k)
    (hO : ∀ t j x y, B t j x y ∈ specComap e y₀) {ℓ : ℕ} (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K)
    (hZ : ∀ t, IsUnit (pencilAt (specPencil _ (specComp e y₀) (B t) (hO t)) Z)) :
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra k K₁) (_ : FiniteDimensional k K₁)
      (Z₁ : Fin r → Matrix (Fin ℓ) (Fin ℓ) K₁), ∀ t, IsUnit (pencilAt (B t) Z₁) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  set L := FractionRing (MvPolynomial σ K)
  let _ : Algebra k L := ((liftFrac 𝕜 σ K' K).comp e.toRingHom).toAlgebra
  set S := specSub K (liftPoint y₀ K)
  set c := constFrac σ K
  set ZL : Fin r → Matrix (Fin ℓ) (Fin ℓ) L := fun i => (Z i).map c
  have hk : ∀ {b : k} (hb : b ∈ specComap e y₀), algebraMap k L b ∈ S ∧
      ∀ h, specHom K (liftPoint y₀ K) ⟨algebraMap k L b, h⟩ =
        algebraMap K' K (specComp e y₀ ⟨b, hb⟩) := fun hb => liftFrac_mem y₀ hb
  have hw : ∀ (p q : Fin ℓ) (j : Option (Fin r)),
      Option.elim j ((1 : Matrix (Fin ℓ) (Fin ℓ) L) p q) (fun i => ZL i p q) =
        c (Option.elim j ((1 : Matrix (Fin ℓ) (Fin ℓ) K) p q) (fun i => Z i p q)) := by
    intro p q j
    cases j with
    | none => by_cases h : p = q <;> simp [Matrix.one_apply, h]
    | some i => rfl
  have hdet : ∀ t, (pencilAt (B t) ZL).det ≠ 0 := by
    intro t
    have hmem : ∀ p q, pencilAt (B t) ZL p q ∈ S := fun p q => by
      rw [pencilAt_eq_sum]
      exact sum_mem fun j _ => mul_mem (hk (hO t j _ _)).1 (by rw [hw]; exact
        (constFrac_mem y₀ _).1)
    let MS : Matrix _ _ S := Matrix.of fun p q => ⟨_, hmem p q⟩
    have hval : MS.map S.subtype = pencilAt (B t) ZL := rfl
    have hspec : MS.map (specHom K (liftPoint y₀ K)) =
        pencilAt (specPencil _ (specComp e y₀) (B t) (hO t)) Z := by
      ext p q
      have e1 : MS p q = ∑ j : Option (Fin r), (⟨_, (hk (hO t j p.1 q.1)).1⟩ : S) *
          ⟨_, (constFrac_mem y₀ (Option.elim j ((1 : Matrix (Fin ℓ) (Fin ℓ) K) p.2 q.2)
            (fun i => Z i p.2 q.2))).1⟩ := by
        apply Subtype.ext
        simp only [MS, Matrix.of_apply, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
        rw [pencilAt_eq_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hw]
      rw [Matrix.map_apply, e1, map_sum, pencilAt_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, (hk (hO t j p.1 q.1)).2, (constFrac_mem y₀ _).2]
      cases j <;> rfl
    have h1 : specHom K (liftPoint y₀ K) MS.det ≠ 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hspec]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (hZ t)).ne_zero
    have h2 : MS.det ≠ 0 := fun h => h1 (by rw [h, map_zero])
    rw [← hval, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h => h2 (Subtype.ext h)
  set K₁ := IntermediateField.adjoin k (Set.range c)
  have hint : ∀ z : K, IsIntegral k (c z) := by
    intro z
    refine ⟨Polynomial.X ^ Fintype.card K - Polynomial.X, Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X]; exact_mod_cast Fintype.one_lt_card), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, ← map_pow,
      FiniteField.pow_card, sub_self]
  have hfd : FiniteDimensional k K₁ := IntermediateField.finiteDimensional_adjoin fun x hx => by
    obtain ⟨z, rfl⟩ := hx
    exact hint z
  let Z₁ : Fin r → Matrix (Fin ℓ) (Fin ℓ) K₁ := fun i =>
    (Z i).map fun z => ⟨c z, IntermediateField.subset_adjoin k _ ⟨z, rfl⟩⟩
  refine ⟨K₁, inferInstance, inferInstance, hfd, Z₁, fun t => ?_⟩
  have hmap : (pencilAt (B t) Z₁).map K₁.val = pencilAt (B t) ZL := by
    ext p q
    rw [Matrix.map_apply, pencilAt_eq_sum, pencilAt_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, AlgHom.commutes]
    cases j with
    | none =>
      by_cases h : p.2 = q.2
      · simp [Matrix.one_apply, h]
        rfl
      · simp [h]
    | some i => rfl
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  apply hdet t
  rw [← hmap, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

end Counting
