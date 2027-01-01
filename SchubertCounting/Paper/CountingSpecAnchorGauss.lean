module

public import SchubertCounting.Paper.CountingSpecLinear
public import SchubertCounting.Paper.CountingSpecGauss
public import SchubertCounting.Paper.CountingConsistencyFieldTest
public import SchubertCounting.Paper.CountingCharTwoScalarMinGraph

/-! # Consistency over an arbitrary field through the Gauss valuation

Proposition 5.5 over an arbitrary field `K`, and the definition after it. `IsConsistentOver`
reads the anchor valuation test off the monomials of `N_p` and `Δ` that survive in `K`; here it
is identified with the test for the Gauss valuation `ν = lexGauss` on `K(q,t)`, trivial on `K`
with `ν(q) = Val_ω(L)` and `ν(t_a) = ω_a`.

* `incFrac K`, `hatInc K L`: `Inc(q)` and `Inc^(q) = Inc(q) Inc_𝒜(q)⁻¹` over `K(q)`.
* `psiAnchor K L`: the coordinates `Ψ_𝒜(q,t)_p = (Inc^(q) t)_p` in `K(q,t)`.
* `isConsistentOver_iff_anchorValuation`: **Proposition 5.5** over `K`, (5.6): consistency over
  `K` is `det Inc_𝒜(q) ≠ 0` over `K` and `ν(Ψ_𝒜(q,t)_p) = ω_p` for every `p`.
* `isConsistentOver_iff_min`: the same with `ν(Ψ_𝒜(q,t)_p) = min_a {ν(Inc^(q)_{p,a}) + ω_a}`.
* `isConsistentOver_congr_field`: **Proposition 5.5**, invariance under `K ⊆ F`.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Matrix Finset GaussSeries BruhatIntervals.TypeA

noncomputable section

section Inverse

variable {F F' ι : Type*} [Field F] [Field F'] [Fintype ι] [DecidableEq ι]

/-- A field homomorphism commutes with the inverse of a square matrix. -/
theorem map_inv_field (f : F →+* F') (B : Matrix ι ι F) : (B⁻¹).map f = (B.map f)⁻¹ := by
  by_cases hB : IsUnit B.det
  · refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hB, Matrix.map_one _ f.map_zero f.map_one]
  · have hB' : ¬ IsUnit (B.map f).det := by
      have hd : (B.map f).det = f B.det := (f.map_det B).symm
      rw [hd, isUnit_iff_ne_zero, map_ne_zero_iff _ f.injective, ← isUnit_iff_ne_zero]
      exact hB
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hB, Matrix.nonsing_inv_apply_not_isUnit _ hB',
      Matrix.map_zero _ f.map_zero]

end Inverse

variable (K : Type*) [Field K] {n : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- The map `ℤ[q] → K(q)`. -/
abbrev intFrac (σ : Type*) : MvPolynomial σ ℤ →+* FractionRing (MvPolynomial σ K) :=
  (algebraMap _ _).comp (MvPolynomial.map (Int.castRingHom K))

/-- **`Inc(q)` over `K(q)`.** -/
def incFrac :
    Matrix (LowerPos n) (AllowedPos z) (FractionRing (MvPolynomial (Fin (numParams a a' z)) K)) :=
  (formalMatZ a a' z).map (intFrac K _)

/-- **`Inc^(q) = Inc(q) Inc_𝒜(q)⁻¹`** over `K(q)`. -/
def hatInc (L : Label n (numParams a a' z)) :
    Matrix (LowerPos n) (AllowedPos z) (FractionRing (MvPolynomial (Fin (numParams a a' z)) K)) :=
  incFrac K a a' z * ((incFrac K a a' z).submatrix (anchorRows z L) id)⁻¹

/-- **The coordinates `Ψ_𝒜(q,t)_p = ∑_a Inc^(q)_{p,a} t_a`** of the incidence morphism in anchor
coordinates, in `K(q,t)`. -/
def psiAnchor (L : Label n (numParams a a' z)) (p : LowerPos n) :
    FractionRing (MvPolynomial (ScalarGraphVar a a' z) K) :=
  ∑ j, inlFrac K _ _ (hatInc K a a' z L p j) * anchorVar j

variable {K a a' z}

/-- The incidence matrix of the scalar graph in `K(q,t)` is `Inc(q)` included from `K(q)`. -/
theorem scalarGraphInc_map :
    (scalarGraphInc a a' z).map (scalarIntegralGraphMap (F := K) a a' z) =
      (incFrac K a a' z).map (inlFrac K _ _) := by
  ext e f
  simp only [Matrix.map_apply, scalarGraphInc, incFrac, scalarIntegralGraphMap, intFrac,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_rename, inlFrac_algebraMap]

/-- By Cramer's rule, `Ψ_𝒜(q,t)_p = N_p/Δ`. -/
theorem psiAnchor_eq (L : Label n (numParams a a' z)) (p : LowerPos n) :
    psiAnchor K a a' z L p = scalarIntegralGraphMap (F := K) a a' z (scalarGraphNum a a' z L p) /
      scalarIntegralGraphMap (F := K) a a' z (scalarGraphDen a a' z L) := by
  let φ := scalarIntegralGraphMap (F := K) a a' z
  have hc := congrFun (scalar_graph_cramer φ (scalarGraphInc a a' z) (anchorRows z L)
    (fun f => X (Sum.inr f))) p
  change _ = φ (((scalarGraphInc a a' z * ((scalarGraphInc a a' z).submatrix
    (anchorRows z L) id).adjugate) *ᵥ fun f => X (Sum.inr f)) p) /
      φ ((scalarGraphInc a a' z).submatrix (anchorRows z L) id).det
  rw [← hc, scalarGraphInc_map, Matrix.submatrix_map, ← map_inv_field, ← Matrix.map_mul]
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply, psiAnchor,
    hatInc, φ, scalarIntegralGraphMap, RingHom.comp_apply, MvPolynomial.map_X]

/-- The anchor determinant in `K(q,t)` is `det Inc_𝒜(q)` included from `K(q)`. -/
theorem scalarGraphDen_map (L : Label n (numParams a a' z)) :
    scalarIntegralGraphMap (F := K) a a' z (scalarGraphDen a a' z L) =
      inlFrac K _ _ ((incFrac K a a' z).submatrix (anchorRows z L) id).det := by
  rw [scalarGraphDen, RingHom.map_det, RingHom.map_det]
  congr 1
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← Matrix.submatrix_map,
    ← Matrix.submatrix_map, scalarGraphInc_map]

end

section Consistency

variable (K : Type*) [Field K] {b : ℕ}

private theorem intFrac_ne_zero_iff {σ : Type*} (P : MvPolynomial σ ℤ) :
    intFrac K σ P ≠ 0 ↔ (P.map (Int.castRingHom K)).support.Nonempty := by
  rw [support_nonempty, intFrac, RingHom.comp_apply, ne_eq, ne_eq,
    map_eq_zero_iff _ (IsFractionRing.injective _ _)]

private theorem lexGauss_intFrac {σ : Type*} [Fintype σ] (c : σ → Fin b → ℚ)
    (P : MvPolynomial σ ℤ) (hP : (P.map (Int.castRingHom K)).support.Nonempty) :
    lexGauss c (intFrac K σ P) = ↑(toLex (lexLeastCost _ hP (gaussCosts c))) := by
  rw [intFrac, RingHom.comp_apply, lexGauss_algebraMap, lexLeastCost, toLex_ofLex,
    Finset.coe_inf']
  rfl

/-- The support test over `K` is the Gauss valuation test: `Δ ≠ 0` over `K` and
`ν(N_i/Δ) = values_i` for the Gauss valuation on `K(z)` trivial on `K`. -/
theorem fieldLexGraphTest_iff_lexGauss {σ ι : Type*} [Fintype σ] (c : σ → Fin b → ℚ)
    (N : ι → MvPolynomial σ ℤ) (D : MvPolynomial σ ℤ) (values : ι → Fin b → ℚ) :
    fieldLexGraphTest K c N D values ↔ intFrac K σ D ≠ 0 ∧
      ∀ i, lexGauss c (intFrac K σ (N i) / intFrac K σ D) = ↑(toLex (values i)) := by
  unfold fieldLexGraphTest supportLexGraphTest
  constructor
  · rintro ⟨hd, hn, h⟩
    refine ⟨(intFrac_ne_zero_iff K D).mpr hd, fun i => ?_⟩
    rw [AddValuation.map_div, lexGauss_intFrac K c _ (hn i), lexGauss_intFrac K c _ hd,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub, ← h i]
    rfl
  · rintro ⟨hd, h⟩
    have hd' := (intFrac_ne_zero_iff K D).mp hd
    have hn (i : ι) : ((N i).map (Int.castRingHom K)).support.Nonempty := by
      rw [← intFrac_ne_zero_iff]
      intro h0
      have hi := h i
      rw [h0, zero_div, AddValuation.map_zero] at hi
      exact WithTop.top_ne_coe hi
    refine ⟨hd', hn, fun i => ?_⟩
    have hi := h i
    rw [AddValuation.map_div, lexGauss_intFrac K c _ (hn i), lexGauss_intFrac K c _ hd',
      ← WithTop.LinearOrderedAddCommGroup.coe_sub] at hi
    exact toLex_inj.mp (WithTop.coe_injective hi)

variable {n : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "a₁" => Fin.revPerm * u
local notation "a₂" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Lbl" => Label n (numParams a₁ a₂ ζ)

/-- **Proposition 5.5 over `K` and (5.6).** A label `L` with anchor set `𝒜` is consistent over
`K` exactly when `det Inc_𝒜(q)` is a nonzero polynomial over `K` and
`ν(Ψ_𝒜(q,t)_p) = ω_p` for every lower triangular position `p`, for the Gauss valuation `ν` on
`K(q,t)` trivial on `K` with `ν(q) = Val_ω(L)` and `ν(t_a) = ω_a`. -/
theorem isConsistentOver_iff_anchorValuation (ω : LowerPos n → Fin b → ℚ) (L : Lbl) :
    IsConsistentOver u v w K ω L ↔
      ((incFrac K a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det ≠ 0 ∧
        ∀ p, lexGauss (Sum.elim (L.values ω) (ω ∘ anchorRows ζ L)) (psiAnchor K a₁ a₂ ζ L p) =
          ↑(toLex (ω p)) := by
  unfold IsConsistentOver
  rw [fieldLexGraphTest_iff_lexGauss]
  refine and_congr ?_ (forall_congr' fun p => by rw [psiAnchor_eq]; rfl)
  change scalarIntegralGraphMap (F := K) a₁ a₂ ζ (scalarGraphDen a₁ a₂ ζ L) ≠ 0 ↔ _
  rw [scalarGraphDen_map, ne_eq, ne_eq, map_eq_zero_iff _ inlFrac_injective]

/-- Consistency over `K` through the minima: `det Inc_𝒜(q) ≠ 0` over `K` and
`min_a {ν(Inc^(q)_{p,a}) + ω_a} = ω_p` for every `p`, for the Gauss valuation `ν` on `K(q)`
trivial on `K` with `ν(q) = Val_ω(L)`. -/
theorem isConsistentOver_iff_min (ω : LowerPos n → Fin b → ℚ) (L : Lbl) :
    IsConsistentOver u v w K ω L ↔
      ((incFrac K a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det ≠ 0 ∧
        ∀ p, (univ.inf fun j => lexGauss (L.values ω) (hatInc K a₁ a₂ ζ L p j) +
          ↑(toLex (ω (anchorRows ζ L j)))) = ↑(toLex (ω p)) := by
  rw [isConsistentOver_iff_anchorValuation]
  refine and_congr Iff.rfl (forall_congr' fun p => ?_)
  have hc : (toLex ∘ Sum.elim (L.values ω) (ω ∘ anchorRows ζ L)) =
      Sum.elim (toLex ∘ L.values ω) (toLex ∘ ω ∘ anchorRows ζ L) := by
    funext x
    cases x <;> rfl
  rw [lexGauss, hc, psiAnchor, weightedGaussFrac_linear]
  rfl

/-- **Proposition 5.5, invariance under field extensions.** For a field extension `K ⊆ F`, a
label is consistent over `K` if and only if it is consistent over `F`: the determinant is
nonzero over `K` exactly when it is over `F`, and extending the field of constants preserves the
monomials of every polynomial and their valuations. -/
theorem isConsistentOver_congr_field (F : Type*) [Field F] [Algebra K F]
    (ω : LowerPos n → Fin b → ℚ) (L : Lbl) :
    IsConsistentOver u v w K ω L ↔ IsConsistentOver u v w F ω L := by
  have hs (P : MvPolynomial (ScalarGraphVar a₁ a₂ ζ) ℤ) :
      (P.map (Int.castRingHom F)).support = (P.map (Int.castRingHom K)).support := by
    rw [show Int.castRingHom F = (algebraMap K F).comp (Int.castRingHom K) from
      RingHom.ext_int _ _, ← MvPolynomial.map_map,
      support_map_of_injective _ (algebraMap K F).injective]
  unfold IsConsistentOver fieldLexGraphTest
  simp only [hs]

end Consistency

end Counting.Spec
