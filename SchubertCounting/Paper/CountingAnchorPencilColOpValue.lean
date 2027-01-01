module

public import SchubertCounting.Paper.CountingAnchorPencilColBlocks
public import SchubertCounting.Paper.CountingSpecLinear

/-!
# The valuation of `Ψ^(h)_𝒜` at the generic point of Proposition 5.36

By (5.35), `vec(Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)_p) = Σ_a C_{p,a} vec(T_a)` with `C = 𝐌 (𝐌_𝒜)⁻¹` over
`K(q, 𝐗, 𝐘)`. Each coordinate is a linear form in the distinct indeterminates `(T_a)_{kl}`, of
value `ω_a`, so its valuation is the least value `ν(C_{(p,ij),(a,kl)}) + ω_a` of a term.

* `toOp_eq`, `genT_eq`: `K(q, 𝐗, 𝐘, T)` as `K(q, 𝐗, 𝐘)` with the entries of the `T_a` adjoined.
* `colMin`: `min_a {ν_min(C_{p,a}) + ω_a}`.
* `opPsi_value`: the minimum valuation of the entries of `Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)_p` is `colMin`.
-/

@[expose] public section

namespace Counting.AnchorColumn

open Matrix MvPolynomial Incidence OpTransfer CentralMultivar GaussSeries SkewFields
  VectorValuation OrderPrice BruhatIntervals.TypeA Finset

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K] (h : ℕ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ
local notation "Te" => AllowedPos ζ × (Fin h × Fin h)
local notation "Lbl" => Label n d

/-- The indeterminates of `K(q, 𝐗, 𝐘, T)`: those of `K(q, 𝐗, 𝐘)`, then the entries of the
`T_a`. -/
def opSplit : BaseVar u v w h ⊕ Te ≃ OpVar u v w h where
  toFun := Sum.elim (inclOp u v w h) fun c => .inr (.inr (.inr c))
  invFun
    | .inl x => .inl (.inr (.inl x))
    | .inr (.inl y) => .inl (.inr (.inr y))
    | .inr (.inr (.inl i)) => .inl (.inl i)
    | .inr (.inr (.inr c)) => .inr c
  left_inv := by rintro ((i | x | y) | c) <;> rfl
  right_inv := by rintro (x | y | i | c) <;> rfl

/-- `K(q, 𝐗, 𝐘)(T) ≅ K(q, 𝐗, 𝐘, T)`. -/
def opIso : FractionRing (MvPolynomial (BaseVar u v w h ⊕ Te) K) →+* opField u v w h K :=
  renameFrac (opSplit u v w h).injective

/-- The inclusion `K(q, 𝐗, 𝐘) → K(q, 𝐗, 𝐘, T)` is `K(q, 𝐗, 𝐘) → K(q, 𝐗, 𝐘)(T)`. -/
theorem toOp_eq (x : BaseField u v w K h) :
    toOp u v w K h x = opIso u v w K h (Spec.inlFrac K (BaseVar u v w h) Te x) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (BaseVar u v w h) K) x
  rw [map_div₀, map_div₀, map_div₀, toOp, renameFrac_algebraMap, renameFrac_algebraMap,
    Spec.inlFrac_algebraMap, Spec.inlFrac_algebraMap, opIso, renameFrac_algebraMap,
    renameFrac_algebraMap, rename_rename, rename_rename]
  rfl

/-- The entries of the generic `T_a` are the adjoined indeterminates. -/
theorem genT_eq (c : Te) :
    genT u v w h K c.1 c.2.1 c.2.2 =
      opIso u v w K h (Spec.anchorVar (K := K) (σ := BaseVar u v w h) c) := by
  rw [opIso, renameFrac_algebraMap, rename_X]
  rfl

/-- A field homomorphism commutes with the inverse of a square matrix. -/
theorem map_inv_matrix {ι F F' : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Field F']
    (f : F →+* F') (B : Matrix ι ι F) : (B⁻¹).map f = (B.map f)⁻¹ := by
  by_cases hB : IsUnit B.det
  · refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hB, Matrix.map_one _ f.map_zero f.map_one]
  · have hB' : ¬ IsUnit (B.map f).det := by
      have hd : (B.map f).det = f B.det := (f.map_det B).symm
      rw [hd, isUnit_iff_ne_zero, map_ne_zero_iff _ f.injective, ← isUnit_iff_ne_zero]
      exact hB
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hB, Matrix.nonsing_inv_apply_not_isUnit _ hB',
      Matrix.map_zero _ f.map_zero]

/-- `C = 𝐌 (𝐌_𝒜)⁻¹` at the generic point of Proposition 5.36 is the image of `C` over
`K(q, 𝐗, 𝐘)`. -/
theorem opC_gen (L : Lbl) :
    opIncidence α α′ ζ (genQ u v w h K) (genX u v w h K) (genY u v w h K) *
        (opAnchor α α′ ζ L (genQ u v w h K) (genX u v w h K) (genY u v w h K))⁻¹ =
      (baseC u v w K h L).map (toOp u v w K h) := by
  rw [opIncidence_gen, opAnchor_gen, ← map_inv_matrix, baseC, Matrix.map_mul]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- **`min_a {ν_min(C_{p,a}) + ω_a}`** for a valuation `ν` of `K(q, 𝐗, 𝐘)` and values `ω_a`
attached to the allowed positions. -/
def colMin (ν : AddValuation (BaseField u v w K h) (WithTop Γ)) (W : AllowedPos ζ → Γ)
    (L : Lbl) (p : LowerPos n) : WithTop Γ :=
  univ.inf fun t : (Fin h × Fin h) × Te => ν (baseC u v w K h L (p, t.1) t.2) + ↑(W t.2.1)

variable {b : ℕ}

/-- The valuation of Proposition 5.36 restricted to `K(q, 𝐗, 𝐘)`: trivial on `K` and on the
entries of `𝐗, 𝐘`, with `ν(q) = Val_ω(L)`. -/
def baseGauss (ω : LowerPos n → Fin b → ℚ) (L : Lbl) :
    AddValuation (BaseField u v w K h) (WithTop (Lex (Fin b → ℚ))) :=
  Spec.lexGauss (Sum.elim (L.values ω) 0)

/-- **The valuation of `Ψ^(h)_𝒜` at the generic point.** The least valuation of an entry of
`Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)_p` is `min_a {ν_min(C_{p,a}) + ω_a}`. -/
theorem opPsi_value (ω : LowerPos n → Fin b → ℚ) (L : Lbl) (p : LowerPos n) :
    (univ.inf fun ij : Fin h × Fin h => Spec.lexGauss (opCosts u v w h ω L)
      (opPsi α α′ ζ L (genQ u v w h K) (genX u v w h K) (genY u v w h K) (genT u v w h K) p
        ij.1 ij.2)) =
      colMin u v w K h (baseGauss u v w K h ω L) (fun f => toLex (ω (anchorRows ζ L f))) L p := by
  let W : BaseVar u v w h → Lex (Fin b → ℚ) := toLex ∘ Sum.elim (L.values ω) 0
  let T : Te → Lex (Fin b → ℚ) := fun c => toLex (ω (anchorRows ζ L c.1))
  have hcost : (toLex ∘ opCosts u v w h ω L) ∘ opSplit u v w h = Sum.elim W T := by
    funext x
    rcases x with (i | x | y) | c <;> rfl
  have hent (ij : Fin h × Fin h) :
      opPsi α α′ ζ L (genQ u v w h K) (genX u v w h K) (genY u v w h K) (genT u v w h K) p
        ij.1 ij.2 = opIso u v w K h (∑ c : Te, Spec.inlFrac K (BaseVar u v w h) Te
          (baseC u v w K h L (p, ij) c) * Spec.anchorVar c) := by
    have e := congrFun (vec_opPsi α α′ ζ L (genQ u v w h K) (genX u v w h K) (genY u v w h K)
      (genT u v w h K)) (p, ij)
    change opPsi α α′ ζ L (genQ u v w h K) (genX u v w h K) (genY u v w h K) (genT u v w h K) p
      ij.1 ij.2 = _ at e
    rw [e, opC_gen, mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, Matrix.map_apply, toOp_eq, ← genT_eq]
    rfl
  have hu : (univ : Finset ((Fin h × Fin h) × Te)) = univ ×ˢ univ :=
    Finset.univ_product_univ.symm
  rw [colMin, hu, Finset.inf_product_left]
  refine Finset.inf_congr rfl fun ij _ => ?_
  rw [hent, opIso, Spec.lexGauss, weightedGaussFrac_renameFrac, hcost,
    Spec.weightedGaussFrac_linear]
  rfl

end

end Counting.AnchorColumn
