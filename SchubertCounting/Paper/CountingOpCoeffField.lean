module

public import SchubertCounting.Paper.CountingAnchorPencilColOpValue

/-! # The field `K(𝐗, 𝐘)(q)` of Proposition 5.36

Let `K(𝐗, 𝐘)` be the rational function field over `K` in the entries of the generic matrices
`𝐗_1, …, 𝐗_{ℓ(v)}` and `𝐘_1, …, 𝐘_{ℓ(u)}`, and `K(𝐗, 𝐘)(q)` the rational function field over it
in `q`. Proposition 5.36 is stated for `P = 𝓜` at the generic `q, 𝐗, 𝐘` in this field, with the
Gauss valuation `ν` trivial on `K(𝐗, 𝐘)` and `[ν(q_i)]_i = Q_{ω,L}`.

Splitting the indeterminates of `K(q, 𝐗, 𝐘)` (`AnchorColumn.BaseField`) into the central `q`
and the constants `𝐗, 𝐘` identifies `K(q, 𝐗, 𝐘)` with `K(𝐗, 𝐘)(q)` (`toCoeff`). It carries `𝓜`,
`𝓜_𝒜` and `P P_𝒜⁻¹` over `K(q, 𝐗, 𝐘)` to the corresponding matrices over `K(𝐗, 𝐘)(q)`, and the
Gauss valuation of `K(q, 𝐗, 𝐘)` with values `Q_{ω,L}` on `q` and `0` on `𝐗, 𝐘` to `ν`.

* `CoeffField`, `coeffQ`, `coeffX`, `coeffY`: `K(𝐗, 𝐘)(q)` and the generic `q, 𝐗, 𝐘`.
* `coeffGauss`: the Gauss valuation `ν`.
* `opCoeff`: `P P_𝒜⁻¹` for `P = 𝓜`.
* `isUnit_coeffAnchor_iff`: `P_𝒜` is invertible over `K(𝐗, 𝐘)(q)` exactly when `𝓜_𝒜` is
  invertible at the generic point `(q, 𝐗, 𝐘, T)`.
* `coeffGauss_opCoeff`: the valuations of the entries of `P P_𝒜⁻¹`.
-/

@[expose] public section

namespace Counting.OpTransfer

open Matrix MvPolynomial Incidence CentralMultivar GaussSeries SkewFields OrderPrice
  AnchorColumn BruhatIntervals.TypeA

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K] (h : ℕ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "d" => numParams α α′ ζ
local notation "TV" => TensorVars (Fin g) (Fin r) h h
local notation "TF" => TensorGenField K (Fin g) (Fin r) h h

/-- **The field `K(𝐗, 𝐘)(q)`**: central fractions in `q` over the rational function field
`K(𝐗, 𝐘)` in the entries of the generic matrices. -/
abbrev CoeffField := Frac TF (Fin d)

/-- The generic `q_i` in `K(𝐗, 𝐘)(q)`. -/
def coeffQ (i : Fin d) : CoeffField u v w K h :=
  ofPoly (AddMonoidAlgebra.single (Finsupp.single i 1) 1)

/-- The generic `𝐗_i`, with entries in `K(𝐗, 𝐘)`. -/
def coeffX (i : Fin g) : Matrix (Fin h) (Fin h) (CoeffField u v w K h) :=
  (tensorGenericFirst K g r h h i).map constantFraction

/-- The generic `𝐘_j`, with entries in `K(𝐗, 𝐘)`. -/
def coeffY (j : Fin r) : Matrix (Fin h) (Fin h) (CoeffField u v w K h) :=
  (tensorGenericSecond K g r h h j).map constantFraction

variable {b : ℕ}

/-- **The Gauss valuation `ν` of Proposition 5.36**: trivial on `K(𝐗, 𝐘)`, with
`[ν(q_i)]_i = Q_{ω,L}`. -/
def coeffGauss (ω : LowerPos n → Fin b → ℚ) (L : Label n d) :
    AddValuation (CoeffField u v w K h) (WithTop (Lex (Fin b → ℚ))) :=
  fractionGaussValue (gaussCosts (toLex ∘ L.values ω))

/-- **`P P_𝒜⁻¹`** for `P = 𝓜` at the generic `q, 𝐗, 𝐘` of `K(𝐗, 𝐘)(q)`. -/
def opCoeff (L : Label n d) :
    Matrix (LowerPos n × (Fin h × Fin h)) (AllowedPos ζ × (Fin h × Fin h))
      (CoeffField u v w K h) :=
  opIncidence α α′ ζ (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h) *
    (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h))⁻¹

/-- The identification `K(q, 𝐗, 𝐘) → K(𝐗, 𝐘)(q)`: `q` goes to central indeterminates and the
entries of `𝐗, 𝐘` to constants. -/
def toCoeff : BaseField u v w K h →+* CoeffField u v w K h :=
  splitFrac (K := K) (σ := Fin d) (τ := TV) (qIdx := id) Function.injective_id

/-- `q_i ↦ q_i`. -/
theorem toCoeff_baseQ (i : Fin d) :
    toCoeff u v w K h (baseQ u v w K h i) = coeffQ u v w K h i := by
  rw [toCoeff, baseQ, splitFrac_algebraMap, splitPoly_X_inl, rename_X]
  rfl

private theorem toCoeff_entry (x : TV) :
    toCoeff u v w K h (algebraMap (MvPolynomial (BaseVar u v w h) K) _ (X (Sum.inr x))) =
      constantFraction (algebraMap (MvPolynomial TV K) TF (X x)) := by
  rw [toCoeff, splitFrac_algebraMap, splitPoly_X_inr, rename_C]
  rfl

/-- `𝐗_i ↦ 𝐗_i`. -/
theorem toCoeff_baseX (i : Fin g) :
    (baseX u v w K h i).map (toCoeff u v w K h) = coeffX u v w K h i := by
  ext b c
  rw [Matrix.map_apply, baseX, toCoeff_entry]
  rfl

/-- `𝐘_j ↦ 𝐘_j`. -/
theorem toCoeff_baseY (j : Fin r) :
    (baseY u v w K h j).map (toCoeff u v w K h) = coeffY u v w K h j := by
  ext b c
  rw [Matrix.map_apply, baseY, toCoeff_entry]
  rfl

/-- `𝓜` over `K(𝐗, 𝐘)(q)` is the image of `𝓜` over `K(q, 𝐗, 𝐘)`, entry by entry. -/
theorem opIncidence_coeff (x : LowerPos n × (Fin h × Fin h))
    (y : AllowedPos ζ × (Fin h × Fin h)) :
    opIncidence α α′ ζ (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h) x y =
      toCoeff u v w K h (baseIncidence u v w K h x y) := by
  have hmap := opIncidence_map (S := CoeffField u v w K h) α α′ ζ (baseQ u v w K h)
    (baseX u v w K h) (baseY u v w K h) (toCoeff u v w K h)
  have e := congrFun (congrFun hmap x) y
  rw [Matrix.map_apply] at e
  refine Eq.trans ?_ e.symm
  congr 1
  · funext i
    exact (toCoeff_baseQ u v w K h i).symm
  · funext i
    exact (toCoeff_baseX u v w K h i).symm
  · funext j
    exact (toCoeff_baseY u v w K h j).symm

/-- `𝓜` over `K(𝐗, 𝐘)(q)` is the image of `𝓜` over `K(q, 𝐗, 𝐘)`. -/
theorem opIncidence_coeff_eq :
    opIncidence α α′ ζ (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h) =
      (baseIncidence u v w K h).map (toCoeff u v w K h) :=
  Matrix.ext fun x y => opIncidence_coeff u v w K h x y

/-- `P_𝒜` over `K(𝐗, 𝐘)(q)` is the image of `𝓜_𝒜` over `K(q, 𝐗, 𝐘)`. -/
theorem opAnchor_coeff (L : Label n d) :
    opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h) =
      (baseAnchor u v w K h L).map (toCoeff u v w K h) :=
  Matrix.ext fun _ y => opIncidence_coeff u v w K h _ y

/-- **`P_𝒜` is invertible over `K(𝐗, 𝐘)(q)`** exactly when `𝓜_𝒜` is invertible at the generic
point `(q, 𝐗, 𝐘, T)`. -/
theorem isUnit_coeffAnchor_iff (L : Label n d) :
    IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)) ↔
      IsUnit (opAnchor α α′ ζ L (genQ u v w h K) (genX u v w h K) (genY u v w h K)) := by
  rw [opAnchor_coeff, isUnit_baseAnchor_iff_gen]
  exact isUnit_matrix_map_divisionRing (toCoeff u v w K h) _

/-- `toCoeff` commutes with the inverse of an invertible square matrix. -/
private theorem inv_map_toCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι (BaseField u v w K h)) (hB : IsUnit B) :
    (B.map (toCoeff u v w K h))⁻¹ = (B⁻¹).map (toCoeff u v w K h) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hB),
    Matrix.map_one _ (toCoeff u v w K h).map_zero (toCoeff u v w K h).map_one]

/-- When `P_𝒜` is invertible, `P P_𝒜⁻¹` over `K(𝐗, 𝐘)(q)` is the image of `C = 𝓜 (𝓜_𝒜)⁻¹`
over `K(q, 𝐗, 𝐘)`. -/
theorem opCoeff_eq (L : Label n d)
    (hU : IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h))) :
    opCoeff u v w K h L = (baseC u v w K h L).map (toCoeff u v w K h) := by
  have hB : IsUnit (baseAnchor u v w K h L) := by
    rw [opAnchor_coeff] at hU
    exact (isUnit_matrix_map_divisionRing (toCoeff u v w K h) _).1 hU
  rw [opCoeff, opIncidence_coeff_eq, opAnchor_coeff, inv_map_toCoeff u v w K h _ hB, baseC,
    Matrix.map_mul]

/-- The Gauss valuation `ν` restricts to the Gauss valuation of `K(q, 𝐗, 𝐘)` trivial on `K` with
values `Q_{ω,L}` on `q` and `0` on the entries of `𝐗, 𝐘`. -/
theorem coeffGauss_toCoeff (ω : LowerPos n → Fin b → ℚ) (L : Label n d)
    (x : BaseField u v w K h) :
    coeffGauss u v w K h ω L (toCoeff u v w K h x) = baseGauss u v w K h ω L x := by
  rw [coeffGauss, toCoeff, fractionGaussValue_splitFrac, baseGauss, Spec.lexGauss]
  congr 2

/-- **The valuations of the entries of `P P_𝒜⁻¹`** are those of the entries of
`C = 𝓜 (𝓜_𝒜)⁻¹` over `K(q, 𝐗, 𝐘)`, when `P_𝒜` is invertible. -/
theorem coeffGauss_opCoeff (ω : LowerPos n → Fin b → ℚ) (L : Label n d)
    (hU : IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)))
    (x : LowerPos n × (Fin h × Fin h)) (y : AllowedPos ζ × (Fin h × Fin h)) :
    coeffGauss u v w K h ω L (opCoeff u v w K h L x y) =
      baseGauss u v w K h ω L (baseC u v w K h L x y) := by
  rw [opCoeff_eq u v w K h L hU, Matrix.map_apply, coeffGauss_toCoeff]

end

end Counting.OpTransfer
