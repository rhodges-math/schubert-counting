module

public import SchubertCounting.Paper.CountingLatticeIncidence
public import SchubertCounting.Paper.CountingLatticeSquareLabel
public import SchubertCounting.Paper.CountingLatticeDetBound
public import SchubertCounting.Paper.CountingLatticeFinite
public import SchubertCounting.Paper.CountingLatticeWord

/-!
# Bounds for products at every incidence (statement)

Fix a consistent label `L`, integer costs `κ` of the parameters `q = (x, y)` and `τ` of the
`t_j`. Let `m₀` be the least monomial of `Δ₀ = det M_J` (comparison (a)), `γ` its integer
coefficient and `δ` its cost, and pass to `𝕜 = 𝔽_{p₀}` with `p₀ ∤ γ`.

* `xCost κ U`: `x_i ↦ π^{κ_i} U_i` (`ℓ × ℓ` matrices); `yCost κ`: `y_g ↦ π^{κ_g}`
  (scalar), over `A((π))` for a commutative ring `A`; `sqAt`: `H_ℓ`; `obsAt`:
  `E_{0,ℓ} = diag(π^{-cost μ_e}) E` (flattened); `inclAt`: `I_J diag(π^{τ_j})`, so that the anchor
  columns are `H_ℓ⁻¹ inclAt`.
* The generic `U_i` and `Y_f` have independent variables as entries; in (iii) the entries of the
  `U_i` are variables of the rational function field `𝕜(U)`.
* `ProductBounds`: the product bounds. (i) every coefficient of `det H_ℓ(Y)`, for the incidence
  square `H_ℓ(Y) = ∑_f A_{f,ℓ} ⊗ Y_f`, as a polynomial in the entries of the `U_i`, `Y_f` has
  order `≥ ℓ h δ`; (ii) at `Y_f = I_h` the order is exactly `ℓ h δ` for generic `U_i` and for
  `U_i = I_ℓ`; (iii) `E_{0,ℓ} 𝒰_{w,ℓ} a_{j,ℓ}` is integral for generic `U_i`, for every word `w`
  and anchor `j`.
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z))
  (κ : Fin (numParams a a' z) → ℤ) (τ : LowerPos n → ℤ)

section Eval

variable {A : Type*} [CommRing A] {ℓ : ℕ}

/-- The parameter `x_i` of cost `κ_i` becomes `π^{κ_i} U_i` (extended by `1`). -/
noncomputable def xCost (U : Fin (paramCount a z) → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries A))
    (j : ℕ) : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries A) :=
  if h : j < paramCount a z then
    HahnSeries.single (κ ⟨j, by unfold numParams; omega⟩) (1 : A) • U ⟨j, h⟩
  else 1

/-- The parameters `y_g` stay scalar: `y_g ↦ π^{κ_g} I_ℓ`. -/
noncomputable def yCost : Fin (chartSteps a' z).length → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries A) :=
  fun g => Matrix.scalar (Fin ℓ) (chartY a a' z (fun i => HahnSeries.single (κ i) (1 : A)) g)

/-- `H_ℓ`: the square system at `x_i ↦ π^{κ_i} U_i`, with `ℓ × ℓ` blocks. -/
noncomputable def sqAt (U : Fin (paramCount a z) → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries A)) :
    Matrix ((chartCols a' z).InitIdx ⊕ (chartCols a' z).NewIdx)
      ((chartCols a' z).InitIdx ⊕ (chartCols a' z).NewIdx)
      (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries A)) :=
  (chartCols a' z).sq (shearX a z (xCost a a' z κ U)) (yCost a a' z κ)
    (fun w => (anchorRows z L (allowedEquiv a' z w)).row)
    (fun w => (anchorRows z L (allowedEquiv a' z w)).col)

/-- `E_{0,ℓ} = diag(μ_e⁻¹) E` at `x_i ↦ π^{κ_i} U_i`, flattened, with `μ_e ↦ π^{cost μ_e}`. -/
noncomputable def obsAt (U : Fin (paramCount a z) → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries A)) :
    Matrix (LowerPos n × Fin ℓ) (((chartCols a' z).InitIdx ⊕ (chartCols a' z).NewIdx) × Fin ℓ)
      (LaurentSeries A) := fun p p' =>
  HahnSeries.single (-muWt a a' z L κ τ p.1) (1 : A) *
    (chartCols a' z).obs (shearX a z (xCost a a' z κ U)) LowerPos.row LowerPos.col
      p.1 p'.1 p.2 p'.2

/-- `I_J diag(t_j)` at the costs, flattened (each anchor gives `ℓ` columns). -/
noncomputable def inclAt :
    Matrix (((chartCols a' z).InitIdx ⊕ (chartCols a' z).NewIdx) × Fin ℓ)
      ((chartCols a' z).InitIdx × Fin ℓ) (LaurentSeries A) := fun p p' =>
  if p.1 = .inl p'.1 ∧ p.2 = p'.2 then
    HahnSeries.single (τ (anchorRows z L (allowedEquiv a' z p'.1))) 1 else 0

end Eval

/-- **The product bounds** for the label `L` at the costs `κ, τ` and the prime `p₀`, given the
comparisons (a)–(c) and `p₀ ∤ γ` for the least monomial `m₀` of `Δ₀` (coefficient `γ`, cost
`δ`). The variables are the entries of the `U_i` and of the `Y_f`; (iii) is over the rational
function field in the entries of the `U_i`, with `𝒰_{w,ℓ} = segProd` of the letters
`𝒰_f = H⁻¹ A_f`. -/
def ProductBounds (p₀ : ℕ) : Prop :=
  CostComparisons a a' z L κ τ →
  ∀ (ℓ h : ℕ), 0 < ℓ → 0 < h → ∀ m₀, IsLeastMono a a' z κ (anchorDetZ a a' z L) m₀ →
  ((anchorDetZ a a' z L).coeff m₀ : ZMod p₀) ≠ 0 →
  let δ := monoWt a a' z κ m₀
  let A := MvPolynomial ((Fin (paramCount a z) × Fin ℓ × Fin ℓ) ⊕
    ((chartCols a' z).IncIdx × Fin h × Fin h)) (ZMod p₀)
  let U : Fin (paramCount a z) → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries A) := fun i =>
    Matrix.of fun α β => HahnSeries.C (X (Sum.inl (i, α, β)))
  let Y : (chartCols a' z).IncIdx → Matrix (Fin h) (Fin h) (LaurentSeries A) := fun f =>
    Matrix.of fun β β' => HahnSeries.C (X (Sum.inr (f, β, β')))
  let F := FractionRing (MvPolynomial (Fin (paramCount a z) × Fin ℓ × Fin ℓ) (ZMod p₀))
  let UF : Fin (paramCount a z) → Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries F) := fun i =>
    Matrix.of fun α β => HahnSeries.C (algebraMap
      (MvPolynomial (Fin (paramCount a z) × Fin ℓ × Fin ℓ) (ZMod p₀)) F (X (i, α, β)))
  let Hℓ := flatMat (sqAt a a' z L κ UF)
  let Ix := ((chartCols a' z).InitIdx ⊕ (chartCols a' z).NewIdx) × Fin ℓ
  let letter : (chartCols a' z).IncIdx → Matrix Ix Ix (LaurentSeries F) := fun f =>
    Hℓ⁻¹ * flatMat ((chartCols a' z).incBlock (sqAt a a' z L κ UF) f)
  (∀ u : ℤ, u < ℓ * h * δ →
    ((chartCols a' z).incSquare (sqAt a a' z L κ U) Y).det.coeff u = 0) ∧
  ((chartCols a' z).incSquare (sqAt a a' z L κ U) (h := h) (fun _ => 1)).det.coeff
    (ℓ * h * δ) ≠ 0 ∧
  ((chartCols a' z).incSquare (sqAt a a' z L κ (A := A) (ℓ := ℓ) (fun _ => 1)) (h := h)
    (fun _ => 1)).det.coeff (ℓ * h * δ) ≠ 0 ∧
  ∀ (w : List (chartCols a' z).IncIdx) (p : LowerPos n × Fin ℓ)
    (q : (chartCols a' z).InitIdx × Fin ℓ), ∀ u : ℤ, u < 0 →
    (((obsAt a a' z L κ τ UF : Matrix (LowerPos n × Fin ℓ) Ix (LaurentSeries F)) *
      segProd letter w 0 w.length * Hℓ⁻¹ *
      (inclAt a a' z L τ : Matrix Ix ((chartCols a' z).InitIdx × Fin ℓ) (LaurentSeries F)))
      p q).coeff u = 0

end Counting
