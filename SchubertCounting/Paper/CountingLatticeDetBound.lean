module

public import SchubertCounting.Paper.CountingAdmissible
public import SchubertCounting.Paper.CountingWeights
public import Mathlib.Algebra.Order.Group.PiLex

/-!
# The determinant bound (statement)

The determinant bound is used through the `Prop` `Counting.DetBound`
(`CountingLatticeDetBoundCmp`), for every independent strictly Monge choice of values; this module
holds the integer model and the bounds it asserts.

The perturbed anchor system: `x_i ↦ x_i (I_ℓ + ξ_i)` on the left,
`y_i ↦ y_i (I_h + η_i)` on the right, over `ℤ[p, ξ, η]` (`PertRing`); the source blocks are
`ℓ × h`.
* `pertMat`: `M_{ℓ,h}`, the map `S ↦ X S Y⁻¹` on the lower positions; `pertAnchor`: its anchor
  rows; `pertDet`: **`Δ_{ℓ,h}`**; `pertNum = M_{ℓ,h} adj(M_{J,ℓ,h})`: the numerators, so that
  `Δ_{ℓ,h} Ĝ_{ℓ,h} = diag(μ⁻¹) pertNum diag(t)`.
* Weights in a linearly ordered group `Γ` (the values `W`, `ω` in lexicographic `ℚ^N`, or integer
  costs): `monoWt κ m` the weight of the `p`-part of a monomial, `muWt` the weight of `μ_e`.
* `DetBoundAt κ τ`: every monomial of `Δ_{ℓ,h}` and of every entry of `Δ_{ℓ,h} Ĝ_{ℓ,h}` has
  weight at least `ℓ h ν(Δ₀)`, for all `ℓ, h ≥ 1`.
* `CostComparisons κ τ`: the cost comparisons (a)–(c), with (a) in the form of a unique cost-least
  monomial; the other form of (a) is `CostCompare`.
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- The variables of the perturbed system: the parameters `p` (here `q = (x, y)`; the `t_j`
enter only through monomial factors), the entries of the `ξ_i` and of the `η_i`. -/
abbrev PertVar (ℓ h : ℕ) : Type :=
  Fin (numParams a a' z) ⊕ ((Fin (paramCount a z) × Fin ℓ × Fin ℓ) ⊕
    (Fin (paramCount a' z) × Fin h × Fin h))

/-- `ℤ[p, ξ, η]`. -/
abbrev PertRing (ℓ h : ℕ) : Type := MvPolynomial (PertVar a a' z ℓ h) ℤ

variable {ℓ h : ℕ}

/-- The first chart parameters `x_i (I_ℓ + ξ_i)` (extended by `1`). -/
noncomputable def pertX (j : ℕ) : Matrix (Fin ℓ) (Fin ℓ) (PertRing a a' z ℓ h) :=
  if hj : j < paramCount a z then
    (X (Sum.inl ⟨j, by unfold numParams; omega⟩) : PertRing a a' z ℓ h) •
      (1 + Matrix.of fun α β => (X (Sum.inr (Sum.inl (⟨j, hj⟩, α, β))) : PertRing a a' z ℓ h))
  else 1

/-- The second chart parameters `y_i (I_h + η_i)` (extended by `1`). -/
noncomputable def pertY (j : ℕ) : Matrix (Fin h) (Fin h) (PertRing a a' z ℓ h) :=
  if hj : j < paramCount a' z then
    (X (Sum.inl ⟨paramCount a z + j, by unfold numParams; omega⟩) : PertRing a a' z ℓ h) •
      (1 + Matrix.of fun α β => (X (Sum.inr (Sum.inr (⟨j, hj⟩, α, β))) : PertRing a a' z ℓ h))
  else 1

/-- **`M_{ℓ,h}`**: `S ↦ X S Y⁻¹` on `ℓ × h` source blocks, at the perturbed parameters; the
entry at `(e, α, β)`, `(f, α', β')` is `X_{e.row, f.row}(α, α') (Y⁻¹)_{f.col, e.col}(β', β)`. -/
noncomputable def pertMat :
    Matrix (LowerPos n × Fin ℓ × Fin h) (AllowedPos z × Fin ℓ × Fin h) (PertRing a a' z ℓ h) :=
  fun p p' => shearX a z (pertX a a' z (h := h)) p.1.row p'.1.1.row p.2.1 p'.2.1 *
    shearXInv a' z (pertY a a' z (ℓ := ℓ)) p'.1.1.col p.1.col p'.2.2 p.2.2

/-- `M_{J,ℓ,h}`: the anchor rows of `M_{ℓ,h}`. -/
noncomputable def pertAnchor (L : Label n (numParams a a' z)) :
    Matrix (AllowedPos z × Fin ℓ × Fin h) (AllowedPos z × Fin ℓ × Fin h) (PertRing a a' z ℓ h) :=
  (pertMat a a' z).submatrix (fun p => (anchorRows z L p.1, p.2)) id

/-- **`Δ_{ℓ,h}`**, the determinant of the perturbed anchor system. -/
noncomputable def pertDet (L : Label n (numParams a a' z)) : PertRing a a' z ℓ h :=
  (pertAnchor a a' z L).det

/-- The numerators `M_{ℓ,h} adj(M_{J,ℓ,h})`: `Δ_{ℓ,h} Ĝ_{ℓ,h} = diag(μ⁻¹) pertNum diag(t)`. -/
noncomputable def pertNum (L : Label n (numParams a a' z)) :
    Matrix (LowerPos n × Fin ℓ × Fin h) (AllowedPos z × Fin ℓ × Fin h) (PertRing a a' z ℓ h) :=
  pertMat a a' z * adjugate (pertAnchor a a' z L)

/-- `M(q)` over `ℤ[q]`. -/
noncomputable def formalMatZ :
    Matrix (LowerPos n) (AllowedPos z) (MvPolynomial (Fin (numParams a a' z)) ℤ) :=
  paramMatrix a a' z fun i => X i

/-- `Δ₀ = det M_J` over `ℤ[q]`. -/
noncomputable def anchorDetZ (L : Label n (numParams a a' z)) :
    MvPolynomial (Fin (numParams a a' z)) ℤ :=
  ((formalMatZ a a' z).submatrix (anchorRows z L) id).det

/-- The numerators `M adj(M_J)` of `G` over `ℤ[q]` (2.39). -/
noncomputable def cramerNumZ (L : Label n (numParams a a' z)) :
    Matrix (LowerPos n) (AllowedPos z) (MvPolynomial (Fin (numParams a a' z)) ℤ) :=
  formalMatZ a a' z * adjugate ((formalMatZ a a' z).submatrix (anchorRows z L) id)

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The weight of a monomial in `q` for weights `κ` of the `q_i`. -/
def monoWt (κ : Fin (numParams a a' z) → Γ) (m : Fin (numParams a a' z) →₀ ℕ) : Γ :=
  ∑ i, m i • κ i

/-- The weight of the `p`-part of a monomial of `ℤ[p, ξ, η]`. -/
def pertWt (κ : Fin (numParams a a' z) → Γ) (m : PertVar a a' z ℓ h →₀ ℕ) : Γ :=
  ∑ i, m (.inl i) • κ i

/-- The weight of `μ_e = t_{j(e)} q^{α_e}`, with weights `τ` of the `t_j` (at the anchors). -/
def muWt (L : Label n (numParams a a' z)) (κ : Fin (numParams a a' z) → Γ)
    (τ : LowerPos n → Γ) (e : LowerPos n) : Γ :=
  τ (L.anchor e) + ∑ i, L.row e i • κ i

/-- `m₀` is a monomial of least weight of `f`. -/
def IsLeastMono (κ : Fin (numParams a a' z) → Γ) (f : MvPolynomial (Fin (numParams a a' z)) ℤ)
    (m₀ : Fin (numParams a a' z) →₀ ℕ) : Prop :=
  m₀ ∈ f.support ∧ ∀ m ∈ f.support, monoWt a a' z κ m₀ ≤ monoWt a a' z κ m

/-- The strict Monge condition (2.46) for weights in `Γ`. -/
def IsStrictMongeWt (c : LowerPos n → Γ) : Prop :=
  ∀ (i j k l : Fin n) (hjl : j < l) (hli : l ≤ i) (hik : i < k),
    c (LowerPos.mk i j (hjl.le.trans hli)) + c (LowerPos.mk k l (hli.trans hik.le)) <
      c (LowerPos.mk i l hli) + c (LowerPos.mk k j ((hjl.le.trans hli).trans hik.le))

/-- **The cost comparisons (a)–(c)** on integer costs `κ` (of `q`) and `τ` (of `t`):
(a) the least monomial of `Δ₀` and of every nonzero numerator is unique; (b) for `j ≠ j(e)` every
monomial of the scaled numerator at `(e, j)` costs strictly more than the least monomial of `Δ₀`;
(c) the costs of the `μ_e` satisfy (2.46). -/
def CostComparisons (L : Label n (numParams a a' z)) (κ : Fin (numParams a a' z) → ℤ)
    (τ : LowerPos n → ℤ) : Prop :=
  (∀ f ∈ insert (anchorDetZ a a' z L) (Set.range fun p : LowerPos n × AllowedPos z =>
      cramerNumZ a a' z L p.1 p.2), f ≠ 0 →
    ∃ m₀ ∈ f.support, ∀ m ∈ f.support, m ≠ m₀ → monoWt a a' z κ m₀ < monoWt a a' z κ m) ∧
  (∀ e f, anchorRows z L f ≠ L.anchor e → ∀ m₀, IsLeastMono a a' z κ (anchorDetZ a a' z L) m₀ →
    ∀ m ∈ (cramerNumZ a a' z L e f).support,
      monoWt a a' z κ m₀ < monoWt a a' z κ m + τ (anchorRows z L f) - muWt a a' z L κ τ e) ∧
  IsStrictMongeWt (muWt a a' z L κ τ)

end Counting
