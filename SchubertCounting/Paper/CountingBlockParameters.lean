module

public import SchubertCounting.Paper.CountingBlockChartProduct

/-! # Splitting the ordered chart parameters by block -/

@[expose] public section

namespace Counting

/-- Regroup the four component parameter lists from the order low first-chart, high first-chart, low
second-chart, high second-chart into the two chart tuples. -/
def blockParamEquiv {x y xl xh yl yh : ℕ} (hx : x = xl + xh) (hy : y = yl + yh) :
    Fin (x + y) ≃ Fin (xl + yl) ⊕ Fin (xh + yh) :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr ((finCongr hx).trans finSumFinEquiv.symm)
      ((finCongr hy).trans finSumFinEquiv.symm)).trans <|
    (Equiv.sumSumSumComm (Fin xl) (Fin xh) (Fin yl) (Fin yh)).trans <|
    Equiv.sumCongr finSumFinEquiv finSumFinEquiv

section Coordinates

variable {x y xl xh yl yh : ℕ} (hx : x = xl + xh) (hy : y = yl + yh)

private theorem blockParamEquiv_x_low (i : Fin xl) :
    blockParamEquiv hx hy ⟨i.val, by have hi := i.isLt; omega⟩ = Sum.inl (Fin.castAdd yl i) := by
  have he : (⟨i.val, by have hi := i.isLt; omega⟩ : Fin (x + y)) =
      Fin.castAdd y ((finCongr hx).symm (Fin.castAdd xh i)) := rfl
  rw [he]
  simp [blockParamEquiv]

private theorem blockParamEquiv_x_high (i : Fin xh) :
    blockParamEquiv hx hy ⟨i.val + xl, by have hi := i.isLt; omega⟩ =
      Sum.inr (Fin.castAdd yh i) := by
  have he : (⟨i.val + xl, by have hi := i.isLt; omega⟩ : Fin (x + y)) =
      Fin.castAdd y ((finCongr hx).symm (Fin.natAdd xl i)) := Fin.ext (Nat.add_comm _ _)
  rw [he]
  simp [blockParamEquiv]

private theorem blockParamEquiv_y_low (i : Fin yl) :
    blockParamEquiv hx hy ⟨x + i.val, by have hi := i.isLt; omega⟩ =
      Sum.inl (Fin.natAdd xl i) := by
  have he : (⟨x + i.val, by have hi := i.isLt; omega⟩ : Fin (x + y)) =
      Fin.natAdd x ((finCongr hy).symm (Fin.castAdd yh i)) := rfl
  rw [he]
  simp [blockParamEquiv]

private theorem blockParamEquiv_y_high (i : Fin yh) :
    blockParamEquiv hx hy ⟨x + (i.val + yl), by have hi := i.isLt; omega⟩ =
      Sum.inr (Fin.natAdd xh i) := by
  have he : (⟨x + (i.val + yl), by have hi := i.isLt; omega⟩ : Fin (x + y)) =
      Fin.natAdd x ((finCongr hy).symm (Fin.natAdd yl i)) := by
    apply Fin.ext
    change x + (i.val + yl) = x + (yl + i.val)
    omega
  rw [he]
  simp [blockParamEquiv]

variable {R : Type*} [CommRing R]

/-- The low block's two ordered parameter lists. -/
def lowBlockParameters (q : Fin (x + y) → R) : Fin (xl + yl) → R :=
  fun i => q ((blockParamEquiv hx hy).symm (Sum.inl i))

/-- The high block's two ordered parameter lists. -/
def highBlockParameters (q : Fin (x + y) → R) : Fin (xh + yh) → R :=
  fun i => q ((blockParamEquiv hx hy).symm (Sum.inr i))

/-- The low block reads the initial parameters `x` of the full list. -/
theorem xPart_lowBlockParameters (q : Fin (x + y) → R) (i : ℕ) (hi : i < xl) :
    xPart x q i = xPart xl (lowBlockParameters hx hy q) i := by
  have h₁ : i < x + y ∧ i < x := by omega
  have h₂ : i < xl + yl ∧ i < xl := by omega
  rw [xPart, xPart, dite_eq_left h₁, dite_eq_left h₂, lowBlockParameters]
  apply congrArg q
  apply (blockParamEquiv hx hy).injective
  rw [Equiv.apply_symm_apply]
  exact blockParamEquiv_x_low hx hy ⟨i, hi⟩

/-- The high block reads the parameters `x` of the full list after the first `xl`. -/
theorem xPart_highBlockParameters (q : Fin (x + y) → R) (i : ℕ) (hi : i < xh) :
    xPart x q (i + xl) = xPart xh (highBlockParameters hx hy q) i := by
  have h₁ : i + xl < x + y ∧ i + xl < x := by omega
  have h₂ : i < xh + yh ∧ i < xh := by omega
  rw [xPart, xPart, dite_eq_left h₁, dite_eq_left h₂, highBlockParameters]
  apply congrArg q
  apply (blockParamEquiv hx hy).injective
  rw [Equiv.apply_symm_apply]
  exact blockParamEquiv_x_high hx hy ⟨i, hi⟩

/-- The low block reads the initial parameters `y` of the full list. -/
theorem yPart_lowBlockParameters (q : Fin (x + y) → R) (i : ℕ) (hi : i < yl) :
    yPart x q i = yPart xl (lowBlockParameters hx hy q) i := by
  have h₁ : x + i < x + y := by omega
  have h₂ : xl + i < xl + yl := by omega
  rw [yPart, yPart, dite_eq_left h₁, dite_eq_left h₂, lowBlockParameters]
  apply congrArg q
  apply (blockParamEquiv hx hy).injective
  rw [Equiv.apply_symm_apply]
  exact blockParamEquiv_y_low hx hy ⟨i, hi⟩

/-- The high block reads the parameters `y` of the full list after the first `yl`. -/
theorem yPart_highBlockParameters (q : Fin (x + y) → R) (i : ℕ) (hi : i < yh) :
    yPart x q (i + yl) = yPart xh (highBlockParameters hx hy q) i := by
  have h₁ : x + (i + yl) < x + y := by omega
  have h₂ : xh + i < xh + yh := by omega
  rw [yPart, yPart, dite_eq_left h₁, dite_eq_left h₂, highBlockParameters]
  apply congrArg q
  apply (blockParamEquiv hx hy).injective
  rw [Equiv.apply_symm_apply]
  exact blockParamEquiv_y_high hx hy ⟨i, hi⟩

/-- The product of the two tuples is an equivalent parameter space. -/
def blockParametersEquiv :
    (Fin (x + y) → R) ≃ (Fin (xl + yl) → R) × (Fin (xh + yh) → R) where
  toFun q := (lowBlockParameters hx hy q, highBlockParameters hx hy q)
  invFun p i := Sum.elim p.1 p.2 (blockParamEquiv hx hy i)
  left_inv q := by
    funext i
    change Sum.elim (lowBlockParameters hx hy q) (highBlockParameters hx hy q)
      (blockParamEquiv hx hy i) = q i
    cases h : blockParamEquiv hx hy i with
    | inl j => exact congrArg q ((blockParamEquiv hx hy).symm_apply_eq.mpr h.symm)
    | inr j => exact congrArg q ((blockParamEquiv hx hy).symm_apply_eq.mpr h.symm)
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [lowBlockParameters]
    · funext i
      simp [highBlockParameters]

/-- All parameters are nonzero exactly when the parameters of both blocks are. -/
theorem blockParameters_ne_zero_iff (q : Fin (x + y) → R) :
    (∀ i, q i ≠ 0) ↔
      (∀ i, lowBlockParameters hx hy q i ≠ 0) ∧ (∀ i, highBlockParameters hx hy q i ≠ 0) := by
  constructor
  · intro h
    exact ⟨fun i => h _, fun i => h _⟩
  · rintro ⟨hl, hh⟩ i
    obtain ⟨j | j, rfl⟩ := (blockParamEquiv hx hy).symm.surjective i
    · exact hl j
    · exact hh j

end Coordinates

end Counting
