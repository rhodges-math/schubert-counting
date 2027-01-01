module

public import SchubertCounting.Paper.CountingFixedJoinProductUniformOrder
public import SchubertCounting.Paper.CountingFixedJoinDigitCorrect

/-! # Exact normalization of each raw product group update -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E] [DecidableEq E] {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s hX hY N : ℕ}

omit [DecidableEq E] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Scaling every output shifts the common order and keeps the normalized tables. -/
theorem ProductHasOrder.piScale_of_order
    {O : ProductLaurentTables ι κ E hX hY} {a : ℤ} (h : ProductHasOrder O a) (c : ℤ) :
    ProductHasOrder (fun p => piScale c (O p)) (a + c) := by
  refine ⟨?_, ?_⟩
  · intro p i j
    change IsIntL (piPow (-(a + c)) * (piPow c * O p i j))
    rw [← mul_assoc, piPow_mul, show -(a + c) + c = -a by omega]
    exact h.1 p i j
  · obtain ⟨i, j, h₀⟩ := h.2
    refine ⟨i, j, ?_⟩
    change coeffL (piPow c * O (.base, .base) i j) (a + c) ≠ 0
    rw [coeffL_piPow_mul, show a + c - c = a by omega]
    exact h₀

omit [DecidableEq E] in
/-- A raw product-table update and its attained order give the contract of the
generic normalization routine, with the correction on the sign step. -/
theorem productGroup_readCorrect
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E)
    (rawC : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (hFull : ∀ p, IsUnit (productLaurPencil rawC TX TY eX eY p))
    (b : ℕ) (a d c : ℤ) (state : ProductOrderState ι κ E hX hY N)
    (hOrder : state.order = a)
    (update : ProductJoinTables ι κ E hX hY N → ProductJoinTables ι κ E hX hY N)
    (hUpdate : update state.table =
      productLaurentWindows N (fun p => piScale (2 * (b : ℤ) - a)
        (productLaurOutput rawC TX TY eX eY u v p)))
    (hDelta : |d - a| ≤ (b : ℤ))
    (hNew : ProductHasOrder (productLaurOutput rawC TX TY eX eY u v) d) :
    GroupUpdateCorrect (JoinPoint.base, JoinPoint.base) b c (d + c) state (some update)
      (productLaurOutput (fun l => piScale (-c) (rawC l)) TX TY eX eY u v) := by
  let O := productLaurOutput rawC TX TY eX eY u v
  let Z := productLaurOutput (fun l => piScale (-c) (rawC l)) TX TY eX eY u v
  have hScale (p : JoinPoint ι × JoinPoint κ) : Z p = piScale c (O p) := by
    have hU := (hFull p).map Matrix.detMonoidHom
    simpa only [O, Z, neg_neg] using
      productLaurOutput_pencilScale (-c) rawC TX TY eX eY u v p hU
  have hNew' : ProductHasOrder Z (d + c) := by
    rw [funext hScale]
    exact hNew.piScale_of_order c
  refine ⟨?_, ?_, hNew'.2, ?_⟩
  · rw [hOrder, hUpdate]
    funext p
    refine congrArg (truncColumns N) (Matrix.ext fun i j => ?_)
    change piScale (2 * (b : ℤ) - a) (O p) i j = piScale (2 * (b : ℤ) - a - c) (Z p) i j
    rw [hScale p]
    change piPow (2 * (b : ℤ) - a) * O p i j =
      piPow (2 * (b : ℤ) - a - c) * (piPow c * O p i j)
    rw [← mul_assoc, piPow_mul, show 2 * (b : ℤ) - a - c + c = 2 * (b : ℤ) - a by omega]
  · rw [hOrder, show d + c - a - c = d - a by omega]
    exact hDelta
  · exact hNew'.coeff_zero_of_lt (.base, .base)

end Counting.FixedJoin
