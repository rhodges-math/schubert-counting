module

public import SchubertCounting.Paper.CountingOrderMinStep

/-!
# The deletion algorithm computes the determinant order

After `S` deletion steps the pencil is empty, its evaluation has determinant order `0`, and the
invariant gives `ord_π det A_α(X, Y) = h² e` for the accumulator `e`, or `+∞` when
`A_α(X, Y)` is singular. Thus `orderMinRawS` returns the normalized determinant order
`h⁻² ord_π det A_α(X, Y)` at `h = h_0`, using at most `S` applications of Theorem 6.12.

* `orderMinRawS_correct`: the packed answer is the normalized determinant order at `h = h_0`.
-/

@[expose] public section

namespace Counting.OrderMin

open Complexity FPLinearAlgebra LinearProgramming FixedJoin ScalarBlocks Matrix SkewFields

noncomputable section

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

private theorem orderMinInv_loop (z : List Bool) (hv : B.Valid z) (hNPos : 0 < N z) {S W : ℕ}
    (hSN : S ≤ N z) (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin S) (Fin S) (B.code.K z))
    (CX CY : List Bool) (j : ℕ) (hj : j ≤ S) :
    OrderMinInv B hG hR hN z S W C (orderMinCost G R z W CX CY) j
      (loopN (fun j state => fitTo (orderMinCap B hG hR hN z S W)
          (orderMinStepS B hG hR hN z CX CY S W j state)) j
        (fitTo (orderMinCap B hG hR hN z S W)
          ([false] ++ word (orderMinWordWidth B hG hR hN z S W) 0 ++
            productAffineCode B.code C))) := by
  induction j with
  | zero =>
    right
    refine ⟨S, by simp, C, 0, rfl, id, by simp, by simp⟩
  | succ j ih =>
    rw [loopN_succ]
    exact orderMinInv_step B hG hR hN z hv hNPos hSN C CX CY (by omega) (ih (by omega))

private theorem detOrder_empty {K : Type*} [DivisionRing K] {h : ℕ}
    (P : Matrix ((Fin 0 × Fin h) × Fin h) ((Fin 0 × Fin h) × Fin h) (Laur K)) :
    detOrder P = 0 := by
  have hP : P = 1 := Matrix.ext fun i => Fin.elim0 i.1.1
  rw [hP]
  exact detOrder_eq_zero_of_intUnit isIntUnit_one

/-- **The deletion algorithm computes the normalized determinant order**: for a pencil of size
`S ≤ N` and `h = h_0`, `orderMinRawS` returns `e = h⁻² ord_π det A_α(X, Y)`, with `e = +∞` exactly
when `A_α(X, Y)` is singular. A finite answer fits the signed output width. -/
theorem orderMinRawS_correct (z : List Bool) (hv : B.Valid z) (hNPos : 0 < N z) {S W : ℕ}
    (hSN : S ≤ N z) (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin S) (Fin S) (B.code.K z))
    (CX CY : List Bool) :
    let h := productScalarH0 B hG hR hN z
    let V := orderMinWordWidth B hG hR hN z S W
    ∃ e : WithTop ℤ,
      orderMinRawS B hG hR hN z (productAffineCode B.code C) CX CY S W =
        productScalarRowCode V (some e) ∧
      detOrder (scalarOrdinarySquare C (orderMinCost G R z W CX CY) h h) =
        e.map (fun x => ((h * h : ℕ) : ℤ) * x) ∧
      ∀ x : ℤ, e = x → Fits V x := by
  dsimp only
  have hInv := orderMinInv_loop B hG hR hN z hv hNPos (W := W) hSN C CX CY S le_rfl
  unfold orderMinRawS orderMinStateS
  rcases hInv with ⟨htop, -, hsing⟩ | ⟨n, hn, C', e, hst, -, hD, hB⟩
  · refine ⟨⊤, ?_, ?_, fun x hx => absurd hx WithTop.top_ne_coe⟩
    · simp only [htop, ite_true]
      rfl
    · rw [detOrder_eq_top_iff.mpr hsing]
      rfl
  obtain rfl : n = 0 := by omega
  obtain ⟨h0, hacc, -⟩ := read_fitTo_state (V := orderMinWordWidth B hG hR hN z S W)
    (cap := orderMinCap B hG hR hN z S W) false (word (orderMinWordWidth B hG hR hN z S W) e)
    (productAffineCode B.code C') (length_word _ e) (by
      rw [length_productAffineCode]
      simp only [orderMinCap, orderMinCodeLen, mul_zero, zero_mul, add_zero]
      exact Nat.le_add_right _ _)
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [hst]
    dsimp only
    rw [h0, hacc]
    rfl
  · rw [hD, detOrder_empty, zero_add]
    rfl
  · intro x hx
    have hx' : e = x := WithTop.coe_injective hx
    subst hx'
    have hs : (S : ℤ) < (2 : ℤ) ^ S := by exact_mod_cast Nat.lt_two_pow_self (n := S)
    change |e| < (2 : ℤ) ^ (orderMinWordWidth B hG hR hN z S W - 1)
    calc
      |e| ≤ (S : ℤ) * (2 : ℤ) ^ (orderMinBlockWidth B hG hR hN z S W - 1) := by
        simpa using hB
      _ < (2 : ℤ) ^ S * (2 : ℤ) ^ (orderMinBlockWidth B hG hR hN z S W - 1) :=
        mul_lt_mul_of_pos_right hs (by positivity)
      _ = (2 : ℤ) ^ (S + (orderMinBlockWidth B hG hR hN z S W - 1)) := (pow_add _ _ _).symm
      _ ≤ (2 : ℤ) ^ (orderMinWordWidth B hG hR hN z S W - 1) := by
        apply pow_le_pow_right₀ (by decide)
        change S + (orderMinBlockWidth B hG hR hN z S W - 1) ≤
          orderMinBlockWidth B hG hR hN z S W + S + 1 - 1
        omega

end

end Counting.OrderMin
