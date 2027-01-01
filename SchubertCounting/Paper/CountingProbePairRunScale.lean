module

public import SchubertCounting.Paper.CountingVectorValuationOrder
public import SchubertCounting.Paper.CountingScalarBlocksDefs
public import SchubertCounting.Paper.CountingScalarBlocks
public import SchubertCounting.Paper.CountingBitStepIntegral

/-!
# Zero blocks do not depend on the exponents (proof of Theorem 6.12)

In the proof of Theorem 6.12, the substitutions `𝖷_i ↦ π^{α_i} 𝖷_i`, `𝖸_j ↦ π^{α_{m_F+j}} 𝖸_j`
define an automorphism of `K(𝖷, 𝖸, π)` over `K(π)` sending `A(Z)` to `A_α(𝖷, 𝖸)`. Hence
`A_α(𝖷, 𝖸)` is invertible for every `α` as soon as `A(Z)` is, and the positions of the zero
blocks of its inverse do not depend on `α`.

The automorphism is realized as in Corollary 6.13: the homomorphism `F → F(q)`, `z ↦ q_i z`,
followed by the weighted specialization `q ↦ π^α`, carries `A(qZ)` to the image of `A_α(𝖷, 𝖸)`
(`VectorValuation.map_scalarOrdinarySquare`). The order of every entry of `A_α(𝖷, 𝖸)⁻¹` is the
Gauss value at `α` of the corresponding entry of `A(qZ)⁻¹`, which is `+∞` exactly when that
entry vanishes, whatever `α` is.

* `blockMinOrder_eq_top_iff`: a block has minimum entry order `+∞` exactly when it is zero.
* `invBlock_eq_zero_iff_cost`: the zero blocks of `A_α(𝖷, 𝖸)⁻¹` do not depend on `α`.
* `blockMinOrder_top_iff_cost`: the same for the minimum entry orders `+∞`.
-/

@[expose] public section

namespace Counting.ProbePair

open CentralMultivar GaussSeries Matrix SkewFields FixedJoin ScalarBlocks VectorValuation

noncomputable section

/-- **A block is zero exactly when its minimum entry order is `+∞`.** -/
theorem blockMinOrder_eq_top_iff {D : Type*} [DivisionRing D] {s a b : ℕ}
    (P : Matrix ((Fin s × Fin b) × Fin a) ((Fin s × Fin b) × Fin a) (Laur D)) (r c : Fin s) :
    blockMinOrder P r c = ⊤ ↔ invBlock P r c = 0 := by
  rw [blockMinOrder, Finset.inf_eq_top_iff]
  constructor
  · intro h
    refine Matrix.ext fun x y => ?_
    exact BitStep.ordL_eq_top.mp (h (x, y) (Finset.mem_univ _))
  · intro h ij _
    rw [h]
    exact BitStep.ordL_eq_top.mpr rfl

variable {k : Type} [Field k] {g r s h : ℕ}

/-- The entries of a block of `A_α(𝖷, 𝖸)⁻¹` vanish exactly where the entries of the
corresponding block of `A(qZ)⁻¹` vanish. -/
private theorem entry_eq_zero_iff (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (a : Fin g ⊕ Fin r → ℤ)
    (A : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h)
      (Laur (TensorGenField k (Fin g) (Fin r) h h)))ˣ)
    (hA : A.val = scalarOrdinarySquare C a h h)
    (Q : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h)
      (Frac (TensorGenField k (Fin g) (Fin r) h h) (Fin (g + r))))ˣ)
    (hQ : Q.val = qSquare k h (finSumFinEquiv (m := g) (n := r)) C) (rr cc : Fin s)
    (i j : (Unit × Fin h) × Fin h) :
    invBlock (A⁻¹).val rr cc i j = 0 ↔
      qOutput k h (Pi.single rr 1) (Pi.single cc 1) (Q⁻¹).val i j = 0 := by
  let a' : Fin (g + r) → ℤ := a ∘ finSumFinEquiv.symm
  have ha : a' ∘ finSumFinEquiv = a := by
    funext x
    simp [a']
  have hA' : A.val = scalarOrdinarySquare C (a' ∘ finSumFinEquiv) h h := by rw [ha]; exact hA
  have hord := ordL_scalarTensorOutput (m := finSumFinEquiv (m := g) (n := r)) C a' A hA' Q hQ
    (Pi.single rr 1) (Pi.single cc 1) i j
  rw [comp_single, comp_single, scalarTensorOutput_single] at hord
  rw [← BitStep.ordL_eq_top, hord, AddValuation.top_iff]

/-- **Zero blocks do not depend on the exponents** (proof of Theorem 6.12). Let `A_α(𝖷, 𝖸)` and
`A_β(𝖷, 𝖸)` be invertible. Then the `(r, c)` block of `A_α(𝖷, 𝖸)⁻¹` vanishes exactly when the
`(r, c)` block of `A_β(𝖷, 𝖸)⁻¹` does. -/
theorem invBlock_eq_zero_iff_cost (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (a b : Fin g ⊕ Fin r → ℤ)
    (A B : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h)
      (Laur (TensorGenField k (Fin g) (Fin r) h h)))ˣ)
    (hA : A.val = scalarOrdinarySquare C a h h) (hB : B.val = scalarOrdinarySquare C b h h)
    (rr cc : Fin s) :
    invBlock (A⁻¹).val rr cc = 0 ↔ invBlock (B⁻¹).val rr cc = 0 := by
  have hu : IsUnit (qSquare k h (finSumFinEquiv (m := g) (n := r)) C) := by
    have := isUnit_scalarOrdinarySquare_iff k h (finSumFinEquiv (m := g) (n := r)) C
      (a ∘ finSumFinEquiv.symm)
    have hc : (a ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = a := by
      funext x
      simp
    rw [hc, ← hA] at this
    exact this.mp A.isUnit
  obtain ⟨Q, hQ⟩ := hu
  constructor
  · intro h0
    refine Matrix.ext fun i j => ?_
    refine (entry_eq_zero_iff C b B hB Q hQ rr cc i j).mpr ?_
    exact (entry_eq_zero_iff C a A hA Q hQ rr cc i j).mp (congrFun (congrFun h0 i) j)
  · intro h0
    refine Matrix.ext fun i j => ?_
    refine (entry_eq_zero_iff C a A hA Q hQ rr cc i j).mpr ?_
    exact (entry_eq_zero_iff C b B hB Q hQ rr cc i j).mp (congrFun (congrFun h0 i) j)

/-- **Minimum entry orders `+∞` do not depend on the exponents**: under the hypotheses of
`invBlock_eq_zero_iff_cost`, the `(r, c)` block of `A_α(𝖷, 𝖸)⁻¹` has minimum entry order `+∞`
exactly when the `(r, c)` block of `A_β(𝖷, 𝖸)⁻¹` does. -/
theorem blockMinOrder_top_iff_cost (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (a b : Fin g ⊕ Fin r → ℤ)
    (A B : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h)
      (Laur (TensorGenField k (Fin g) (Fin r) h h)))ˣ)
    (hA : A.val = scalarOrdinarySquare C a h h) (hB : B.val = scalarOrdinarySquare C b h h)
    (rr cc : Fin s) :
    blockMinOrder (A⁻¹).val rr cc = ⊤ ↔ blockMinOrder (B⁻¹).val rr cc = ⊤ := by
  rw [blockMinOrder_eq_top_iff, blockMinOrder_eq_top_iff]
  exact invBlock_eq_zero_iff_cost C a b A B hA hB rr cc

/-- **Invertibility does not depend on the exponents**: `A_α(𝖷, 𝖸)` is invertible exactly when
`A_β(𝖷, 𝖸)` is. -/
theorem isUnit_scalarOrdinarySquare_cost (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (a b : Fin g ⊕ Fin r → ℤ) :
    IsUnit (scalarOrdinarySquare C a h h) ↔ IsUnit (scalarOrdinarySquare C b h h) :=
  (isUnit_scalarOrdinarySquare_cost_iff C a).trans (isUnit_scalarOrdinarySquare_cost_iff C b).symm

end

end Counting.ProbePair
