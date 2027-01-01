module

public import SchubertCounting.Paper.CountingScalarBlocksCode
public import SchubertCounting.Paper.CountingScalarBlocksDefs
public import SchubertCounting.Paper.CountingVectorValuationPencil

/-!
# Theorem 6.12: the minimum entry orders of all blocks

Let `h` be a positive multiple of `H₀`. For a pencil `A` of size `t ≤ s` and integer exponents
`a`, the procedure `productBlocksRawS` tests whether `A(Z)` is invertible and, if so, returns
`min_{i,j} ord_π([A(π^{a₁}Z₁, …, π^{a_m}Z_m)⁻¹_{r,c}]_{ij})` for every pair of block indices
`(r, c)`. As in the proof of Theorem 6.12, the block `(r, c)` is
`(u ⊗ Id) A⁻¹ (v ⊗ Id)` for the `r`th coordinate row `u` and the `c`th coordinate column `v`.
The answers do not depend on the multiple `h`, so replacing `H₀` by a positive multiple changes
neither the invertibility nor the minima.

* `blockColumnAnswers`, `blockAnswer`: the stored answers for the column `c` and the block `(r, c)`.
* `productBlocksRawS_correct`: **Theorem 6.12**.
* `isUnit_scalarOrdinarySquare_cost_iff`: the substitution `Z_i ↦ π^{a_i} Z_i` preserves
  invertibility.
-/

@[expose] public section

namespace Counting.ScalarBlocks

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields FixedJoin

noncomputable section

/-- The stored answers for the column `c`. -/
def blockColumnAnswers (U s : ℕ) (out : List Bool) (c : ℕ) : List Bool :=
  blockOf (1 + s * (U + 2)) (out.drop 1) c

/-- **The stored answer for the block `(r, c)`**: a finiteness flag and a signed word. -/
def blockAnswer (U s : ℕ) (out : List Bool) (r c : ℕ) : List Bool :=
  blockOf (U + 2) ((blockColumnAnswers U s out c).drop 1) r

/-- The answers for a list of orders have one leading bit and `U + 2` bits per order. -/
theorem length_ordersCode (U : ℕ) (L : List (WithTop ℤ)) :
    (productScalarOrdersCode U (some L)).length = 1 + L.length * (U + 2) := by
  have hrow (d : WithTop ℤ) : (productScalarRowCode U (some d)).length = U + 2 := by
    rcases d with _ | d <;> simp [productScalarRowCode]
  simp only [productScalarOrdersCode, List.length_append, List.length_singleton,
    List.length_flatMap, hrow, List.map_const', List.sum_replicate, smul_eq_mul]

/-- **The substitution `Z_i ↦ π^{a_i} Z_i` preserves invertibility**: `A(π^a Z)` is invertible
exactly when `A(Z)` is. -/
theorem isUnit_scalarOrdinarySquare_cost_iff {k : Type} [Field k] {g r s h : ℕ}
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k) (a : Fin g ⊕ Fin r → ℤ) :
    IsUnit (scalarOrdinarySquare C a h h) ↔ IsUnit (scalarOrdinarySquare C 0 h h) := by
  have ha := VectorValuation.isUnit_scalarOrdinarySquare_iff k h (finSumFinEquiv (m := g)
    (n := r)) C (a ∘ finSumFinEquiv.symm)
  have h0 := VectorValuation.isUnit_scalarOrdinarySquare_iff k h (finSumFinEquiv (m := g)
    (n := r)) C 0
  have hc : a ∘ finSumFinEquiv.symm ∘ finSumFinEquiv = a := by
    funext x
    simp
  rw [Function.comp_assoc, hc] at ha
  exact ha.trans h0.symm

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- Theorem 6.12 for the coordinate column `unitVec c` and all coordinate rows. -/
private theorem column_correct (z : List Bool) (hv : B.Valid z) {s h : ℕ}
    (hNPos : 0 < N z) (hsN : s ≤ N z) (hh : 0 < h) (hH : productScalarH0 B hG hR hN z ∣ h)
    (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin s) (Fin s) (B.code.K z))
    (W : ℕ) (CX CY : List Bool) (c : ℕ) :
    let a := Sum.elim (fun i : Fin (G z) => wordInt (blockOf W CX i.val))
      (fun j : Fin (R z) => wordInt (blockOf W CY j.val))
    let ans := productColumnRawS B hG hR hN z (productAffineCode B.code C) CX CY s W c
    let U := scalarProductWordWidth (FoldedTupleShape.pairJoinShape B hG hR hN z) s (W + 1)
    let O := scalarOrdinarySquare C a h h
    let K := TensorGenField (B.code.K z) (Fin (G z)) (Fin (R z)) h h
    (ans[0]?.getD false = true ↔ IsUnit O) ∧
    ∀ (A : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h) (Laur K))ˣ),
      A.val = O →
      let order := fun u : Fin s → B.code.K z =>
        Finset.univ.inf fun ij : ((Unit × Fin h) × Fin h) × ((Unit × Fin h) × Fin h) =>
          ordL (scalarTensorOutput (algebraMap (B.code.K z) K ∘ u)
            (algebraMap (B.code.K z) K ∘ unitVec B.code z s c) (A⁻¹).val ij.1 ij.2)
      ans = productScalarOrdersCode U (some ((coordRows B.code z s).map order)) ∧
        ∀ u, ∀ d : ℤ, order u = ↑d → Fits U d := by
  intro a ans U O K
  have hP : ans = productScalarRawS B hG hR hN z (productAffineCode B.code C)
      (productRowsCode B.code (coordRows B.code z s))
      (productVectorCode B.code (unitVec B.code z s c)) CX CY s W
      (coordRows B.code z s).length := by
    simp only [ans, productColumnRawS, unitRowsCode_eq, unitVecCode_eq, length_coordRows]
  obtain ⟨h1, -, h3⟩ := productScalarRawS_correct B hG hR hN z hv hNPos hsN hh hH C W CX CY
    (unitVec B.code z s c) (coordRows B.code z s)
  refine ⟨?_, fun A hA => ?_⟩
  · rw [hP]
    refine Iff.trans ?_ h1
    cases productScalarRawS B hG hR hN z (productAffineCode B.code C)
      (productRowsCode B.code (coordRows B.code z s))
      (productVectorCode B.code (unitVec B.code z s c)) CX CY s W
      (coordRows B.code z s).length <;> rfl
  · obtain ⟨hpk, hfit⟩ := h3 A hA
    exact ⟨hP.trans hpk, fun u d hd => (hfit u).2 d hd⟩

/-- **Theorem 6.12.** Let `H₀ ∣ h`, `h > 0`, let `A` be a pencil of size `s ≤ N z` with
coefficient matrices `C` over `K`, and let the exponents `a` be read from the words `CX` and
`CY`. The procedure `productBlocksRawS` starts with a bit saying whether `A(π^a Z)`, equivalently
`A(Z)`, is invertible. If it is, the stored answer for each pair of block indices `(r, c)` is
`min_{i,j} ord_π([A(π^a Z)⁻¹_{r,c}]_{ij})`, a finite value fitting the word width. -/
theorem productBlocksRawS_correct (z : List Bool) (hv : B.Valid z) {s h : ℕ}
    (hNPos : 0 < N z) (hsN : s ≤ N z) (hh : 0 < h) (hH : productScalarH0 B hG hR hN z ∣ h)
    (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin s) (Fin s) (B.code.K z))
    (W : ℕ) (CX CY : List Bool) :
    let a := Sum.elim (fun i : Fin (G z) => wordInt (blockOf W CX i.val))
      (fun j : Fin (R z) => wordInt (blockOf W CY j.val))
    let out := productBlocksRawS B hG hR hN z (productAffineCode B.code C) CX CY s W
    let U := scalarProductWordWidth (FoldedTupleShape.pairJoinShape B hG hR hN z) s (W + 1)
    let O := scalarOrdinarySquare C a h h
    let K := TensorGenField (B.code.K z) (Fin (G z)) (Fin (R z)) h h
    (out[0]?.getD false = true ↔ IsUnit O) ∧
    (IsUnit O ↔ IsUnit (scalarOrdinarySquare C 0 h h)) ∧
    ∀ (A : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h) (Laur K))ˣ),
      A.val = O → ∀ r c : Fin s,
        blockAnswer U s out r c = productScalarRowCode U (some (blockMinOrder (A⁻¹).val r c)) ∧
          ∀ d : ℤ, blockMinOrder (A⁻¹).val r c = ↑d → Fits U d := by
  intro a out U O K
  have hcol := fun c => column_correct B hG hR hN z hv hNPos hsN hh hH C W CX CY c
  refine ⟨(hcol 0).1, isUnit_scalarOrdinarySquare_cost_iff C a, fun A hA r c => ?_⟩
  let P := fun c => productColumnRawS B hG hR hN z (productAffineCode B.code C) CX CY s W c
  have hlen (c' : ℕ) : (P c').length = 1 + s * (U + 2) := by
    simp only [P]
    rw [((hcol c').2 A hA).1, length_ordersCode, List.length_map, length_coordRows]
  have hdrop : out.drop 1 = (List.range s).flatMap P := by
    simp only [out, productBlocksRawS, List.singleton_append, List.drop_one, List.tail_cons, P]
  have hcolA : blockColumnAnswers U s out c = P c := by
    rw [blockColumnAnswers, hdrop]
    exact blockOf_flatMap hlen s c c.isLt
  obtain ⟨hpk, hfit⟩ := (hcol c.val).2 A hA
  have hr : r.val < ((coordRows B.code z s).map fun u =>
      Finset.univ.inf fun ij : ((Unit × Fin h) × Fin h) × ((Unit × Fin h) × Fin h) =>
        ordL (scalarTensorOutput (algebraMap (B.code.K z) K ∘ u)
          (algebraMap (B.code.K z) K ∘ unitVec B.code z s c.val) (A⁻¹).val ij.1 ij.2)).length := by
    simp
  have hord : (Finset.univ.inf fun ij : ((Unit × Fin h) × Fin h) × ((Unit × Fin h) × Fin h) =>
      ordL (scalarTensorOutput (algebraMap (B.code.K z) K ∘ Pi.single r 1)
        (algebraMap (B.code.K z) K ∘ unitVec B.code z s c.val) (A⁻¹).val ij.1 ij.2)) =
        blockMinOrder (A⁻¹).val r c := by
    rw [unitVec_val, comp_single, comp_single, scalarTensorOutput_single]
    rfl
  refine ⟨?_, fun d hd => hfit _ d (hord.trans hd)⟩
  rw [blockAnswer, hcolA, show P c = productColumnRawS B hG hR hN z (productAffineCode B.code C)
    CX CY s W c.val from rfl, hpk, blockOf_ordersCode U _ hr, List.getElem_map]
  simp only [coordRows, List.getElem_ofFn]
  exact congrArg (fun o => productScalarRowCode U (some o)) hord

end

end Counting.ScalarBlocks
