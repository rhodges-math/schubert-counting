module

public import SchubertCounting.FPFields.TabField

/-! # Recovering the identity in an arbitrary binary field basis -/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra Finset

/-- The code of the binary prime field `ZMod 2` by unary representatives. -/
def binaryPrimeCode : FieldCode :=
  zmodCode (fun _ => 2) (UnaryFn.const 2) (fun _ => Nat.prime_two)

/-- Solve multiplication by the first basis vector with that same vector as the right side. -/
def tableIdentityS (n : ℕ) (tab : List Bool) : List Bool :=
  let e := oneVecS 2 n
  (binaryPrimeCode.solveS [] n n (tmat 2 n tab e) e).drop 1

/-- Recovering the identity from a table is polynomial-time. -/
theorem tableIdentityS_FP {N : List Bool → ℕ} {T : List Bool → List Bool}
    (hN : UnaryFn N) (hT : T ∈ FP) :
    (fun z => tableIdentityS (N z) (T z)) ∈ FP := by
  have he : (fun z => oneVecS 2 (N z)) ∈ FP :=
    oneVecS_FP (UnaryFn.const 2) hN id_mem_FP
  have ht : (fun z => tmat 2 (N z) (T z) (oneVecS 2 (N z))) ∈ FP :=
    tmat_FP (UnaryFn.const 2) hN hT he
  exact drop_mem_FP (binaryPrimeCode.solveS_FP (constFn_mem_FP []) ht he hN hN)
    (UnaryFn.const 1)

private theorem oneVecS_firstBasisVector {n : ℕ} {R : Type*} [Field R] [Algebra (ZMod 2) R]
    (b : Module.Basis (Fin n) (ZMod 2) R) (hn : 0 < n) :
    oneVecS 2 n = eltEnc 2 b (bv b 0) := by
  refine List.flatMap_congr fun l _ => ?_
  rw [crd_bv b hn]
  split_ifs <;> rfl

private theorem basis_multiplication_dot {n : ℕ} {R : Type*} [Field R] [Algebra (ZMod 2) R]
    (b : Module.Basis (Fin n) (ZMod 2) R) (a : R) (x : ℕ → ZMod 2) (i : ℕ) :
    (∑ j ∈ range n, crd b (a * bv b j) i * x j) =
      crd b (a * ∑ j ∈ range n, x j • bv b j) i := by
  rw [Finset.mul_sum, crd_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, crd_smul, mul_comm]

/-- The recovered coordinates are those of the field identity for any ordered input basis. -/
theorem tableIdentityS_eltEnc {n : ℕ} {R : Type*} [Field R] [Algebra (ZMod 2) R]
    (b : Module.Basis (Fin n) (ZMod 2) R) (hn : 0 < n) :
    tableIdentityS n (tabEnc 2 n (tabOf b)) = eltEnc 2 b 1 := by
  classical
  let a := bv b 0
  have ha : a ≠ 0 := by simpa [a, bv, hn] using b.ne_zero ⟨0, hn⟩
  let A (i j : ℕ) := crd b (a * bv b j) i
  let y (i : ℕ) := crd b a i
  have he : oneVecS 2 n = eltEnc 2 b a := oneVecS_firstBasisVector b hn
  have hA : tmat 2 n (tabEnc 2 n (tabOf b)) (oneVecS 2 n) =
      binaryPrimeCode.matEnc [] A n n := by
    rw [he, tmat_enc]
    rfl
  have hy : oneVecS 2 n = binaryPrimeCode.vecEnc [] y n := he
  have hSol : Solves A n n (fun j => crd b (1 : R) j) y := by
    intro i _
    change (∑ j ∈ range n, crd b (a * bv b j) i * crd b (1 : R) j) = crd b a i
    rw [basis_multiplication_dot, ← eq_sum_crd, mul_one]
  let M := gjRun n (n + 1) (augMat A y n)
  let r := rowStart M n (n + 1)
  have hFree : pivAt M (n + 1) r n = r := by
    by_contra h
    exact not_solves_of_piv n n A y h _ hSol
  have hx := solves_of_free n n A y hFree
  let v := solveVec M n r
  have hProd : a * (∑ j ∈ range n, v j • bv b j) = a * 1 := by
    refine eq_of_crd b fun i hi => ?_
    rw [mul_one, ← basis_multiplication_dot]
    exact hx i hi
  have hUnit : (∑ j ∈ range n, v j • bv b j) = 1 := mul_left_cancel₀ ha hProd
  dsimp only [tableIdentityS]
  rw [hA, hy, binaryPrimeCode.solveS_enc A y, List.singleton_append, List.drop_succ_cons,
    List.drop_zero]
  refine List.flatMap_congr fun j hj => ?_
  have hCoord := crd_sum_smul b v (List.mem_range.mp hj)
  change ucode 2 (v j).val = ucode 2 (crd b (1 : R) j).val
  rw [← hUnit, hCoord]

end FPFields
