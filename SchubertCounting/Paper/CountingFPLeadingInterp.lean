module

public import SchubertCounting.FPPolynomials.Degree
public import SchubertCounting.FPLinearAlgebra.GaussJordanSolveS
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Recovering the polynomials of the leading-data test by interpolation

Given distinct sample points and the values of a polynomial, solve the Vandermonde system
for its coefficients. Its size is one more than the polynomial degree bound.
-/

@[expose] public section

namespace Counting.LeadingCode

open Complexity LinearProgramming FPLinearAlgebra FPPolynomials Polynomial Matrix

variable (F : FieldCode)

/-- Powers of field elements on codes, with a unary exponent. -/
def powS (z x : List Bool) (k : ℕ) : List Bool :=
  loopN (fun _ y => fitTo (F.w z) (F.mul z y x)) k (F.one z)

/-- The powers on codes agree with the field powers. -/
theorem powS_enc (z : List Bool) (x : F.K z) (k : ℕ) :
    powS F z (F.enc z x) k = F.enc z (x ^ k) := by
  induction k with
  | zero => rw [pow_zero, ← F.one_eq]; rfl
  | succ k ih =>
    rw [powS, loopN_succ, ← powS, ih, F.mul_enc, fitTo_of_length (F.length_enc _ _), pow_succ]

/-- The powers on codes are computed in polynomial time. -/
theorem powS_FP {Z X : List Bool → List Bool} {K : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hK : UnaryFn K) :
    (fun z => powS F (Z z) (X z) (K z)) ∈ FP := by
  have hc : (fun z => Z (pairFst (pairFst z))) ∈ FP := mem_FP_comp ctx₂_mem_FP hZ
  exact loopN_mem_FP (step := fun z _ y => fitTo (F.w (Z z)) (F.mul (Z z) y (X z)))
    (fitTo_mem_FP (F.w_unary.comp hc)
      (F.mul_FP hc (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) (mem_FP_comp ctx₂_mem_FP hX)))
    (mem_FP_comp hZ F.one_FP) hK (F.w_unary.comp hZ)
    (fun _ _ _ _ => length_fitTo _ _) (fun z => F.length_one (Z z))

/-- The Vandermonde matrix from a vector of sample points. -/
def vandS (z : List Bool) (n : ℕ) (x : List Bool) : List Bool :=
  (List.range (n * n)).flatMap fun t => powS F z (F.blk z x (t / n)) (t % n)

/-- Each entry of the coded Vandermonde matrix is a power of its row's sample point. -/
theorem vandS_enc (z : List Bool) (n : ℕ) (x : ℕ → F.K z) :
    vandS F z n (F.vecEnc z x n) = F.matEnc z (fun i j => x i ^ j) n n := by
  refine List.flatMap_congr fun t ht => ?_
  rw [blk_vec _ (Nat.div_lt_of_lt_mul (List.mem_range.mp ht)), powS_enc]

/-- The coded Vandermonde matrix is built in polynomial time. -/
theorem vandS_FP {Z X : List Bool → List Bool} {N : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hN : UnaryFn N) :
    (fun z => vandS F (Z z) (N z) (X z)) ∈ FP := by
  have hZ₁ : (fun z => Z (pairFst z)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hN₁ := hN.comp pairFst_mem_FP
  exact flatMap_range_mem_FP' (hN.mul hN)
    (powS_FP F hZ₁ (F.blk_FP hZ₁ (mem_FP_comp pairFst_mem_FP hX) (UnaryFn.idx.div hN₁))
      (UnaryFn.idx.mod hN₁))

/-- Recover the polynomial coefficients from the sample points and values. -/
def interpS (z : List Bool) (n : ℕ) (x y : List Bool) : List Bool :=
  (F.solveS z n n (vandS F z n x) y).drop 1

/-- Interpolation recovers coefficients from more distinct points than the degree. -/
theorem interpS_poly {z : List Bool} {n : ℕ} {x : ℕ → F.K z} {P : (F.K z)[X]}
    (hx : Function.Injective fun i : Fin n => x i) (hP : P.natDegree < n) :
    interpS F z n (F.vecEnc z x n) (F.vecEnc z (fun i => P.eval (x i)) n) =
      polyEnc F z P n := by
  let A : ℕ → ℕ → F.K z := fun i j => x i ^ j
  let y : ℕ → F.K z := fun i => P.eval (x i)
  have hs : Solves A n n P.coeff y := by
    intro i _
    rw [show y i = P.eval (x i) from rfl, eval_eq_sum_range' hP]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let R := gjRun n (n + 1) (augMat A y n)
  let m := rowStart R n (n + 1)
  have hfree : pivAt R (n + 1) m n = m := by
    by_contra h
    exact not_solves_of_piv n n A y h _ hs
  have hv : Solves A n n (solveVec R n m) y := solves_of_free n n A y hfree
  let V : Matrix (Fin n) (Fin n) (F.K z) := vandermonde fun i => x i
  have hinj : Function.Injective (fun v => V *ᵥ v) :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det V).mpr
      (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx)))
  have heq : (fun i : Fin n => solveVec R n m i) = fun i : Fin n => P.coeff i := by
    apply hinj
    funext i
    simp only [V, mulVec, dotProduct, vandermonde_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => x i ^ j * solveVec R n m j),
      Fin.sum_univ_eq_sum_range (fun j => x i ^ j * P.coeff j)]
    exact (hv i i.isLt).trans (hs i i.isLt).symm
  rw [interpS, vandS_enc, F.solveS_enc, List.singleton_append, List.drop_succ_cons,
    List.drop_zero, polyEnc]
  exact vecEnc_congr fun j hj => congrFun heq ⟨j, hj⟩

/-- Interpolation on codes is polynomial-time. -/
theorem interpS_FP {Z X Y : List Bool → List Bool} {N : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) (hN : UnaryFn N) :
    (fun z => interpS F (Z z) (N z) (X z) (Y z)) ∈ FP :=
  drop_mem_FP (F.solveS_FP hZ (vandS_FP F hZ hX hN) hY hN hN) (UnaryFn.const 1)

end Counting.LeadingCode
