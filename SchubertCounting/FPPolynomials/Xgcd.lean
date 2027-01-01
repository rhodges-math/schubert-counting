module

public import SchubertCounting.FPPolynomials.XgcdMath

/-!
# The extended Euclidean algorithm on codes of polynomials

`FPPolynomials.xgcdRunS` runs the extended Euclidean algorithm `FPPolynomials.xRun` on codes of
`N` coefficients; the state is the code of the three pairs (`FPPolynomials.xEnc`). For
`deg f, deg g < N` it computes the run, in polynomial time. The codes of `gcd f g`
(`FPPolynomials.xgcdS`) and of Bezout coefficients `s`, `t` with `gcd f g = s f + t g`
(`FPPolynomials.bezAS`, `FPPolynomials.bezBS`) are read from the final state.

## Main results

* `FPPolynomials.xgcdRunS_eq`: the run on codes computes the run `FPPolynomials.xRun`.
* `FPPolynomials.xgcdRunS_FP`: it is polynomial-time.
-/

@[expose] public section

namespace FPPolynomials

open Complexity LinearProgramming FPLinearAlgebra Polynomial

variable (F : FieldCode)

/-- Part `i` of a string made of codes of pairs. -/
def pairP (z : List Bool) (N : ℕ) (s : List Bool) (i : ℕ) : List Bool :=
  blockOf (N * F.w z + N * F.w z) s i

/-- The code of a state of the extended Euclidean algorithm: the codes of its three pairs. -/
noncomputable def xEnc (z : List Bool) (N : ℕ)
    (s : ((F.K z)[X] × (F.K z)[X]) × ((F.K z)[X] × (F.K z)[X]) × ((F.K z)[X] × (F.K z)[X])) :
    List Bool :=
  pairEnc F z N s.1 ++ (pairEnc F z N s.2.1 ++ pairEnc F z N s.2.2)

/-- The map `(x, y) ↦ (y - q x, x)` on codes. -/
def mqS (z : List Bool) (N : ℕ) (qs p : List Bool) : List Bool :=
  subP F z N (partP F z N p 1) (mulP F z N qs (partP F z N p 0)) ++ partP F z N p 0

/-- The quotient `b / a` of a state on codes. -/
def xQuoS (z : List Bool) (N : ℕ) (s : List Bool) : List Bool :=
  quoS F z N (partP F z N (pairP F z N s 0) 1) (partP F z N (pairP F z N s 0) 0)

/-- **One step of the extended Euclidean algorithm on codes.** -/
def xStepS (z : List Bool) (N : ℕ) (s : List Bool) : List Bool :=
  if isZeroP F z N (partP F z N (pairP F z N s 0) 0) then s else
    mqS F z N (xQuoS F z N s) (pairP F z N s 0) ++
      (mqS F z N (xQuoS F z N s) (pairP F z N s 1) ++ mqS F z N (xQuoS F z N s) (pairP F z N s 2))

/-- The code of `1` on `N` coefficients. -/
def oneP (z : List Bool) (N : ℕ) : List Bool := monoP F z N 0 (F.one z)

/-- **The extended Euclidean algorithm on codes**: `N` steps from the code of
`((f, g), (1, 0), (0, 1))`. -/
def xgcdRunS (z : List Bool) (N : ℕ) (fs gs : List Bool) : List Bool :=
  loopN (fun _ s => xStepS F z N s) N
    ((fs ++ gs) ++ ((oneP F z N ++ F.xsZero z N) ++ (F.xsZero z N ++ oneP F z N)))

/-- The gcd returned by the extended Euclidean algorithm on codes. -/
def xgcdS (z : List Bool) (N : ℕ) (fs gs : List Bool) : List Bool :=
  partP F z N (pairP F z N (xgcdRunS F z N fs gs) 0) 1

/-- The Bezout coefficient of `f` on codes. -/
def bezAS (z : List Bool) (N : ℕ) (fs gs : List Bool) : List Bool :=
  partP F z N (pairP F z N (xgcdRunS F z N fs gs) 1) 1

/-- The Bezout coefficient of `g` on codes. -/
def bezBS (z : List Bool) (N : ℕ) (fs gs : List Bool) : List Bool :=
  partP F z N (pairP F z N (xgcdRunS F z N fs gs) 2) 1

variable {F} {z : List Bool} {N : ℕ}

/-- The code of a pair has `2 N` codes. -/
theorem length_pairEnc (s : (F.K z)[X] × (F.K z)[X]) :
    (pairEnc F z N s).length = N * F.w z + N * F.w z := by
  rw [pairEnc, List.length_append, length_polyEnc, length_polyEnc]

/-- Reading the pairs of the code of a state. -/
theorem pairP_xEnc (s : ((F.K z)[X] × (F.K z)[X]) × ((F.K z)[X] × (F.K z)[X]) ×
    ((F.K z)[X] × (F.K z)[X])) :
    pairP F z N (xEnc F z N s) 0 = pairEnc F z N s.1 ∧
      pairP F z N (xEnc F z N s) 1 = pairEnc F z N s.2.1 ∧
      pairP F z N (xEnc F z N s) 2 = pairEnc F z N s.2.2 := by
  refine ⟨blockOf_head (length_pairEnc _) _, ?_, ?_⟩
  · rw [pairP, xEnc, blockOf_tail (length_pairEnc _), blockOf_head (length_pairEnc _)]
  · rw [pairP, xEnc, blockOf_tail (length_pairEnc _), blockOf_tail (length_pairEnc _),
      blockOf_self (length_pairEnc _)]

/-- The map `(x, y) ↦ (y - q x, x)` on codes. -/
theorem mqS_pairEnc (q : (F.K z)[X]) (p : (F.K z)[X] × (F.K z)[X]) :
    mqS F z N (polyEnc F z q N) (pairEnc F z N p) = pairEnc F z N (mq q p) := by
  rw [mqS, partP_pairEnc_zero, partP_pairEnc_one, mulP_poly, subP_poly]
  rfl

/-- The code of `1`. -/
theorem oneP_eq : oneP F z N = polyEnc F z 1 N := by
  rw [oneP, F.one_eq, monoP_poly, map_one, pow_zero, one_mul]

/-- **One step on codes computes one step of the extended Euclidean algorithm.** -/
theorem xStepS_xEnc {s : ((F.K z)[X] × (F.K z)[X]) × ((F.K z)[X] × (F.K z)[X]) ×
    ((F.K z)[X] × (F.K z)[X])} (ha : s.1.1.degree < N) (hb : s.1.2.degree < N) :
    xStepS F z N (xEnc F z N s) = xEnc F z N (xStep s) := by
  obtain ⟨h0, h1, h2⟩ := pairP_xEnc (N := N) s
  unfold xStepS xQuoS xStep
  rw [h0, h1, h2, partP_pairEnc_zero, partP_pairEnc_one, isZeroP_poly ha]
  by_cases h : s.1.1 = 0
  · simp only [h, decide_true, ↓reduceIte]
  · rw [decide_eq_false h]
    simp only [Bool.false_eq_true, ↓reduceIte, h]
    rw [quoS_poly h hb ha, mqS_pairEnc, mqS_pairEnc, mqS_pairEnc]
    rfl

/-- **The run on codes computes the run**, for `deg f, deg g < N`. -/
theorem xgcdRunS_eq {f g : (F.K z)[X]} (hf : f.degree < N) (hg : g.degree < N) :
    xgcdRunS F z N (polyEnc F z f N) (polyEnc F z g N) = xEnc F z N (xRun f g N) := by
  unfold xgcdRunS
  rw [oneP_eq, xsZero_eq_polyEnc]
  refine loopN_semiconj (xEnc F z N) (fun _ s => xStepS F z N s) (fun _ s => xStep s)
    ((f, g), (1, 0), (0, 1)) N fun i hi => ?_
  have hi' := gcdRun_inv hf hg i hi.le
  rw [← xRun_fst f g i] at hi'
  exact xStepS_xEnc hi'.2.1 hi'.2.2.1

/-! ### Polynomial time -/

variable (F)

/-- The map on codes has `2 N` codes. -/
theorem length_mqS (z : List Bool) (N : ℕ) (qs p : List Bool) :
    (mqS F z N qs p).length = N * F.w z + N * F.w z := by
  rw [mqS, List.length_append, length_subP, partP, length_blockOf]

/-- One step keeps the length `6 N` codes. -/
theorem length_xStepS (z : List Bool) (N : ℕ) {s : List Bool}
    (hs : s.length = (N * F.w z + N * F.w z) +
      ((N * F.w z + N * F.w z) + (N * F.w z + N * F.w z))) :
    (xStepS F z N s).length = (N * F.w z + N * F.w z) +
      ((N * F.w z + N * F.w z) + (N * F.w z + N * F.w z)) := by
  unfold xStepS
  split_ifs
  · exact hs
  · rw [List.length_append, List.length_append, length_mqS, length_mqS, length_mqS]

variable {Z FS GS : List Bool → List Bool} {Nn : List Bool → ℕ} (hZ : Z ∈ FP) (hN : UnaryFn Nn)
include hZ hN

/-- Reading a pair is polynomial-time. -/
theorem pairP_FP {S : List Bool → List Bool} {I : List Bool → ℕ} (hS : S ∈ FP) (hI : UnaryFn I) :
    (fun q => pairP F (Z q) (Nn q) (S q) (I q)) ∈ FP := by
  have hw := hN.mul (F.w_unary.comp hZ)
  exact blockOf_mem_FP (hw.add hw) hS hI

/-- The map on codes is polynomial-time. -/
theorem mqS_FP {QS P : List Bool → List Bool} (hQ : QS ∈ FP) (hP : P ∈ FP) :
    (fun q => mqS F (Z q) (Nn q) (QS q) (P q)) ∈ FP := by
  have h0 := partP_FP F hZ hN hP (UnaryFn.const 0)
  exact Cobham.appendFn_mem_FP (subP_FP F hZ hN (partP_FP F hZ hN hP (UnaryFn.const 1))
    (mulP_FP F hZ hN hQ h0)) h0

/-- One step on codes is polynomial-time. -/
theorem xStepS_FP {S : List Bool → List Bool} (hS : S ∈ FP) :
    (fun q => xStepS F (Z q) (Nn q) (S q)) ∈ FP := by
  have hp0 := pairP_FP F hZ hN hS (UnaryFn.const 0)
  have hq : (fun q => xQuoS F (Z q) (Nn q) (S q)) ∈ FP :=
    quoS_FP F hZ hN (partP_FP F hZ hN hp0 (UnaryFn.const 1))
      (partP_FP F hZ hN hp0 (UnaryFn.const 0)) fun q => length_blockOf _ _ _
  exact FPPred.ite_mem_FP (isZeroP_pred F hZ hN (partP_FP F hZ hN hp0 (UnaryFn.const 0))) hS
    (Cobham.appendFn_mem_FP (mqS_FP F hZ hN hq hp0) (Cobham.appendFn_mem_FP
      (mqS_FP F hZ hN hq (pairP_FP F hZ hN hS (UnaryFn.const 1)))
      (mqS_FP F hZ hN hq (pairP_FP F hZ hN hS (UnaryFn.const 2)))))

/-- **The extended Euclidean algorithm on codes is polynomial-time**, on codes of length
`N w`. -/
theorem xgcdRunS_FP (hFS : FS ∈ FP) (hGS : GS ∈ FP)
    (hlf : ∀ q, (FS q).length = Nn q * F.w (Z q)) (hlg : ∀ q, (GS q).length = Nn q * F.w (Z q)) :
    (fun q => xgcdRunS F (Z q) (Nn q) (FS q) (GS q)) ∈ FP := by
  have hw := hN.mul (F.w_unary.comp hZ)
  have hone : (fun q => oneP F (Z q) (Nn q)) ∈ FP :=
    monoP_FP F hZ hN (UnaryFn.const 0) (F.one_FP' hZ)
  have h0 := F.xsZero_FP hZ hN
  refine loopN_mem_FP (step := fun q _ s => xStepS F (Z q) (Nn q) s)
    (xStepS_FP F (mem_FP_comp ctx₂_mem_FP hZ) (hN.comp ctx₂_mem_FP)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hFS hGS) (Cobham.appendFn_mem_FP
      (Cobham.appendFn_mem_FP hone h0) (Cobham.appendFn_mem_FP h0 hone))) hN
    ((hw.add hw).add ((hw.add hw).add (hw.add hw))) (fun q _ _ hs => length_xStepS F _ _ hs)
    fun q => ?_
  simp only [List.length_append, hlf, hlg, oneP, length_monoP, length_xsZero]

end FPPolynomials
