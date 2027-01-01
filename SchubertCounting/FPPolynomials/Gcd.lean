module

public import SchubertCounting.FPPolynomials.Div

/-!
# Euclid's algorithm on codes of polynomials

Euclid's algorithm on a pair `(a, b)` replaces it by `(b % a, a)` while `a ≠ 0`
(`FPPolynomials.gcdStep`), which keeps `gcd a b` (`EuclideanDomain.gcd_val`). From `(f, g)` with
`deg f < N`, the degree of `a` drops at every step, so after `N` steps `a = 0` and `b` is
`EuclideanDomain.gcd f g` (`FPPolynomials.gcdRun_snd`). `FPPolynomials.gcdS` runs it on codes of
`N` coefficients, in polynomial time. `FPPolynomials.monicS` divides by the leading coefficient,
so `monicS (gcdS f g)` is the code of the normalized (monic) gcd
(`FPPolynomials.gcdMonic_poly`).

## Main results

* `FPPolynomials.gcdS_poly`, `FPPolynomials.gcdS_FP`: the gcd on codes.
* `FPPolynomials.gcdMonic_poly`: the monic gcd on codes.
-/

@[expose] public section

namespace FPPolynomials

open Complexity LinearProgramming FPLinearAlgebra Polynomial

section Math

variable {K : Type*} [Field K] [DecidableEq K]

/-- **One step of Euclid's algorithm**: `(a, b) ↦ (b % a, a)` if `a ≠ 0`. -/
noncomputable def gcdStep (s : K[X] × K[X]) : K[X] × K[X] :=
  if s.1 = 0 then s else (s.2 % s.1, s.1)

/-- The size of a polynomial: `natDeg a + 1`, and `0` for `a = 0`. -/
noncomputable def psize (a : K[X]) : ℕ := if a = 0 then 0 else a.natDegree + 1

/-- **The invariant of Euclid's algorithm** after `k ≤ N` steps from `(f, g)`: the gcd is kept,
both entries have degree `< N`, and the size of the first is at most `N - k`. -/
theorem gcdRun_inv {N : ℕ} {f g : K[X]} (hf : f.degree < N) (hg : g.degree < N) :
    ∀ k ≤ N, EuclideanDomain.gcd (loopN (fun _ s => gcdStep s) k (f, g)).1
        (loopN (fun _ s => gcdStep s) k (f, g)).2 = EuclideanDomain.gcd f g ∧
      (loopN (fun _ s => gcdStep s) k (f, g)).1.degree < N ∧
      (loopN (fun _ s => gcdStep s) k (f, g)).2.degree < N ∧
      psize (loopN (fun _ s => gcdStep s) k (f, g)).1 ≤ N - k
  | 0, _ => by
    show EuclideanDomain.gcd f g = _ ∧ f.degree < N ∧ g.degree < N ∧ psize f ≤ N - 0
    refine ⟨rfl, hf, hg, ?_⟩
    unfold psize
    split_ifs with h0
    · exact Nat.zero_le _
    · have := (natDegree_lt_iff_degree_lt h0).mpr hf
      omega
  | k + 1, hk => by
    obtain ⟨h1, h2, h3, h4⟩ := gcdRun_inv hf hg k (by omega)
    rw [loopN_succ]
    set s := loopN (fun _ s => gcdStep s) k (f, g)
    unfold gcdStep
    split_ifs with h0
    · refine ⟨h1, h2, h3, ?_⟩
      rw [h0]
      simp [psize]
    · have hlt := degree_mod_lt s.2 h0
      refine ⟨by rw [← h1, EuclideanDomain.gcd_val s.1 s.2], hlt.trans h2, h2, ?_⟩
      have hs : psize s.1 = s.1.natDegree + 1 := by simp only [psize, h0, ↓reduceIte]
      unfold psize
      split_ifs with hr
      · exact Nat.zero_le _
      · have := natDegree_lt_natDegree hr hlt
        omega

/-- **Euclid's algorithm computes the gcd** after `N` steps, for `deg f, deg g < N`. -/
theorem gcdRun_snd {N : ℕ} {f g : K[X]} (hf : f.degree < N) (hg : g.degree < N) :
    (loopN (fun _ s => gcdStep s) N (f, g)).2 = EuclideanDomain.gcd f g := by
  obtain ⟨h1, -, -, h4⟩ := gcdRun_inv hf hg N le_rfl
  have h0 : (loopN (fun _ s => gcdStep s) N (f, g)).1 = 0 := by
    by_contra h
    simp only [psize, h, ↓reduceIte] at h4
    omega
  rw [← h1, h0, EuclideanDomain.gcd_zero_left]

end Math

variable (F : FieldCode)

/-- One step of Euclid's algorithm on codes. -/
def gcdStepS (z : List Bool) (N : ℕ) (s : List Bool) : List Bool :=
  if isZeroP F z N (partP F z N s 0) then s
  else remS F z N (partP F z N s 1) (partP F z N s 0) ++ partP F z N s 0

/-- **The gcd on codes**: `N` steps of Euclid's algorithm from the code of `(f, g)`, then the
second part. -/
def gcdS (z : List Bool) (N : ℕ) (fs gs : List Bool) : List Bool :=
  partP F z N (loopN (fun _ s => gcdStepS F z N s) N (fs ++ gs)) 1

/-- Division by the leading coefficient on codes. -/
def monicS (z : List Bool) (N : ℕ) (x : List Bool) : List Bool :=
  smulP F z N (F.inv z (lcP F z N x)) x

variable {F} {z : List Bool} {N : ℕ}

/-- One step on codes computes one step of Euclid's algorithm. -/
theorem gcdStepS_pairEnc {s : (F.K z)[X] × (F.K z)[X]} (ha : s.1.degree < N)
    (hb : s.2.degree < N) : gcdStepS F z N (pairEnc F z N s) = pairEnc F z N (gcdStep s) := by
  unfold gcdStepS gcdStep
  rw [partP_pairEnc_zero, partP_pairEnc_one, isZeroP_poly ha]
  by_cases h : s.1 = 0
  · simp only [h, decide_true, ↓reduceIte]
  · rw [decide_eq_false h]
    simp only [Bool.false_eq_true, ↓reduceIte, h]
    rw [remS_poly h hb ha]
    rfl

/-- **The gcd on codes**, for `deg f, deg g < N`. -/
theorem gcdS_poly {f g : (F.K z)[X]} (hf : f.degree < N) (hg : g.degree < N) :
    gcdS F z N (polyEnc F z f N) (polyEnc F z g N) = polyEnc F z (EuclideanDomain.gcd f g) N := by
  unfold gcdS
  rw [show polyEnc F z f N ++ polyEnc F z g N = pairEnc F z N (f, g) from rfl]
  rw [loopN_semiconj (pairEnc F z N) (fun _ s => gcdStepS F z N s) (fun _ s => gcdStep s) (f, g)
    N fun i hi => gcdStepS_pairEnc (gcdRun_inv hf hg i hi.le).2.1 (gcdRun_inv hf hg i hi.le).2.2.1,
    partP_pairEnc_one, gcdRun_snd hf hg]

/-- **Division by the leading coefficient on codes**, for `deg f < N`. -/
theorem monicS_poly {f : (F.K z)[X]} (hN : 0 < N) (hf : f.degree < N) :
    monicS F z N (polyEnc F z f N) = polyEnc F z (C f.leadingCoeff⁻¹ * f) N := by
  rw [monicS, lcP_poly hN hf, F.inv_enc, smulP_poly]

/-- Division by the leading coefficient is the normalization. -/
theorem C_inv_mul_eq_normalize {K : Type*} [Field K] [DecidableEq K] (f : K[X]) :
    C f.leadingCoeff⁻¹ * f = normalize f := by
  rcases eq_or_ne f 0 with h | h
  · rw [h, mul_zero, normalize_zero]
  · rw [normalize_apply, coe_normUnit_of_ne_zero h, mul_comm]

/-- **The monic gcd on codes**: `monicS (gcdS f g)` is the code of the normalized gcd, which
is monic unless `f = g = 0` (`Polynomial.monic_normalize`). -/
theorem gcdMonic_poly {f g : (F.K z)[X]} (hN : 0 < N) (hf : f.degree < N) (hg : g.degree < N) :
    monicS F z N (gcdS F z N (polyEnc F z f N) (polyEnc F z g N)) =
      polyEnc F z (normalize (EuclideanDomain.gcd f g)) N := by
  have hd : (EuclideanDomain.gcd f g).degree < N := by
    rcases eq_or_ne f 0 with h0 | h0
    · rw [h0, EuclideanDomain.gcd_zero_left]
      exact hg
    · exact (degree_le_of_dvd (EuclideanDomain.gcd_dvd_left f g) h0).trans_lt hf
  rw [gcdS_poly hf hg, monicS_poly hN hd, C_inv_mul_eq_normalize]

/-! ### Polynomial time -/

variable (F)

/-- One step of Euclid's algorithm keeps the length `2 N w`. -/
theorem length_gcdStepS (z : List Bool) (N : ℕ) {s : List Bool}
    (hs : s.length = N * F.w z + N * F.w z) :
    (gcdStepS F z N s).length = N * F.w z + N * F.w z := by
  unfold gcdStepS
  split_ifs
  · exact hs
  · simp only [List.length_append, remS, partP, length_blockOf]

variable {Z FS GS X : List Bool → List Bool} {Nn : List Bool → ℕ} (hZ : Z ∈ FP) (hN : UnaryFn Nn)
include hZ hN

/-- One step of Euclid's algorithm on codes is polynomial-time. -/
theorem gcdStepS_FP {S : List Bool → List Bool} (hS : S ∈ FP) :
    (fun q => gcdStepS F (Z q) (Nn q) (S q)) ∈ FP := by
  have h0 := partP_FP F hZ hN hS (UnaryFn.const 0)
  have h1 := partP_FP F hZ hN hS (UnaryFn.const 1)
  exact FPPred.ite_mem_FP (isZeroP_pred F hZ hN h0) hS (Cobham.appendFn_mem_FP
    (remS_FP F hZ hN h1 h0 fun q => length_blockOf _ _ _) h0)

/-- **The gcd on codes is polynomial-time**, on codes of length `N w`. -/
theorem gcdS_FP (hFS : FS ∈ FP) (hGS : GS ∈ FP) (hlf : ∀ q, (FS q).length = Nn q * F.w (Z q))
    (hlg : ∀ q, (GS q).length = Nn q * F.w (Z q)) :
    (fun q => gcdS F (Z q) (Nn q) (FS q) (GS q)) ∈ FP := by
  have hw := F.w_unary.comp hZ
  refine partP_FP F hZ hN (loopN_mem_FP (step := fun q _ s => gcdStepS F (Z q) (Nn q) s)
    (gcdStepS_FP F (mem_FP_comp ctx₂_mem_FP hZ) (hN.comp ctx₂_mem_FP)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
    (Cobham.appendFn_mem_FP hFS hGS) hN ((hN.mul hw).add (hN.mul hw))
    (fun q _ _ hs => length_gcdStepS F _ _ hs) fun q => ?_) (UnaryFn.const 1)
  rw [List.length_append, hlf, hlg]

/-- Division by the leading coefficient on codes is polynomial-time. -/
theorem monicS_FP (hX : X ∈ FP) : (fun q => monicS F (Z q) (Nn q) (X q)) ∈ FP :=
  smulP_FP F hZ hN (F.inv_FP hZ (lcP_FP F hZ hN hX)) hX

end FPPolynomials
