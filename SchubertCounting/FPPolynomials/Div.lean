module

public import SchubertCounting.FPPolynomials.Degree
public import SchubertCounting.FPPolynomials.DivMath

/-!
# Division with remainder on codes of polynomials

`FPPolynomials.divRunS` runs the long division `FPPolynomials.divRun` on codes of `N`
coefficients: the state is the code of the quotient followed by the code of the remainder; the
degree and the inverse of the leading coefficient of the divisor are read from its code once.
For `g ≠ 0` with `deg f, deg g < N`, `FPPolynomials.quoS` and `FPPolynomials.remS` return the
codes of `f / g` and `f % g`, in polynomial time.

## Main results

* `FPPolynomials.quoS_poly`, `FPPolynomials.remS_poly`: quotient and remainder on codes.
* `FPPolynomials.quoS_FP`, `FPPolynomials.remS_FP`: they are polynomial-time.
-/

@[expose] public section

namespace FPPolynomials

open Complexity LinearProgramming FPLinearAlgebra Polynomial

variable (F : FieldCode)

/-- The code of a pair of polynomials: the code of the first, then the code of the second. -/
noncomputable def pairEnc (z : List Bool) (N : ℕ) (s : (F.K z)[X] × (F.K z)[X]) : List Bool :=
  polyEnc F z s.1 N ++ polyEnc F z s.2 N

/-- **One step of long division on codes** at position `j`; `d` is the degree of the divisor,
`gs` its code and `li` the code of the inverse of its leading coefficient. -/
def divStepS (z : List Bool) (N d : ℕ) (gs li : List Bool) (j : ℕ) (s : List Bool) :
    List Bool :=
  if d ≤ j then
    addP F z N (partP F z N s 0)
        (monoP F z N (j - d) (F.mul z (F.blk z (partP F z N s 1) j) li)) ++
      subP F z N (partP F z N s 1)
        (shiftP F z N (j - d) (smulP F z N (F.mul z (F.blk z (partP F z N s 1) j) li) gs))
  else s

/-- **Long division on codes**, from the code of `(0, f)`. -/
def divRunS (z : List Bool) (N : ℕ) (fs gs : List Bool) : List Bool :=
  loopN (fun k s => divStepS F z N (topP F z N gs) gs (F.inv z (lcP F z N gs)) (N - 1 - k) s) N
    (F.xsZero z N ++ fs)

/-- The quotient on codes. -/
def quoS (z : List Bool) (N : ℕ) (fs gs : List Bool) : List Bool :=
  partP F z N (divRunS F z N fs gs) 0

/-- The remainder on codes. -/
def remS (z : List Bool) (N : ℕ) (fs gs : List Bool) : List Bool :=
  partP F z N (divRunS F z N fs gs) 1

variable {F} {z : List Bool} {N : ℕ}

/-- The first part of the code of a pair. -/
theorem partP_pairEnc_zero (s : (F.K z)[X] × (F.K z)[X]) :
    partP F z N (pairEnc F z N s) 0 = polyEnc F z s.1 N :=
  blockOf_head (length_polyEnc F z N _) _

/-- The second part of the code of a pair. -/
theorem partP_pairEnc_one (s : (F.K z)[X] × (F.K z)[X]) :
    partP F z N (pairEnc F z N s) 1 = polyEnc F z s.2 N := by
  rw [partP, pairEnc, blockOf_tail (length_polyEnc F z N _), blockOf_self (length_polyEnc F z N _)]

/-- The code of `0` on `N` coefficients. -/
theorem xsZero_eq_polyEnc : F.xsZero z N = polyEnc F z 0 N :=
  flatMap_eq_vecEnc fun i _ => by rw [coeff_zero, F.zero_eq]

/-- **One step on codes computes one step of long division.** -/
theorem divStepS_pairEnc {g : (F.K z)[X]} {j : ℕ} (hj : j < N) (s : (F.K z)[X] × (F.K z)[X]) :
    divStepS F z N g.natDegree (polyEnc F z g N) (F.enc z g.leadingCoeff⁻¹) j (pairEnc F z N s) =
      pairEnc F z N (divStep g j s) := by
  unfold divStepS divStep
  rw [partP_pairEnc_zero, partP_pairEnc_one]
  split_ifs with hd
  · rw [blk_polyEnc hj, F.mul_enc, monoP_poly, addP_poly, smulP_poly, shiftP_poly, subP_poly]
    rfl
  · rfl

/-- **Long division on codes**, for `g ≠ 0` and `deg f, deg g < N`. -/
theorem divRunS_poly {f g : (F.K z)[X]} (hg0 : g ≠ 0) (hf : f.degree < N) (hg : g.degree < N) :
    divRunS F z N (polyEnc F z f N) (polyEnc F z g N) = pairEnc F z N (f / g, f % g) := by
  have hN : 0 < N := by
    have := (natDegree_lt_iff_degree_lt hg0).mpr hg
    omega
  unfold divRunS
  rw [topP_poly hg, lcP_poly hN hg, F.inv_enc, xsZero_eq_polyEnc,
    show polyEnc F z 0 N ++ polyEnc F z f N = pairEnc F z N (0, f) from rfl,
    loopN_semiconj (pairEnc F z N) _ (fun k s => divStep g (N - 1 - k) s) (0, f) N
      fun k hk => divStepS_pairEnc (by omega) _]
  rw [← divRun, divRun_eq hg0 hf]

/-- **The quotient on codes.** -/
theorem quoS_poly {f g : (F.K z)[X]} (hg0 : g ≠ 0) (hf : f.degree < N) (hg : g.degree < N) :
    quoS F z N (polyEnc F z f N) (polyEnc F z g N) = polyEnc F z (f / g) N := by
  rw [quoS, divRunS_poly hg0 hf hg, partP_pairEnc_zero]

/-- **The remainder on codes.** -/
theorem remS_poly {f g : (F.K z)[X]} (hg0 : g ≠ 0) (hf : f.degree < N) (hg : g.degree < N) :
    remS F z N (polyEnc F z f N) (polyEnc F z g N) = polyEnc F z (f % g) N := by
  rw [remS, divRunS_poly hg0 hf hg, partP_pairEnc_one]

/-! ### Polynomial time -/

variable (F)

/-- One step keeps the length `2 N w`. -/
theorem length_divStepS (z : List Bool) (N d : ℕ) (gs li : List Bool) (j : ℕ) {s : List Bool}
    (hs : s.length = N * F.w z + N * F.w z) :
    (divStepS F z N d gs li j s).length = N * F.w z + N * F.w z := by
  unfold divStepS
  split_ifs
  · rw [List.length_append, length_addP, length_subP]
  · exact hs

/-- The code of `0` has `N` codes. -/
theorem length_xsZero (z : List Bool) (N : ℕ) : (F.xsZero z N).length = N * F.w z :=
  length_flatMap_range_const _ _ _ fun _ => F.length_zero z

variable {Z FS GS : List Bool → List Bool} {Nn : List Bool → ℕ} (hZ : Z ∈ FP) (hN : UnaryFn Nn)
include hZ hN

/-- One step of long division on codes is polynomial-time. -/
theorem divStepS_FP {GS LI S : List Bool → List Bool} {D J : List Bool → ℕ} (hD : UnaryFn D)
    (hGS : GS ∈ FP) (hLI : LI ∈ FP) (hJ : UnaryFn J) (hS : S ∈ FP) :
    (fun q => divStepS F (Z q) (Nn q) (D q) (GS q) (LI q) (J q) (S q)) ∈ FP := by
  have hR := partP_FP F hZ hN hS (UnaryFn.const 1)
  have hQ := partP_FP F hZ hN hS (UnaryFn.const 0)
  have hc := F.mul_FP hZ (F.blk_FP hZ hR hJ) hLI
  exact FPPred.ite_mem_FP (FPPred.le hD hJ) (Cobham.appendFn_mem_FP
    (addP_FP F hZ hN hQ (monoP_FP F hZ hN (hJ.sub hD) hc))
    (subP_FP F hZ hN hR (shiftP_FP F hZ hN (hJ.sub hD) (smulP_FP F hZ hN hc hGS)))) hS

/-- **Long division on codes is polynomial-time**, on dividend codes of length `N w`. -/
theorem divRunS_FP (hFS : FS ∈ FP) (hGS : GS ∈ FP)
    (hlen : ∀ q, (FS q).length = Nn q * F.w (Z q)) :
    (fun q => divRunS F (Z q) (Nn q) (FS q) (GS q)) ∈ FP := by
  have hZ2 := mem_FP_comp ctx₂_mem_FP hZ
  have hN2 := hN.comp ctx₂_mem_FP
  have hG2 := mem_FP_comp ctx₂_mem_FP hGS
  have hw := F.w_unary.comp hZ
  exact loopN_mem_FP (step := fun q k s => divStepS F (Z q) (Nn q) (topP F (Z q) (Nn q) (GS q))
      (GS q) (F.inv (Z q) (lcP F (Z q) (Nn q) (GS q))) (Nn q - 1 - k) s)
    (divStepS_FP F hZ2 hN2 (topP_unary F hZ2 hN2 hG2) hG2 (F.inv_FP hZ2 (lcP_FP F hZ2 hN2 hG2))
      ((hN2.sub (UnaryFn.const 1)).sub UnaryFn.idx) (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
    (Cobham.appendFn_mem_FP (F.xsZero_FP hZ hN) hFS) hN ((hN.mul hw).add (hN.mul hw))
    (fun q _ _ hs => length_divStepS F _ _ _ _ _ _ hs)
    fun q => by rw [List.length_append, length_xsZero, hlen]

/-- The quotient on codes is polynomial-time. -/
theorem quoS_FP (hFS : FS ∈ FP) (hGS : GS ∈ FP) (hlen : ∀ q, (FS q).length = Nn q * F.w (Z q)) :
    (fun q => quoS F (Z q) (Nn q) (FS q) (GS q)) ∈ FP :=
  partP_FP F hZ hN (divRunS_FP F hZ hN hFS hGS hlen) (UnaryFn.const 0)

/-- The remainder on codes is polynomial-time. -/
theorem remS_FP (hFS : FS ∈ FP) (hGS : GS ∈ FP) (hlen : ∀ q, (FS q).length = Nn q * F.w (Z q)) :
    (fun q => remS F (Z q) (Nn q) (FS q) (GS q)) ∈ FP :=
  partP_FP F hZ hN (divRunS_FP F hZ hN hFS hGS hlen) (UnaryFn.const 1)

end FPPolynomials
