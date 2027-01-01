module

public import SchubertCounting.FPPolynomials.Xgcd
public import SchubertCounting.FPPolynomials.PowModMath

/-!
# Powers modulo a polynomial on codes

`FPPolynomials.powModS` computes `b^e % q` from the codes of `q ≠ 0` and `b` on `N`
coefficients and the binary digits `E` of `e` (least significant first): the inputs are written
on `2 N` coefficients (`FPPolynomials.padP`), `b` is reduced modulo `q`, and repeated squaring
(`FPPolynomials.pmRun`) runs on codes of `2 N` coefficients, where all products of reduced
polynomials fit. The time is polynomial in `N`, the width of the codes and the length of `E`.

## Main results

* `FPPolynomials.powModS_poly`: **`powModS` returns the code of `b^(binValLE E) % q`.**
* `FPPolynomials.powModS_FP`: it is polynomial-time.
-/

@[expose] public section

namespace FPPolynomials

open Complexity LinearProgramming FPLinearAlgebra Polynomial

variable (F : FieldCode)

/-- A code of `N` coefficients written on `M` coefficients: cut, or padded with codes of `0`. -/
def padP (z : List Bool) (N M : ℕ) (x : List Bool) : List Bool :=
  (List.range M).flatMap fun i => if i < N then F.blk z x i else F.zero z

/-- One step of repeated squaring on codes of `M` coefficients. -/
def pmStepS (z : List Bool) (M : ℕ) (qs bs : List Bool) (bit : Bool) (acc : List Bool) :
    List Bool :=
  if bit then remS F z M (mulP F z M (remS F z M (mulP F z M acc acc) qs) bs) qs
  else remS F z M (mulP F z M acc acc) qs

/-- **Powers modulo a polynomial on codes**: from the codes of `q`, `b` on `N` coefficients and
the binary digits `E`, the code of `b^(binValLE E) % q` on `N` coefficients. -/
def powModS (z : List Bool) (N : ℕ) (qs bs E : List Bool) : List Bool :=
  padP F z (2 * N) N (loopN (fun k acc => pmStepS F z (2 * N) (padP F z N (2 * N) qs)
      (remS F z (2 * N) (padP F z N (2 * N) bs) (padP F z N (2 * N) qs)) (pmBit E k) acc)
    E.length (remS F z (2 * N) (oneP F z (2 * N)) (padP F z N (2 * N) qs)))

variable {F} {z : List Bool}

/-- **Writing a code on another number of coefficients.** -/
theorem padP_poly {N M : ℕ} {f : (F.K z)[X]} (h : ∀ i, N ≤ i → i < M → f.coeff i = 0) :
    padP F z N M (polyEnc F z f N) = polyEnc F z f M :=
  flatMap_eq_vecEnc fun i hi => by
    split_ifs with h'
    · exact blk_polyEnc h'
    · rw [h i (not_lt.mp h') hi, F.zero_eq]

/-- Products of polynomials of degree below `deg q < N` have degree `< 2 N`. -/
theorem degree_mul_lt_two {N : ℕ} {x y q : (F.K z)[X]} (hx : x.degree < q.degree)
    (hy : y.degree < q.degree) (hq : q.degree < N) : (x * y).degree < (2 * N : ℕ) := by
  rcases eq_or_ne x 0 with h0 | hx0
  · rw [h0, zero_mul, degree_zero]
    exact WithBot.bot_lt_coe _
  rcases eq_or_ne y 0 with h0 | hy0
  · rw [h0, mul_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [degree_zero] at hx
    exact absurd hx (not_lt_bot)
  have h1 := natDegree_lt_natDegree hx0 hx
  have h2 := natDegree_lt_natDegree hy0 hy
  have h3 := (natDegree_lt_iff_degree_lt hq0).mpr hq
  rw [degree_mul, degree_eq_natDegree hx0, degree_eq_natDegree hy0]
  exact_mod_cast (show x.natDegree + y.natDegree < 2 * N by omega)

/-- **One step on codes computes one step of repeated squaring**, for `a`, `b` reduced
modulo `q ≠ 0` and products of reduced polynomials of degree `< M`. -/
theorem pmStepS_poly {M : ℕ} {q a b : (F.K z)[X]} (hq0 : q ≠ 0) (hqM : q.degree < M)
    (hM : ∀ x y : (F.K z)[X], x.degree < q.degree → y.degree < q.degree → (x * y).degree < M)
    (ha : a.degree < q.degree) (hb : b.degree < q.degree) (bit : Bool) :
    pmStepS F z M (polyEnc F z q M) (polyEnc F z b M) bit (polyEnc F z a M) =
      polyEnc F z (pmStep q b bit a) M := by
  have h1 := degree_mod_lt (a * a) hq0
  unfold pmStepS pmStep
  rw [mulP_poly, remS_poly hq0 (hM a a ha ha) hqM]
  split_ifs
  · rw [mulP_poly, remS_poly hq0 (hM _ _ h1 hb) hqM]
  · rfl

/-- **`powModS` returns the code of `b^(binValLE E) % q`**, for `q ≠ 0` and `deg q, deg b < N`. -/
theorem powModS_poly {N : ℕ} {q b : (F.K z)[X]} (hq0 : q ≠ 0) (hq : q.degree < N)
    (hb : b.degree < N) (E : List Bool) :
    powModS F z N (polyEnc F z q N) (polyEnc F z b N) E = polyEnc F z (b ^ binValLE E % q) N := by
  have hN : 0 < N := by
    have := (natDegree_lt_iff_degree_lt hq0).mpr hq
    omega
  have hle : ((N : ℕ) : WithBot ℕ) ≤ ((2 * N : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega)
  have hq2 : q.degree < (2 * N : ℕ) := hq.trans_le hle
  have hpad : ∀ {f : (F.K z)[X]}, f.degree < N →
      padP F z N (2 * N) (polyEnc F z f N) = polyEnc F z f (2 * N) := fun hf =>
    padP_poly fun i hi _ => (degree_lt_iff_coeff_zero _ _).mp hf i hi
  have hone : (1 : (F.K z)[X]).degree < (2 * N : ℕ) := by
    rw [degree_one]
    exact_mod_cast (by omega)
  unfold powModS
  rw [hpad hq, hpad hb, remS_poly hq0 (hb.trans_le hle) hq2, oneP_eq, remS_poly hq0 hone hq2,
    loopN_semiconj (fun a => polyEnc F z a (2 * N)) _
      (fun k acc => pmStep q (b % q) (pmBit E k) acc)
      (1 % q) E.length fun i hi => ?_]
  · rw [← pmRun, pmRun_eq, pow_mod_mod, padP_poly fun i h1 h2 => absurd h2 (by omega)]
  · rw [pmRun_inv q (b % q) E i hi.le]
    exact pmStepS_poly hq0 hq2 (fun x y hx hy => degree_mul_lt_two hx hy hq)
      (degree_mod_lt _ hq0) (degree_mod_lt _ hq0) _

/-! ### Polynomial time -/

variable (F)

/-- A code written on `M` coefficients has `M` codes. -/
theorem length_padP (z : List Bool) (N M : ℕ) (x : List Bool) :
    (padP F z N M x).length = M * F.w z :=
  length_flatMap_range_const _ _ _ fun i => by
    split_ifs
    · exact length_blockOf _ _ _
    · exact F.length_zero z

variable {Z QS BS EE : List Bool → List Bool} {Nn Mm : List Bool → ℕ} (hZ : Z ∈ FP)

include hZ in
/-- Writing on another number of coefficients is polynomial-time. -/
theorem padP_FP {X : List Bool → List Bool} (hN : UnaryFn Nn) (hM : UnaryFn Mm) (hX : X ∈ FP) :
    (fun q => padP F (Z q) (Nn q) (Mm q) (X q)) ∈ FP := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  exact flatMap_range_mem_FP' hM (FPPred.ite_mem_FP
    (FPPred.lt UnaryFn.idx (hN.comp pairFst_mem_FP))
    (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx) (F.zero_FP' hZ1))

include hZ in
/-- One step of repeated squaring on codes is polynomial-time. -/
theorem pmStepS_FP {B : List Bool → Bool} {A : List Bool → List Bool} (hM : UnaryFn Mm)
    (hQ : QS ∈ FP) (hB : BS ∈ FP) (hbit : (fun q => [B q]) ∈ FP) (hA : A ∈ FP) :
    (fun q => pmStepS F (Z q) (Mm q) (QS q) (BS q) (B q) (A q)) ∈ FP := by
  have hsq := remS_FP F hZ hM (mulP_FP F hZ hM hA hA) hQ fun q => length_mulP _ _ _ _ _
  exact FPPred.ite_mem_FP (FPPred.of_flag hbit)
    (remS_FP F hZ hM (mulP_FP F hZ hM hsq hB) hQ fun q => length_mulP _ _ _ _ _) hsq

include hZ in
/-- **Powers modulo a polynomial on codes are polynomial-time.** -/
theorem powModS_FP (hN : UnaryFn Nn) (hQ : QS ∈ FP) (hB : BS ∈ FP) (hE : EE ∈ FP) :
    (fun q => powModS F (Z q) (Nn q) (QS q) (BS q) (EE q)) ∈ FP := by
  have h2N : UnaryFn fun q => 2 * Nn q := (UnaryFn.const 2).mul hN
  have hq2 := padP_FP F hZ hN h2N hQ
  have hb2 := remS_FP F hZ h2N (padP_FP F hZ hN h2N hB) hq2 fun q => length_padP _ _ _ _ _
  have h1 := remS_FP F hZ h2N (monoP_FP F hZ h2N (UnaryFn.const 0) (F.one_FP' hZ)) hq2
    fun q => length_monoP _ _ _ _ _
  have c2 := ctx₂_mem_FP
  have hbit : (fun y => [pmBit (EE (pairFst (pairFst y))) (pairSnd y).length]) ∈ FP :=
    getBit_mem_FP (mem_FP_comp c2 hE)
      (((UnaryFn.length (mem_FP_comp c2 hE)).sub (UnaryFn.const 1)).sub UnaryFn.idx)
  have hloop := loopN_mem_FP (step := fun q k acc => pmStepS F (Z q) (2 * Nn q)
      (padP F (Z q) (Nn q) (2 * Nn q) (QS q))
      (remS F (Z q) (2 * Nn q) (padP F (Z q) (Nn q) (2 * Nn q) (BS q))
        (padP F (Z q) (Nn q) (2 * Nn q) (QS q))) (pmBit (EE q) k) acc)
    (pmStepS_FP F (mem_FP_comp c2 hZ) (h2N.comp c2) (mem_FP_comp c2 hq2) (mem_FP_comp c2 hb2)
      hbit (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)) h1 (UnaryFn.length hE)
    (h2N.mul (F.w_unary.comp hZ))
    (fun q _ s _ => by unfold pmStepS; split_ifs <;> exact length_blockOf _ _ _)
    fun q => length_blockOf _ _ _
  exact padP_FP F hZ h2N hN hloop

end FPPolynomials
