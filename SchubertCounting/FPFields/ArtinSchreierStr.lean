module

public import SchubertCounting.FPFields.ArtinSchreier
public import SchubertCounting.FPFields.FactorRun

/-!
# Artin–Schreier polynomials on codes

Test the trace of each prime-field basis vector and take the first with nonzero trace.
The coefficient list of the associated Artin–Schreier polynomial computes an irreducible
monic polynomial of degree equal to the characteristic.
-/

@[expose] public section

namespace FPFields

open Complexity Finset FPLinearAlgebra LinearProgramming Polynomial

/-- Subtract the iterated Frobenius values and negate the result to obtain the trace. -/
def traceS (p D : ℕ) (t x : List Bool) : List Bool :=
  subS p D (zeroVecS p D)
    (loopN (fun j a => subS p D a (tfrob p D t x j)) D (zeroVecS p D))

/-- The first basis vector whose trace is nonzero. -/
def traceIdx (p D : ℕ) (t : List Bool) : ℕ :=
  firstIdx (fun i => isZeroS p D (traceS p D t (unitS p D i)) = false) D

/-- The coefficient list of the Artin–Schreier polynomial for the chosen basis vector. -/
def asPolyS (p D : ℕ) (t : List Bool) : List Bool :=
  (List.range (p + 1)).flatMap fun i =>
    if i = p then oneVecS p D
    else if i = 1 then subS p D (zeroVecS p D) (oneVecS p D)
    else if i = 0 then subS p D (zeroVecS p D) (unitS p D (traceIdx p D t))
    else zeroVecS p D

section Correctness

variable {p D : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [Nontrivial R] [Algebra (ZMod p) R]

/-- Tracing a coded element gives the code of its trace. -/
theorem traceS_enc (b : Module.Basis (Fin D) (ZMod p) R) (h1 : bv b 0 = 1) (x : R) :
    traceS p D (tabEnc p D (tabOf b)) (eltEnc p b x) = eltEnc p b (trK p D x) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hloop : ∀ k, loopN (fun j a => subS p D a
      (tfrob p D (tabEnc p D (tabOf b)) (eltEnc p b x) j)) k (zeroVecS p D) =
      eltEnc p b (-trK p k x) := by
    intro k
    induction k with
    | zero => rw [loopN_zero, trK, range_zero, sum_empty, neg_zero, zeroVecS_eltEnc b]
    | succ k ih =>
      rw [loopN_succ, ih, tfrob_enc b (pos_of_bv h1) h1, subS_eltEnc]
      simp [trK, sum_range_succ, sub_eq_add_neg, add_comm]
  rw [traceS, hloop, zeroVecS_eltEnc b, subS_eltEnc, zero_sub, neg_neg]

/-- A finite field with a basis of size `D` over `𝔽_p` has `p^D` elements. -/
theorem card_eq_pow_basis {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (b : Module.Basis (Fin D) (ZMod p) K) : Fintype.card K = p ^ D := by
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- The selected vector has nonzero trace. -/
theorem traceIdx_spec {K : Type*} [Field K] [Algebra (ZMod p) K]
    (b : Module.Basis (Fin D) (ZMod p) K) (h1 : bv b 0 = 1) :
    let i := traceIdx p D (tabEnc p D (tabOf b))
    i < D ∧ trK p D (bv b i) ≠ 0 := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let := Fintype.ofEquiv _ b.equivFun.toEquiv.symm
  obtain ⟨i, hi⟩ := exists_trK_ne (card_eq_pow_basis b) b
  let t := tabEnc p D (tabOf b)
  have ht : traceIdx p D t < D := by
    apply firstIdx_lt_iff.mpr
    refine ⟨i.val, i.isLt, ?_⟩
    rw [unitS_eq b i.isLt, traceS_enc b h1, isZeroS_eltEnc, decide_eq_false_iff_not]
    simpa only [bv, dite_eq_left i.isLt] using hi
  have htr : isZeroS p D (traceS p D t (unitS p D (traceIdx p D t))) = false :=
    firstIdx_spec ht
  rw [unitS_eq b ht, traceS_enc b h1, isZeroS_eltEnc, decide_eq_false_iff_not] at htr
  exact ⟨ht, htr⟩

variable {F : FieldCode} {z : List Bool} [Algebra (ZMod p) (F.K z)]
  (b : Module.Basis (Fin D) (ZMod p) (F.K z)) (h1 : bv b 0 = 1)
  (henc : ∀ a, F.enc z a = eltEnc p b a)

include h1 henc in
/-- The coefficient code of the selected Artin–Schreier polynomial. -/
theorem asPolyS_enc :
    asPolyS p D (tabEnc p D (tabOf b)) =
      polyEnc F z (asPoly (p := p) (bv b (traceIdx p D (tabEnc p D (tabOf b))))) (p + 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [polyEnc_eq b henc]
  unfold asPolyS
  refine List.flatMap_congr fun i _ => ?_
  have hz := zeroVecS_eltEnc b
  have ho := oneVecS_eltEnc b (pos_of_bv h1) h1
  have ht := (traceIdx_spec b h1).1
  rw [unitS_eq b ht, hz, ho, asPoly, coeff_sub, coeff_X_pow, coeff_add, coeff_X, coeff_C]
  by_cases hip : i = p
  · subst i
    simp [hp.out.one_lt.ne', hp.out.ne_zero]
  by_cases hi1 : i = 1
  · subst i
    simp [hip, subS_eltEnc]
  by_cases hi0 : i = 0
  · subst i
    simp [hip, subS_eltEnc]
  simp [hip, hi1, hi0]

include h1 henc in
/-- The selected polynomial is monic and irreducible of degree equal to the characteristic. -/
theorem asPolyS_spec :
    ∃ f : (F.K z)[X], f.Monic ∧ Irreducible f ∧ f.natDegree = p ∧
      asPolyS p D (tabEnc p D (tabOf b)) = polyEnc F z f (p + 1) := by
  let := Fintype.ofEquiv _ b.equivFun.toEquiv.symm
  let c := bv b (traceIdx p D (tabEnc p D (tabOf b)))
  exact ⟨asPoly c, asPoly_monic c, asPoly_irreducible (card_eq_pow_basis b) c
    (traceIdx_spec b h1).2, asPoly_natDegree c, asPolyS_enc b h1 henc⟩

end Correctness

section Complexity

variable {P D : List Bool → ℕ} {T X : List Bool → List Bool}
  (hP : UnaryFn P) (hD : UnaryFn D) (hpos : ∀ q, 0 < P q)
include hP hD hpos

/-- Traces on codes are polynomial-time. -/
theorem traceS_FP (hT : T ∈ FP) (hX : X ∈ FP) :
    (fun q => traceS (P q) (D q) (T q) (X q)) ∈ FP := by
  have hz := zeroVecS_FP hP hD id_mem_FP
  have c := ctx₂_mem_FP
  refine subS_FP hP hD id_mem_FP hz
    (loopN_mem_FP (step := fun q j a => subS (P q) (D q) a (tfrob (P q) (D q) (T q) (X q) j))
      (subS_FP hP hD c (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
        (tfrob_FP (hP.comp c) (hD.comp c) (fun _ => hpos _) (mem_FP_comp c hT)
          (mem_FP_comp c hX) UnaryFn.idx))
      hz hD (hD.mul hP) (fun q _ _ _ => ?_) (fun q => ?_))
  · exact length_flatMap_range_const _ _ _ fun _ => length_ucode_mod (hpos q) _
  · exact length_flatMap_range_const _ _ _ fun _ => length_ucode (Nat.zero_le (P q))

/-- The index of the selected trace is a polynomial-time number. -/
theorem traceIdx_unary (hT : T ∈ FP) :
    UnaryFn fun q => traceIdx (P q) (D q) (T q) := by
  have c := pairFst_mem_FP
  have ht := traceS_FP (hP.comp c) (hD.comp c) (fun _ => hpos _) (mem_FP_comp c hT)
    (unitS_FP (hP.comp c) (hD.comp c) UnaryFn.idx)
  refine UnaryFn.firstIdx_of_iff hD (isZeroS_pred hP hD c ht).not fun q i _ => ?_
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate,
    Bool.not_eq_true]

/-- The coefficient list of the Artin–Schreier polynomial is polynomial-time. -/
theorem asPolyS_FP (hT : T ∈ FP) : (fun q => asPolyS (P q) (D q) (T q)) ∈ FP := by
  have c := pairFst_mem_FP
  have hz := zeroVecS_FP hP hD c
  have ho := oneVecS_FP hP hD c
  have ha := unitS_FP (hP.comp c) (hD.comp c) ((traceIdx_unary hP hD hpos hT).comp c)
  exact flatMap_range_mem_FP' (hP.add (UnaryFn.const 1)) (FPPred.ite_mem_FP
    (FPPred.eq UnaryFn.idx (hP.comp c)) ho (FPPred.ite_mem_FP
      (FPPred.eq UnaryFn.idx (UnaryFn.const 1)) (subS_FP hP hD c hz ho) (FPPred.ite_mem_FP
        (FPPred.eq UnaryFn.idx (UnaryFn.const 0)) (subS_FP hP hD c hz ha) hz)))

end Complexity

end FPFields
