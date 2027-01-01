module

public import SchubertCounting.FPFields.QuadraticStr

/-!
# Working fields by successive quadratic extensions

Starting with the prime field, square the cardinality at each step until it exceeds the
trial bound. The degree is the smallest power of two at least the ceiling logarithm of
the required cardinality. Tables in the loop are padded to the width of the final table.
-/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming

/-- The number of quadratic extensions for a working field of cardinality greater than `N`. -/
def workDepth (p N : ℕ) : ℕ := Nat.clog 2 (Nat.clog p (N + 1))

/-- The degree of the working field over the prime field. -/
def workDeg (p N : ℕ) : ℕ := 2 ^ workDepth p N

/-- The degree of the working field is positive. -/
theorem workDeg_pos (p N : ℕ) : 0 < workDeg p N := by
  unfold workDeg
  positivity

/-- The working field cardinality exceeds the trial bound. -/
theorem lt_workCard {p : ℕ} (hp : 1 < p) (N : ℕ) : N < p ^ workDeg p N :=
  (Nat.lt_succ_self N).trans_le ((Nat.le_pow_clog hp (N + 1)).trans
    (Nat.pow_le_pow_right hp.le (Nat.le_pow_clog (by decide) _)))

/-- The number of quadratic extensions is polynomial-time. -/
theorem workDepth_unary {P N : List Bool → ℕ} (hP : UnaryFn P) (hN : UnaryFn N) :
    UnaryFn fun q => workDepth (P q) (N q) :=
  (UnaryFn.const 2).clog (hP.clog (hN.add (UnaryFn.const 1)))

/-- The degree of the working field is polynomial-time. -/
theorem workDeg_unary {P N : List Bool → ℕ} (hP : UnaryFn P) (hN : UnaryFn N) :
    UnaryFn fun q => workDeg (P q) (N q) :=
  (UnaryFn.const 2).pow_clog (hP.clog (hN.add (UnaryFn.const 1)))

/-- The code of the multiplication table of the prime field in the basis `1`. -/
def primeTable (p : ℕ) : List Bool := ucode p (1 % p)

/-- The multiplication table of the prime field is valid. -/
theorem primeTable_valid {p : ℕ} [hp : Fact p.Prime] : ValidTab p 1 (primeTable p) := by
  let b := Module.Basis.singleton (Fin 1) (ZMod p)
  let e := (GaloisField.equivZmodP p).symm
  have hb : bv b 0 = 1 := by simp [bv, b]
  have hb' : bv (b.map e.toLinearEquiv) 0 = e (bv b 0) := by simp [bv]
  refine ⟨b.map e.toLinearEquiv, by rw [hb', hb, map_one], ?_⟩
  unfold primeTable tabEnc
  change ucode p (1 % p) = ucode p (tabOf (b.map e.toLinearEquiv) 0 0 0).val ++ []
  rw [List.append_nil, tabOf_map, tabOf, hb, one_mul, crd_one_of b (by decide) hb,
    ite_eq_left rfl, ZMod.val_one_eq_one_mod]

/-- The width of a valid table is the cube of the degree times the prime. -/
theorem length_validTab {p D : ℕ} [hp : Fact p.Prime] {t : List Bool}
    (h : ValidTab p D t) : t.length = D ^ 3 * p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨b, _, rfl⟩ := h
  simpa only [tabEnc, pow_succ, pow_zero, one_mul] using
    (length_flatMap_range_const (D * D * D) p
      (fun i => ucode p (tabOf b (i / D / D) (i / D % D) (i % D)).val)
      (fun _ => length_ucode (ZMod.val_lt _).le))

private theorem take_fitTo_of_le {s : List Bool} {w : ℕ} (h : s.length ≤ w) :
    (fitTo w s).take s.length = s := by
  unfold fitTo
  rw [List.take_take, Nat.min_eq_left h, List.take_append_of_le_length le_rfl,
    List.take_of_length_le le_rfl]

private theorem validTab_congr {p p' d : ℕ} [Fact p.Prime] [Fact p'.Prime]
    {t : List Bool} (h : p = p') : ValidTab p d t ↔ ValidTab p' d t := by
  subst p'
  rfl

variable (P N : List Bool → ℕ) (hP : UnaryFn P) (hN : UnaryFn N)

/-- The prime of the input context of a step of the extension loop. -/
def stepPrime (q : List Bool) : ℕ := P (pairFst (pairFst q))

/-- The degree of the current field in a step of the extension loop: `2 ^ i` for the
step counter `i`, capped by the degree of the working field. -/
def stepDeg (q : List Bool) : ℕ :=
  min (2 ^ (pairSnd q).length) (workDeg (stepPrime P q) (N (pairFst (pairFst q))))

/-- The degree in each step of the extension loop is positive. -/
theorem stepDeg_pos (q : List Bool) : 0 < stepDeg P N q := by
  unfold stepDeg
  exact lt_min (by positivity) (workDeg_pos _ _)

include hP hN in
/-- The degree in each step of the extension loop is polynomial-time. -/
theorem stepDeg_unary : UnaryFn (stepDeg P N) :=
  (UnaryFn.const 2).powMin UnaryFn.idx ((workDeg_unary hP hN).comp ctx₂_mem_FP)

/-- The table of the current field in a step of the extension loop: the input table
truncated to the width of a table of the step degree. -/
def stepTab (q : List Bool) : List Bool :=
  (pairSnd (pairFst q)).take (stepDeg P N q ^ 3 * stepPrime P q)

include hP hN in
/-- The table in each step of the extension loop is polynomial-time. -/
theorem stepTab_FP : stepTab P N ∈ FP :=
  take_mem_FP (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    (((stepDeg_unary P N hP hN).pow_const 3).mul (hP.comp ctx₂_mem_FP))

variable [hF : ∀ z, Fact (P z).Prime]

/-- The prime of each step of the extension loop is prime. -/
instance stepFact (q : List Bool) : Fact (stepPrime P q).Prime := hF _

/-- The field of a step of the extension loop, given by its prime, degree and table. -/
noncomputable def stepField : FieldCode :=
  robCode (stepPrime P) (stepDeg P N) (stepTab P N) (stepDeg_pos P N) (hP.comp ctx₂_mem_FP)
    (stepDeg_unary P N hP hN) (stepTab_FP P N hP hN)

/-- One step of the extension loop: the table of the quadratic extension of the current
field, padded to the width of the final table. -/
noncomputable def workStep (z : List Bool) (i : ℕ) (s : List Bool) : List Bool :=
  fitTo (workDeg (P z) (N z) ^ 3 * P z)
    (quadTable (stepField P N hP hN) (stepPrime P) (stepDeg P N) (stepTab P N)
      (hP.comp ctx₂_mem_FP) (pair (pair z s) (List.replicate i true)))

/-- The table of the working field, obtained by repeated quadratic extension. -/
noncomputable def workTable (z : List Bool) : List Bool :=
  loopN (workStep P N hP hN z) (workDepth (P z) (N z))
    (fitTo (workDeg (P z) (N z) ^ 3 * P z) (primeTable (P z)))

/-- The working field table is polynomial-time in the unary prime and trial bound. -/
theorem workTable_FP : workTable P N hP hN ∈ FP := by
  have hw := ((workDeg_unary hP hN).pow_const 3).mul hP
  let zc : List Bool → List Bool := fun q =>
    pair (pair (pairFst (pairFst q)) (pairSnd (pairFst q))) (List.replicate (pairSnd q).length true)
  have hzc : zc ∈ FP := mem_FP_pair
    (mem_FP_pair ctx₂_mem_FP (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
    (UnaryFn.idx.replicate_mem_FP true)
  have hs : (fun q => workStep P N hP hN (pairFst (pairFst q)) (pairSnd q).length
      (pairSnd (pairFst q))) ∈ FP :=
    fitTo_mem_FP (hw.comp ctx₂_mem_FP) (quadTable_FP (F := stepField P N hP hN)
      (P := stepPrime P) (D := stepDeg P N) (T := stepTab P N) (hP := hP.comp ctx₂_mem_FP)
      (stepDeg_unary P N hP hN) (stepTab_FP P N hP hN) hzc)
  exact loopN_mem_FP (step := workStep P N hP hN) hs
    (fitTo_mem_FP hw (ucode_FP hP ((UnaryFn.const 1).mod hP))) (workDepth_unary hP hN) hw
    (fun _ _ _ _ => length_fitTo _ _) (fun _ => length_fitTo _ _)

private theorem workStep_valid (z : List Bool) {i : ℕ} (hi : i < workDepth (P z) (N z))
    {t : List Bool} (ht : ValidTab (P z) (2 ^ i) t) :
    let w := workDeg (P z) (N z) ^ 3 * P z
    ∃ t', ValidTab (P z) (2 ^ (i + 1)) t' ∧
      workStep P N hP hN z i (fitTo w t) = fitTo w t' := by
  let w := workDeg (P z) (N z) ^ 3 * P z
  let q := pair (pair z (fitTo w t)) (List.replicate i true)
  have hpq : stepPrime P q = P z := by simp [q, stepPrime]
  have hdle : 2 ^ i ≤ workDeg (P z) (N z) :=
    Nat.pow_le_pow_right (by decide) hi.le
  have hdq : stepDeg P N q = 2 ^ i := by simp [q, stepDeg, stepPrime, min_eq_left hdle]
  have htl := length_validTab ht
  have htw : t.length ≤ w := by
    unfold w
    rw [htl]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdle _)
  have htq : stepTab P N q = t := by
    unfold stepTab
    rw [hpq, hdq, ← htl]
    simpa only [q, pairFst_pair, pairSnd_pair] using take_fitTo_of_le htw
  have hv : ValidTab (stepPrime P q) (stepDeg P N q) (stepTab P N q) := by
    rw [hdq, htq]
    exact (validTab_congr hpq).mpr ht
  let t' := quadTable (stepField P N hP hN) (stepPrime P) (stepDeg P N) (stepTab P N)
    (hP.comp ctx₂_mem_FP) q
  have hnew : ValidTab (stepPrime P q) (2 * stepDeg P N q) t' :=
    quadTable_rob_valid (stepDeg_pos P N) (hP.comp ctx₂_mem_FP)
      (stepDeg_unary P N hP hN) (stepTab_FP P N hP hN) hv
  rw [hdq, ← pow_succ'] at hnew
  exact ⟨t', (validTab_congr hpq).mp hnew, rfl⟩

/-- Every working field table is valid and has the indicated degree. -/
theorem workTable_valid (z : List Bool) :
    ValidTab (P z) (workDeg (P z) (N z)) (workTable P N hP hN z) := by
  let w := workDeg (P z) (N z) ^ 3 * P z
  let t₀ := primeTable (P z)
  let k := workDepth (P z) (N z)
  have hr : ∀ i ≤ k, ∃ t, ValidTab (P z) (2 ^ i) t ∧
      loopN (workStep P N hP hN z) i (fitTo w t₀) = fitTo w t := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨t₀, primeTable_valid, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨t, ht, he⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨t', ht', hstep⟩ := workStep_valid P N hP hN z (Nat.lt_of_succ_le hi) ht
      exact ⟨t', ht', by rw [loopN_succ, he, hstep]⟩
  obtain ⟨t, ht, he⟩ := hr k le_rfl
  have hl : t.length = w := length_validTab ht
  unfold workTable
  rw [he, fitTo_of_length hl]
  exact ht

/-- The working field with polynomial-time coordinate operations. -/
noncomputable def workField : FieldCode :=
  robCode P (fun z => workDeg (P z) (N z)) (workTable P N hP hN) (fun z => workDeg_pos (P z) (N z))
    hP (workDeg_unary hP hN) (workTable_FP P N hP hN)

/-- The working field is an algebra over the prime field. -/
noncomputable instance workAlgebra (z : List Bool) :
    Algebra (ZMod (P z)) ((workField P N hP hN).K z) :=
  robAlgebra z

end FPFields
