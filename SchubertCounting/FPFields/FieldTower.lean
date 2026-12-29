import SchubertCounting.FPFields.PrimeExtension
import SchubertCounting.FPFields.TowerDegree
import SchubertCounting.FPFields.WorkingField

/-!
# Field extensions by the prime-factor tower

Use trial division on the prescribed degree and apply the corresponding prime-degree
extension to the current table. The evolving table is padded to the final width.
The base embedding at each step preserves the initial coordinates.
-/

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming

variable (P D H : List Bool → ℕ) (T : List Bool → List Bool)
  (hP : UnaryFn P) (hDp : ∀ z, 0 < D z) (hD : UnaryFn D) (hH : UnaryFn H) (hT : T ∈ FP)

private def towerStepPrime (q : List Bool) : ℕ := P (pairFst (pairFst q))

private def towerStepDim (q : List Bool) : ℕ :=
  towerDeg (D (pairFst (pairFst q))) (H (pairFst (pairFst q))) (pairSnd q).length

private def towerStepFactor (q : List Bool) : ℕ :=
  towerFactor (H (pairFst (pairFst q))) (pairSnd q).length

private def towerStepTab (q : List Bool) : List Bool :=
  (pairSnd (pairFst q)).take (towerStepDim D H q ^ 3 * towerStepPrime P q)

include hDp in
private theorem towerStepDim_pos (q : List Bool) : 0 < towerStepDim D H q :=
  (hDp _).trans_le (le_towerDeg _ _ _)

include hD hH in
private theorem towerStepDim_unary : UnaryFn (towerStepDim D H) :=
  towerDeg_unary (hD.comp ctx₂_mem_FP) (hH.comp ctx₂_mem_FP) UnaryFn.idx

include hH in
private theorem towerStepFactor_unary : UnaryFn (towerStepFactor H) :=
  towerFactor_unary (hH.comp ctx₂_mem_FP) UnaryFn.idx

include hP hD hH in
private theorem towerStepTab_FP : towerStepTab P D H ∈ FP :=
  take_mem_FP (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    (((towerStepDim_unary D H hD hH).pow_const 3).mul (hP.comp ctx₂_mem_FP))

variable [hF : ∀ z, Fact (P z).Prime]

private instance towerStepFact (q : List Bool) : Fact (towerStepPrime P q).Prime := hF _

private noncomputable def towerStepField : FieldCode :=
  robCode (towerStepPrime P) (towerStepDim D H) (towerStepTab P D H)
    (towerStepDim_pos D H hDp) (hP.comp ctx₂_mem_FP)
    (towerStepDim_unary D H hD hH) (towerStepTab_FP P D H hP hD hH)

private def towerWidth (z : List Bool) : ℕ := (max 1 (H z) * D z) ^ 3 * P z

omit hF in
include hH hD hP in
private theorem towerWidth_unary : UnaryFn (towerWidth P D H) :=
  ((((UnaryFn.const 1).max hH).mul hD).pow_const 3).mul hP

private noncomputable def towerPrimeTable (q : List Bool) : List Bool :=
  primeExtTable (towerStepField P D H hP hDp hD hH) (towerStepPrime P) (towerStepDim D H)
    (towerStepTab P D H) (towerStepFactor H) (hP.comp ctx₂_mem_FP) (towerStepDim_pos D H hDp)
    (towerStepDim_unary D H hD hH) (towerStepTab_FP P D H hP hD hH)
    (towerStepFactor_unary H hH) q

private theorem towerPrimeTable_FP : towerPrimeTable P D H hP hDp hD hH ∈ FP :=
  primeExtTable_FP (towerStepField P D H hP hDp hD hH) (towerStepPrime P) (towerStepDim D H)
    (towerStepTab P D H) (towerStepFactor H) (hP.comp ctx₂_mem_FP) (towerStepDim_pos D H hDp)
    (towerStepDim_unary D H hD hH) (towerStepTab_FP P D H hP hD hH) (towerStepFactor_unary H hH)

private noncomputable def towerStepS (q : List Bool) : List Bool :=
  if towerStepFactor H q = 1 then pairSnd (pairFst q)
  else fitTo (towerWidth P D H (pairFst (pairFst q))) (towerPrimeTable P D H hP hDp hD hH q)

private theorem towerStepS_FP : towerStepS P D H hP hDp hD hH ∈ FP :=
  FPPred.ite_mem_FP (FPPred.eq (towerStepFactor_unary H hH) (UnaryFn.const 1))
    (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    (fitTo_mem_FP ((towerWidth_unary P D H hP hD hH).comp ctx₂_mem_FP)
      (towerPrimeTable_FP P D H hP hDp hD hH))

private noncomputable def towerStep (z : List Bool) (i : ℕ) (s : List Bool) : List Bool :=
  towerStepS P D H hP hDp hD hH (pair (pair z s) (List.replicate i true))

/-- The final table of the field tower. -/
noncomputable def towerTable (z : List Bool) : List Bool :=
  loopN (towerStep P D H hP hDp hD hH z) (max 1 (H z))
    (fitTo (towerWidth P D H z) (T z))

attribute [local irreducible] towerStepS

private theorem towerStep_FP :
    (fun q => towerStep P D H hP hDp hD hH (pairFst (pairFst q)) (pairSnd q).length
      (pairSnd (pairFst q))) ∈ FP := by
  let c : List Bool → List Bool := fun q =>
    pair (pair (pairFst (pairFst q)) (pairSnd (pairFst q))) (List.replicate (pairSnd q).length true)
  have hc : c ∈ FP := mem_FP_pair
    (mem_FP_pair ctx₂_mem_FP (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
    (UnaryFn.idx.replicate_mem_FP true)
  change (towerStepS P D H hP hDp hD hH ∘ c) ∈ FP
  exact mem_FP_comp (f := c) (g := towerStepS P D H hP hDp hD hH) hc
    (towerStepS_FP P D H hP hDp hD hH)

private theorem towerStep_length (z : List Bool) (i : ℕ) (s : List Bool)
    (hs : s.length = towerWidth P D H z) :
    (towerStep P D H hP hDp hD hH z i s).length = towerWidth P D H z := by
  unfold towerStep towerStepS
  split_ifs
  · simpa only [pairFst_pair, pairSnd_pair] using hs
  · simp only [length_fitTo, pairFst_pair]

include hT in
/-- Constructing the tower table is polynomial-time. -/
theorem towerTable_FP : towerTable P D H T hP hDp hD hH ∈ FP := by
  let width := towerWidth P D H
  let rounds : List Bool → ℕ := fun z => max 1 (H z)
  let init : List Bool → List Bool := fun z => fitTo (width z) (T z)
  have hw : UnaryFn width := towerWidth_unary P D H hP hD hH
  have hk : UnaryFn rounds := (UnaryFn.const 1).max hH
  have hi : init ∈ FP := fitTo_mem_FP hw hT
  exact loopN_mem_FP (step := towerStep P D H hP hDp hD hH)
    (init := init) (K := rounds) (ℓ := width) (towerStep_FP P D H hP hDp hD hH)
    hi hk hw (towerStep_length P D H hP hDp hD hH) (fun _ => length_fitTo _ _)

/-- The field tower preserves coordinate blocks over the base. -/
theorem towerTable_blocks (z : List Bool) {K : Type*} [Field K] [Algebra (ZMod (P z)) K]
    (b : Module.Basis (Fin (D z)) (ZMod (P z)) K) (hb : bv b 0 = 1)
    (ht : T z = tabEnc (P z) (D z) (tabOf b)) :
    ∃ c : Module.Basis (Fin (max 1 (H z) * D z)) (ZMod (P z))
        (GaloisField (P z) (max 1 (H z) * D z)),
      ∃ e : CoordEmbedding b c, e.HasBasisBlocks ∧ bv c 0 = 1 ∧ towerTable P D H T hP hDp hD hH z =
        tabEnc (P z) (max 1 (H z) * D z) (tabOf c) := by
  let w := towerWidth P D H z
  have hrun : ∀ i, ∃ c : Module.Basis (Fin (towerDeg (D z) (H z) i)) (ZMod (P z))
      (GaloisField (P z) (towerDeg (D z) (H z) i)), ∃ e : CoordEmbedding b c,
      e.HasBasisBlocks ∧ bv c 0 = 1 ∧ loopN (towerStep P D H hP hDp hD hH z) i (fitTo w (T z)) =
        fitTo w (tabEnc (P z) (towerDeg (D z) (H z) i) (tabOf c)) := by
    intro i
    induction i with
    | zero =>
      rw [towerDeg_zero, loopN_zero]
      obtain ⟨c, hc, htc⟩ := validTab_of_basis hb
      exact ⟨c, CoordEmbedding.ofTable hb hc htc, CoordEmbedding.ofTable_hasBasisBlocks hb hc htc,
        hc, by rw [ht, htc]⟩
    | succ i ih =>
      obtain ⟨c, e, he, hc, htc⟩ := ih
      rw [loopN_succ, htc, towerDeg_succ]
      by_cases hstop : towerFactor (H z) i = 1
      · rw [hstop, one_mul]
        exact ⟨c, e, he, hc, by simp [towerStep, towerStepS, towerStepFactor, hstop]⟩
      let d := towerDeg (D z) (H z) i
      let l := towerFactor (H z) i
      let t := tabEnc (P z) d (tabOf c)
      let q := pair (pair z (fitTo w t)) (List.replicate i true)
      have hpq : towerStepPrime P q = P z := by simp [q, towerStepPrime]
      have hdq : towerStepDim D H q = d := by simp [q, d, towerStepDim]
      have hlq : towerStepFactor H q = l := by simp [q, l, towerStepFactor]
      have htl : t.length = d ^ 3 * P z := length_validTab ⟨c, hc, rfl⟩
      have htw : t.length ≤ w := by
        rw [htl]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
          (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)) _)
      have htq : towerStepTab P D H q = t := by
        unfold towerStepTab
        rw [hpq, hdq, ← htl]
        simp only [q, pairFst_pair, pairSnd_pair, fitTo]
        rw [List.take_take, Nat.min_eq_left htw, List.take_append_of_le_length le_rfl,
          List.take_of_length_le le_rfl]
      obtain ⟨c', e', he', hc', ht'⟩ := primeExtTable_from_basis
        (P := towerStepPrime P) (hP.comp ctx₂_mem_FP) (towerStepDim_pos D H hDp)
        (towerStepDim_unary D H hD hH) (towerStepTab_FP P D H hP hD hH)
        (towerStepFactor_unary H hH) c hc hpq hdq hlq htq
        (towerFactor_prime hstop)
      have hd₀ := le_towerDeg (D z) (H z) i
      have hr : 0 < max 1 (H z) / towerRem (H z) i :=
        Nat.div_pos (Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
          (towerRem_dvd (H z) i)) (towerRem_pos (H z) i)
      refine ⟨c', e.comp e' hd₀, e.comp_hasBasisBlocks e' he he' hr rfl hd₀, hc', ?_⟩
      change towerStepS P D H hP hDp hD hH q = _
      rw [towerStepS, hlq, ite_eq_right hstop]
      have hzq : pairFst (pairFst q) = z := by simp [q]
      rw [hzq]
      exact congrArg (fitTo w) ht'
  rw [← towerDeg_end (D z) (H z)]
  obtain ⟨c, e, hb', hc, he⟩ := hrun (max 1 (H z))
  have hv : ValidTab (P z) (towerDeg (D z) (H z) (max 1 (H z)))
      (tabEnc (P z) _ (tabOf c)) := ⟨c, hc, rfl⟩
  have hcLen : (tabEnc (P z) _ (tabOf c)).length = w :=
    (length_validTab hv).trans (by change _ = (max 1 (H z) * D z) ^ 3 * P z; rw [towerDeg_end])
  refine ⟨c, e, hb', hc, ?_⟩
  rw [towerTable, he, fitTo_of_length hcLen]

/-- The field tower preserves the coordinate embedding of the base. -/
theorem towerTable_model (z : List Bool) {K : Type*} [Field K] [Algebra (ZMod (P z)) K]
    (b : Module.Basis (Fin (D z)) (ZMod (P z)) K) (hb : bv b 0 = 1)
    (ht : T z = tabEnc (P z) (D z) (tabOf b)) :
    ∃ c : Module.Basis (Fin (max 1 (H z) * D z)) (ZMod (P z))
        (GaloisField (P z) (max 1 (H z) * D z)),
      ∃ _ : CoordEmbedding b c, bv c 0 = 1 ∧ towerTable P D H T hP hDp hD hH z =
        tabEnc (P z) (max 1 (H z) * D z) (tabOf c) := by
  obtain ⟨c, e, _, hc, ht'⟩ := towerTable_blocks P D H T hP hDp hD hH z b hb ht
  exact ⟨c, e, hc, ht'⟩

/-- The tower from a valid base table has a valid final table. -/
theorem towerTable_valid (z : List Bool) (hv : ValidTab (P z) (D z) (T z)) :
    ValidTab (P z) (max 1 (H z) * D z) (towerTable P D H T hP hDp hD hH z) := by
  obtain ⟨b, hb, ht⟩ := hv
  obtain ⟨c, _, hc, hh⟩ := towerTable_model P D H T hP hDp hD hH z b hb ht
  exact ⟨c, hc, hh⟩

/-- The final field of the tower with polynomial-time arithmetic. -/
noncomputable def towerField : FieldCode :=
  robCode P (fun z => max 1 (H z) * D z) (towerTable P D H T hP hDp hD hH)
    (fun z => Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (hDp z))
    hP (((UnaryFn.const 1).max hH).mul hD) (towerTable_FP P D H T hP hDp hD hH hT)

/-- The extension field is an algebra over the prime field. -/
noncomputable instance towerAlgebra (z : List Bool) :
    Algebra (ZMod (P z)) ((towerField P D H T hP hDp hD hH hT).K z) :=
  robAlgebra z

end FPFields
