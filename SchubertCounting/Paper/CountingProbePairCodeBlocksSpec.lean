module

public import SchubertCounting.Paper.CountingProbePairCodeBlocks
public import SchubertCounting.Paper.CountingProbePairCodeRunEnc

/-!
# What the computation of Theorem 6.12 on codes returns

On the code of a pencil `C` and with the probe tuples `S_X`, `S_Y` encoded by `codeSX`,
`codeSY`, the computation `probePairBlocksRawS` returns:

* the invertibility bit of `A_0(S_X, S_Y)` (`initMat C S_X S_Y`);
* if it is invertible, for every block `(r, c)`: `+∞` when the block of the inverse vanishes,
  and otherwise the order `d` stored by `tblRun` from the initial window of that block
  (`probePairAnswer`), as `productScalarRowCode U`;
* every finite answer fits the word width `U` (`tblRun_fits`).

* `abs_loop_le`: **the growth bound** `|d_t| ≤ c (2^t - 1)` for a run starting from `d = 0` whose
  iterations change `d` by at most `c` after doubling; with `c = 2(b + 1)` (Proposition 8.35)
  this is the bound `|d| ≤ 2(b+1)(2^{j+1} - 1)` of the proof of Theorem 6.12.
* `tblIter_growth`: every iteration of the code changes `d - 2d_{old}` by at most `2(10b + 1)`.
* `probePairBlocksRawS_spec`: the specification of the answers.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix FixedJoin ScalarBlocks

/-- **The growth bound of the run**: if `d_0 = 0` and every iteration satisfies
`|d_{t+1} - 2 d_t| ≤ c`, then `|d_t| ≤ c (2^t - 1)`. -/
theorem abs_loop_le {α : Type*} (f : ℕ → α → α) (ord : α → ℤ) (c : ℤ)
    (h : ∀ t x, |ord (f t x) - 2 * ord x| ≤ c) (x₀ : α) (h₀ : ord x₀ = 0) :
    ∀ n, |ord (loopN f n x₀)| ≤ c * (2 ^ n - 1)
  | 0 => by simp [h₀]
  | n + 1 => by
    have ih := abs_loop_le f ord c h x₀ h₀ n
    have hs := h n (loopN f n x₀)
    rw [loopN_succ]
    calc |ord (f n (loopN f n x₀))|
        = |(ord (f n (loopN f n x₀)) - 2 * ord (loopN f n x₀)) + 2 * ord (loopN f n x₀)| := by
          ring_nf
      _ ≤ |ord (f n (loopN f n x₀)) - 2 * ord (loopN f n x₀)| + |2 * ord (loopN f n x₀)| :=
          abs_add_le _ _
      _ ≤ c + 2 * (c * (2 ^ n - 1)) := by
          rw [abs_mul, abs_two]
          linarith
      _ = c * (2 ^ (n + 1) - 1) := by ring

section Math

variable {K : Type} [Field K] [DecidableEq K]

/-- The least exponent found by a scan of `k₀` coefficients is at most `k₀`. -/
theorem tblLead_head_le {n k : ℕ} (k₀ : ℕ) (W : Matrix (Fin n × Fin k) (Fin n) K) :
    tblLead (tblHead k₀ W) ≤ k₀ :=
  firstIdx_le

/-- **One iteration changes the order** by at most `2(10b + 1)` after doubling. -/
theorem tblIter_growth (b : ℕ) (c : Bool) {n : ℕ}
    (stepY : Matrix (Fin n × Fin (2 * (6 * b))) (Fin n) K →
      Matrix (Fin n × Fin (2 * (2 * (6 * b)))) (Fin n) K)
    (stepX : Matrix (Fin n × Fin (9 * b)) (Fin n) K →
      Matrix (Fin n × Fin (2 * (9 * b))) (Fin n) K)
    (st : ℤ × Matrix (Fin n × Fin (6 * b)) (Fin n) K) :
    |(tblIter b c stepY stepX st).1 - 2 * st.1| ≤ 2 * (10 * b + 1) := by
  simp only [tblIter, tblNorm]
  have h1 := tblLead_head_le (2 * (6 * b)) (stepY (doubleCoeffWindow st.2))
  have h2 := tblLead_head_le (9 * b) (stepX (dropCoeffWindow (M := 9 * b)
    (tblLead (tblHead (2 * (6 * b)) (stepY (doubleCoeffWindow st.2))))
    (stepY (doubleCoeffWindow st.2))))
  have hc : c.toNat ≤ 1 := by cases c <;> simp
  rw [abs_le]
  constructor <;> omega

/-- **The order of the run** fits the word width `W + 10 b + 4`. -/
theorem tblRun_fits (hX hY b W : ℕ) {mX mY p q : ℕ} (SX : Fin mX → Matrix (Fin p) (Fin p) K)
    (SY : Fin mY → Matrix (Fin q) (Fin q) K) (aX aY : ℕ → ℤ)
    (B : Matrix (Fin p × Fin q) (Fin p × Fin q) K) :
    Fits (W + 10 * b + 4) (tblRun hX hY b W SX SY aX aY B).1 := by
  have hd := abs_loop_le (fun t st => tblIter b (decide (t = 0))
    (tblStepY hY b p q SY (tblFlag mY W t aY)) (tblStepX hX b q SX (tblFlag mX W t aX)) st)
    Prod.fst (2 * (10 * b + 1)) (fun t st => tblIter_growth b _ _ _ st)
    ((0 : ℤ), initWindow B (6 * b)) rfl (W + 1)
  unfold Fits tblRun
  rw [show W + 10 * b + 4 - 1 = (W + 2) + (10 * b + 1) by omega, pow_add]
  have h2 : (0 : ℤ) < 2 ^ (W + 1) := by positivity
  have hb : ((10 * b + 1 : ℕ) : ℤ) < 2 ^ (10 * b + 1) := by
    exact_mod_cast Nat.lt_two_pow_self
  have hW : (2 : ℤ) ^ (W + 2) = 2 * 2 ^ (W + 1) := by ring
  push_cast at hb
  calc _ ≤ 2 * (10 * (b : ℤ) + 1) * (2 ^ (W + 1) - 1) := hd
    _ < 2 * (10 * (b : ℤ) + 1) * 2 ^ (W + 1) := by nlinarith
    _ = 2 ^ (W + 2) * (10 * (b : ℤ) + 1) := by rw [hW]; ring
    _ ≤ 2 ^ (W + 2) * 2 ^ (10 * b + 1) := by
        exact mul_le_mul_of_nonneg_left hb.le (by positivity)

/-- **The answer of Theorem 6.12 for the block `(r, c)`** computed from `A_0(S_X, S_Y) = M`:
`+∞` for a zero block of `M⁻¹`, else the order stored by the run. -/
noncomputable def probePairAnswer (hX hY b W : ℕ) {mX mY t p q : ℕ}
    (SX : Fin mX → Matrix (Fin p) (Fin p) K) (SY : Fin mY → Matrix (Fin q) (Fin q) K)
    (aX aY : ℕ → ℤ) (M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) K)
    (r c : Fin t) : WithTop ℤ :=
  if initBlock (Ring.inverse M) r c = 0 then ⊤
  else ((tblRun hX hY b W SX SY aX aY (initBlock (Ring.inverse M) r c)).1 : WithTop ℤ)

end Math

section Spec

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- A coded run state has at least the length of the order word. -/
theorem le_length_runS (z SX SY CX CY X : List Bool) (mX mY hX hY b p q U W s r c : ℕ) :
    U ≤ (runS B.code z SX SY CX CY X mX mY hX hY b p q U W s r c).length := by
  unfold runS
  rw [loopN_succ, runStepS, length_fitTo, runStateLen]
  exact Nat.le_add_right _ _

/-- A coded row answer has length `U + 2`. -/
theorem length_probePairRowS (z CX CY X : List Bool) (s W r c : ℕ) :
    (probePairRowS B hG hR hN z CX CY X s W r c).length = probePairWidth B hG hN z W + 2 := by
  unfold probePairRowS
  split_ifs
  · simp only [List.length_append, List.length_cons, List.length_nil, length_word]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_take]
    rw [Nat.min_eq_left (le_length_runS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)]
    omega

/-- A coded column answer has length `1 + s (U + 2)`. -/
theorem length_probePairColumnS (z CX CY X : List Bool) (s W c : ℕ) :
    (probePairColumnS B hG hR hN z CX CY X s W c).length =
      1 + s * (probePairWidth B hG hN z W + 2) := by
  unfold probePairColumnS
  rw [List.length_append, List.length_singleton,
    length_flatMap_range_const _ _ _ fun r => length_probePairRowS B hG hR hN z CX CY X s W r c]

/-- **What the computation of Theorem 6.12 on codes returns.** For a pencil `C` of size `s`,
probe tuples `S_X`, `S_Y` encoded by `codeSX`, `codeSY`, and exponent words `CX`, `CY` of width
`W`: the first bit says whether `A_0(S_X, S_Y)` is invertible; if it is, the answer for the block
`(r, c)` is `probePairAnswer` (`+∞` for a zero block of the inverse, else the order stored by
the run), and every finite answer fits the width `U`. -/
theorem probePairBlocksRawS_spec (z : List Bool) {s W : ℕ}
    (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin s) (Fin s) (B.code.K z))
    (SX : Fin (G z) → Matrix (Fin (sizeP B hG hN z)) (Fin (sizeP B hG hN z)) (B.code.K z))
    (SY : Fin (R z) →
      Matrix (Fin (sizeQ B hG hR hN z)) (Fin (sizeQ B hG hR hN z)) (B.code.K z))
    (hSX : codeSX B hG hN z = FPNormRank.subCode B.code z (G z) (sizeP B hG hN z) SX)
    (hSY : codeSY B hG hR hN z = FPNormRank.subCode B.code z (R z) (sizeQ B hG hR hN z) SY)
    (CX CY : List Bool) :
    let out := probePairBlocksRawS B hG hR hN z (productAffineCode B.code C) CX CY s W
    let U := probePairWidth B hG hN z W
    let ans := probePairAnswer ((shapeX B hG hN).tupleSize z) ((shapeY B hG hR hN).tupleSize z)
      (probePairBudget B hG hN z) W SX SY (costsOf CX W) (costsOf CY W) (initMat C SX SY)
    (out[0]?.getD false = true ↔ IsUnit (initMat C SX SY)) ∧
    (IsUnit (initMat C SX SY) → ∀ r c : Fin s,
      blockAnswer U s out r c = productScalarRowCode U (some (ans r c)) ∧
        ∀ d : ℤ, ans r c = ↑d → Fits U d) := by
  classical
  intro out U ans
  have hM : probePairMatS B hG hR hN z (productAffineCode B.code C) s =
      congruenceMatrixCode (pairIdx s _ _) (pairIdx s _ _) (initMat C SX SY) := by
    rw [probePairMatS, hSX, hSY, initMatS_enc]
  have hT := initInvertS_iff (F := B.code) (z := z) (initMat C SX SY)
  rw [← hM] at hT
  have hout : out = if IsUnit (initMat C SX SY) then
      [true] ++ (List.range s).flatMap fun c => probePairColumnS B hG hR hN z CX CY
        (congruenceMatrixCode (pairIdx s _ _) (pairIdx s _ _) (Ring.inverse (initMat C SX SY)))
        s W c
      else [false] ++ (List.range s).flatMap fun _ => [false] := by
    simp only [out, probePairBlocksRawS]
    by_cases hu : IsUnit (initMat C SX SY)
    · rw [ite_eq_left (hT.mpr hu), ite_eq_left hu, hM, initInvS_enc, initInv_eq hu]
    · rw [ite_eq_right (fun h => hu (hT.mp h)), ite_eq_right hu]
  refine ⟨?_, fun hu r c => ?_⟩
  · by_cases hu : IsUnit (initMat C SX SY)
    · rw [hout, ite_eq_left hu]
      simp [hu]
    · rw [hout, ite_eq_right hu]
      simp [hu]
  · have hout' : out = [true] ++ (List.range s).flatMap fun c => probePairColumnS B hG hR hN z
        CX CY (congruenceMatrixCode (pairIdx s _ _) (pairIdx s _ _)
          (Ring.inverse (initMat C SX SY))) s W c := by
      rw [hout, ite_eq_left hu]
    have hcol : blockColumnAnswers U s out c = probePairColumnS B hG hR hN z CX CY
        (congruenceMatrixCode (pairIdx s _ _) (pairIdx s _ _) (Ring.inverse (initMat C SX SY)))
        s W c := by
      rw [blockColumnAnswers, hout', List.singleton_append, List.drop_one, List.tail_cons]
      exact blockOf_flatMap (fun c' => length_probePairColumnS B hG hR hN z CX CY _ s W c') s c
        c.isLt
    have hrow : blockAnswer U s out r c = probePairRowS B hG hR hN z CX CY
        (congruenceMatrixCode (pairIdx s _ _) (pairIdx s _ _) (Ring.inverse (initMat C SX SY)))
        s W r c := by
      rw [blockAnswer, hcol, probePairColumnS, List.singleton_append, List.drop_one,
        List.tail_cons]
      exact blockOf_flatMap (fun r' => length_probePairRowS B hG hR hN z CX CY _ s W r' c) s r
        r.isLt
    refine ⟨?_, fun d hd => ?_⟩
    · rw [hrow, probePairRowS]
      simp only [ans, probePairAnswer]
      by_cases hz : initBlock (Ring.inverse (initMat C SX SY)) r c = 0
      · rw [ite_eq_left ((blockZeroS_iff _ r c).mpr hz), ite_eq_left hz]
        rfl
      · rw [ite_eq_right (fun h => hz ((blockZeroS_iff _ r c).mp h)), ite_eq_right hz, hSX, hSY,
          runS_enc, tblStateCode_order]
        rfl
    · simp only [ans, probePairAnswer] at hd
      split_ifs at hd with hz
      · exact absurd hd WithTop.top_ne_coe
      · rw [← WithTop.coe_inj.mp hd]
        exact tblRun_fits _ _ _ W SX SY _ _ _

end Spec

end Counting.ProbePair
