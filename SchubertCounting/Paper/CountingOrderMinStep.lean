module

public import SchubertCounting.Paper.CountingOrderMinCode
public import SchubertCounting.Paper.CountingScalarBlocksLemma

/-!
# One step of the deletion algorithm is correct

The state after `j` steps either records `+∞` for a singular evaluation `A_α(X, Y)`, or holds
the code of a pencil `A'` of size `S - j` and an integer `e` with
`ord_π det A_α(X, Y) = ord_π det A'_α(X, Y) + h² e`. One step keeps this invariant: by
Theorem 6.12 it detects a singular evaluation, and otherwise it picks a block `(r, c)` with finite
minimum entry order `d`, whose initial matrix is invertible by Lemma 8.29, and deletes row `c`
and column `r` (`detOrder_deletePencil`).

* `orderMinCost`: the exponents `α` read from the two lists of signed words.
* `OrderMinInv`: the invariant after `j` steps.
* `orderMinInv_step`: one step keeps it.
-/

@[expose] public section

namespace Counting.OrderMin

open Complexity FPLinearAlgebra LinearProgramming FixedJoin ScalarBlocks Matrix SkewFields SkewFP

noncomputable section

/-- The exponents `α` of the two lists, read from two lists of signed words of width `W`. -/
def orderMinCost (G R : List Bool → ℕ) (z : List Bool) (W : ℕ) (CX CY : List Bool) :
    Fin (G z) ⊕ Fin (R z) → ℤ :=
  Sum.elim (fun i => wordInt (blockOf W CX i.val)) (fun j => wordInt (blockOf W CY j.val))

/-- Padding a short list to width `W` appends `false` bits. -/
theorem fitTo_eq_append {W : ℕ} {x : List Bool} (h : x.length ≤ W) :
    fitTo W x = x ++ List.replicate (W - x.length) false := by
  unfold fitTo
  rw [List.take_append, List.take_of_length_le h, List.take_replicate]
  congr 2
  omega

/-- Reading the flag, the accumulator and the code back from a padded state. -/
theorem read_fitTo_state {V cap : ℕ} (b : Bool) (acc c : List Bool) (hacc : acc.length = V)
    (hc : 1 + V + c.length ≤ cap) :
    (fitTo cap ([b] ++ acc ++ c))[0]?.getD false = b ∧
      ((fitTo cap ([b] ++ acc ++ c)).drop 1).take V = acc ∧
      ((fitTo cap ([b] ++ acc ++ c)).drop (1 + V)).take c.length = c := by
  have hlen : ([b] ++ acc ++ c).length ≤ cap := by simp; omega
  rw [fitTo_eq_append hlen]
  refine ⟨rfl, ?_, ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.singleton_append, List.drop_succ_cons,
      List.drop_zero]
    exact List.take_left' hacc
  · rw [List.append_assoc, List.drop_left' (show ([b] ++ acc).length = 1 + V by simp [hacc]; omega)]
    exact List.take_left' rfl

private theorem rowCode_flag' (U : ℕ) (o : WithTop ℤ) :
    (productScalarRowCode U (some o))[1]?.getD false = true ↔ o ≠ ⊤ := by
  rcases o with _ | d
  · simp [productScalarRowCode]
    rfl
  · simp [productScalarRowCode]
    exact WithTop.coe_ne_top

private theorem rowCode_word' (U : ℕ) {d : ℤ} (hd : Fits U d) :
    wordInt ((productScalarRowCode U (some (d : WithTop ℤ))).drop 2) = d := by
  change wordInt (([true, true] ++ word U d).drop 2) = d
  have h2 : ([true, true] ++ word U d).drop 2 = word U d := rfl
  rw [h2, wordInt_word hd]

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- **The invariant after `j` deletion steps**: either `+∞` has been recorded for a singular
evaluation, or the state holds a pencil `A'` of size `S - j` and an integer `e` with
`ord_π det A_α(X, Y) = ord_π det A'_α(X, Y) + h² e`. -/
def OrderMinInv (z : List Bool) (S W : ℕ)
    (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin S) (Fin S) (B.code.K z))
    (a : Fin (G z) ⊕ Fin (R z) → ℤ) (j : ℕ) (st : List Bool) : Prop :=
  let h := productScalarH0 B hG hR hN z
  let cap := orderMinCap B hG hR hN z S W
  (st[0]?.getD false = true ∧ st.length = cap ∧ ¬ IsUnit (scalarOrdinarySquare C a h h)) ∨
  ∃ n, n + j = S ∧ ∃ (C' : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin n) (Fin n) (B.code.K z))
    (e : ℤ), st = fitTo cap ([false] ++ word (orderMinWordWidth B hG hR hN z S W) e ++
      productAffineCode B.code C') ∧
    (IsUnit (scalarOrdinarySquare C a h h) → IsUnit (scalarOrdinarySquare C' a h h)) ∧
    detOrder (scalarOrdinarySquare C a h h) =
      detOrder (scalarOrdinarySquare C' a h h) + (((h * h : ℕ) : ℤ) * e : ℤ) ∧
    |e| ≤ (j : ℤ) * 2 ^ (orderMinBlockWidth B hG hR hN z S W - 1)

/-- **One deletion step keeps the invariant**. -/
theorem orderMinInv_step (z : List Bool) (hv : B.Valid z) (hNPos : 0 < N z) {S W : ℕ}
    (hSN : S ≤ N z) (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin S) (Fin S) (B.code.K z))
    (CX CY : List Bool) {j : ℕ} (hj : j < S) {st : List Bool}
    (hInv : OrderMinInv B hG hR hN z S W C (orderMinCost G R z W CX CY) j st) :
    OrderMinInv B hG hR hN z S W C (orderMinCost G R z W CX CY) (j + 1)
      (fitTo (orderMinCap B hG hR hN z S W) (orderMinStepS B hG hR hN z CX CY S W j st)) := by
  have hhpos : 0 < productScalarH0 B hG hR hN z := productScalarH0_pos B hG hR hN z
  rcases hInv with ⟨htop, hlen, hsing⟩ | ⟨n, hnj, C', e, rfl, hU, hD, hB⟩
  · left
    rw [orderMinStepS, ite_eq_left htop, fitTo_of_length hlen]
    exact ⟨htop, hlen, hsing⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn : S - j = m + 1 := by omega
  have hm1 : m + 1 ≤ N z := by omega
  have hcodeLen : (productAffineCode B.code C').length = orderMinCodeLen B G R z (m + 1) := by
    rw [length_productAffineCode]
    rfl
  have hle : orderMinCodeLen B G R z (m + 1) ≤ orderMinCodeLen B G R z S := by
    unfold orderMinCodeLen
    have : (m + 1) * (m + 1) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
    gcongr
  obtain ⟨h0, hacc, hcode⟩ := read_fitTo_state (V := orderMinWordWidth B hG hR hN z S W)
    (cap := orderMinCap B hG hR hN z S W) false
    (word (orderMinWordWidth B hG hR hN z S W) e) (productAffineCode B.code C') (length_word _ e)
    (by rw [hcodeLen]; simp only [orderMinCap]; omega)
  rw [hcodeLen] at hcode
  have hcorr := productBlocksRawS_correct B hG hR hN z hv hNPos hm1 hhpos (dvd_refl _) C' W CX CY
  let h := productScalarH0 B hG hR hN z
  let a := orderMinCost G R z W CX CY
  let U := orderMinBlockWidth B hG hR hN z (m + 1) W
  let out := productBlocksRawS B hG hR hN z (productAffineCode B.code C') CX CY (m + 1) W
  have hOut0 : out[0]?.getD false = true ↔ IsUnit (scalarOrdinarySquare C' a h h) := hcorr.1
  have hZero : IsUnit (scalarOrdinarySquare C' a h h) ↔ IsUnit (scalarOrdinarySquare C' 0 h h) :=
    hcorr.2.1
  have hBlocks : ∀ (A : (Matrix ((Fin (m + 1) × Fin h) × Fin h) ((Fin (m + 1) × Fin h) × Fin h)
      (Laur (TensorGenField (B.code.K z) (Fin (G z)) (Fin (R z)) h h)))ˣ),
      A.val = scalarOrdinarySquare C' a h h → ∀ r c : Fin (m + 1),
        blockAnswer U (m + 1) out r c = productScalarRowCode U (some (blockMinOrder (A⁻¹).val r c))
          ∧ ∀ d : ℤ, blockMinOrder (A⁻¹).val r c = ↑d → Fits U d := hcorr.2.2
  have hstep : orderMinStepS B hG hR hN z CX CY S W j
      (fitTo (orderMinCap B hG hR hN z S W) ([false] ++ word (orderMinWordWidth B hG hR hN z S W) e
        ++ productAffineCode B.code C')) =
      if out[0]?.getD false then
        [false] ++ wsub (word (orderMinWordWidth B hG hR hN z S W) e)
          (word (orderMinWordWidth B hG hR hN z S W)
            (wordInt ((blockAnswer U (m + 1) out (orderMinPick U (m + 1) out / (m + 1))
              (orderMinPick U (m + 1) out % (m + 1))).drop 2))) ++
          deleteCodeS B.code z (productAffineCode B.code C') (G z + R z + 1) (m + 1)
            (orderMinPick U (m + 1) out % (m + 1)) (orderMinPick U (m + 1) out / (m + 1))
      else [true] ++ word (orderMinWordWidth B hG hR hN z S W) e := by
    unfold orderMinStepS
    rw [ite_eq_right (by rw [h0]; decide)]
    simp only [hn, hacc, hcode]
    rfl
  by_cases hunit : IsUnit (scalarOrdinarySquare C' a h h)
  swap
  · left
    rw [hstep, ite_eq_right (fun hf => hunit (hOut0.mp hf))]
    refine ⟨?_, length_fitTo _ _, fun hu => hunit (hU hu)⟩
    have := (read_fitTo_state (V := orderMinWordWidth B hG hR hN z S W)
      (cap := orderMinCap B hG hR hN z S W) true (word (orderMinWordWidth B hG hR hN z S W) e) []
      (length_word _ e) (by simp only [orderMinCap, List.length_nil]; omega)).1
    rwa [List.append_nil] at this
  have hflag := hOut0.mpr hunit
  let Au := hunit.unit
  have hAu : Au.val = scalarOrdinarySquare C' a h h := hunit.unit_spec
  have hb := hBlocks Au hAu
  have hex : ∃ q < (m + 1) * (m + 1),
      (blockAnswer U (m + 1) out (q / (m + 1)) (q % (m + 1)))[1]?.getD false = true := by
    have hne : (Au⁻¹).val ≠ 0 := by
      intro h0'
      have h1 := Au.inv_mul
      rw [h0', zero_mul] at h1
      let idx : (Fin (m + 1) × Fin h) × Fin h := ((0, ⟨0, hhpos⟩), ⟨0, hhpos⟩)
      have h2 := congrFun (congrFun h1 idx) idx
      simp at h2
    obtain ⟨x, y, hxy⟩ : ∃ x y, (Au⁻¹).val x y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (Matrix.ext hcon)
    refine ⟨x.1.1.val * (m + 1) + y.1.1.val, ?_, ?_⟩
    · have hx := x.1.1.isLt
      have hy := y.1.1.isLt
      nlinarith
    · have hq1 : (x.1.1.val * (m + 1) + y.1.1.val) / (m + 1) = x.1.1.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt y.1.1.isLt,
          Nat.zero_add]
      have hq2 : (x.1.1.val * (m + 1) + y.1.1.val) % (m + 1) = y.1.1.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.1.1.isLt]
      rw [hq1, hq2, (hb x.1.1 y.1.1).1, rowCode_flag']
      intro htop
      have hle : blockMinOrder (Au⁻¹).val x.1.1 y.1.1 ≤
          ordL (invBlock (Au⁻¹).val x.1.1 y.1.1 (((), x.1.2), x.2) (((), y.1.2), y.2)) :=
        Finset.inf_le (Finset.mem_univ ((((), x.1.2), x.2), (((), y.1.2), y.2)))
      rw [htop, top_le_iff] at hle
      have hent : invBlock (Au⁻¹).val x.1.1 y.1.1 (((), x.1.2), x.2) (((), y.1.2), y.2) =
          (Au⁻¹).val x y := rfl
      rw [hent] at hle
      unfold ordL at hle
      simp only [ite_eq_left_iff, WithTop.coe_ne_top, imp_false, not_not] at hle
      exact hxy hle
  have hp : orderMinPick U (m + 1) out < (m + 1) * (m + 1) := firstIdx_lt_iff.mpr hex
  have hpflag := firstIdx_spec hp
  let r' : Fin (m + 1) := ⟨orderMinPick U (m + 1) out / (m + 1), div_lt_of_lt_mul' hp⟩
  let c : Fin (m + 1) := ⟨orderMinPick U (m + 1) out % (m + 1), mod_lt_of_lt_mul' hp⟩
  have hbr := hb r' c
  have hpflag' : (blockAnswer U (m + 1) out r' c)[1]?.getD false = true := hpflag
  rw [hbr.1, rowCode_flag'] at hpflag'
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hpflag'
  have hfit := hbr.2 d hd.symm
  have hdread : wordInt ((blockAnswer U (m + 1) out (orderMinPick U (m + 1) out / (m + 1))
      (orderMinPick U (m + 1) out % (m + 1))).drop 2) = d := by
    change wordInt ((blockAnswer U (m + 1) out r' c).drop 2) = d
    rw [hbr.1, ← hd, rowCode_word' _ hfit]
  have hprof : ExactScalarProfile (invBlock (Au⁻¹).val r' c) d := by
    have := (scalarBlocks_initial B hG hR hN z hv hNPos hm1 hhpos (dvd_refl _) C' a
      (hZero.mp hunit)).2 Au hAu r' c
    rwa [← hd] at this
  obtain ⟨hDel, hDelU⟩ := detOrder_deletePencil C' a Au hAu r' c hprof
  have hdel : deleteCodeS B.code z (productAffineCode B.code C') (G z + R z + 1) (m + 1)
      (orderMinPick U (m + 1) out % (m + 1)) (orderMinPick U (m + 1) out / (m + 1)) =
      productAffineCode B.code (deletePencil C' c r') := deleteCodeS_enc C' c r'
  right
  refine ⟨m, by omega, deletePencil C' c r', e - d, ?_, fun _ => hDelU, ?_, ?_⟩
  · rw [hstep, ite_eq_left hflag, hdread, wsub_word, hdel]
  · obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp (mt detOrder_eq_top_iff.mp (not_not.mpr hunit))
    rw [hD, hDel, ← hx, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add]
    congr 1
    ring
  · have hUle : orderMinBlockWidth B hG hR hN z (m + 1) W ≤ orderMinBlockWidth B hG hR hN z S W :=
      scalarProductWordWidth_mono _ _ (by omega)
    have hpow : (2 : ℤ) ^ (orderMinBlockWidth B hG hR hN z (m + 1) W - 1) ≤
        2 ^ (orderMinBlockWidth B hG hR hN z S W - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hfit' : |d| < 2 ^ (orderMinBlockWidth B hG hR hN z (m + 1) W - 1) := hfit
    have he : |e - d| ≤ |e| + |d| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le e (-d)
    push_cast
    linarith

end

end Counting.OrderMin
