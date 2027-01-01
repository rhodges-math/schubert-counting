module

public import SchubertCounting.Paper.CountingLinearizeCodeEntry
public import SchubertCounting.Paper.CountingLinearizeCodeHold
public import SchubertCounting.Paper.CountingLinearizeAnchor
public import SchubertCounting.Paper.CountingFixedJoinZeroPencilSpec

/-!
# The code of the pencil of `Lin(Σ)` (Lemma 6.10)

On the input of a balanced triple and a label, `LinearizeCode.linPencilCode` is the code of the
pencil `linCoeffs` of `Lin(Σ)` over a coded field (`linPencilCode_eq`). With
`LinearizeCode.linPencilCode_FP`, the pencil is constructed from the triple and the anchor set in
deterministic polynomial time (Lemma 6.10).

* `optNum`: the number of a coefficient matrix in the coded order.
* `coeffs_lin_entry`: the entries of `linCoeffs` are those decided by `linPlus` and `linMinus`.
* `linPencilCode_eq`: **the code of the pencil.**
-/

@[expose] public section

namespace Counting.AnchorBlock

open Complexity LinearProgramming FPLinearAlgebra PrimeChart OrderIncidenceCode VecVer Incidence
  Linearize LinearizeCode BruhatIntervals.TypeA Matrix

variable {n : ℕ}

/-- The number of a coefficient matrix: `0` for `A₀`, `1 + i` for the letter `xᵢ` and
`1 + m_F + j` for the letter `yⱼ`. -/
def optNum {g r : ℕ} : Option (Fin g ⊕ Fin r) → ℕ
  | none => 0
  | some m => (finSumFinEquiv m).val + 1

/-- The coefficient matrix with number `t` in the coded order is `productAffineLetterEnum t`. -/
theorem optNum_enum {g r : ℕ} (t : Fin (g + r + 1)) :
    optNum (FixedJoin.productAffineLetterEnum g r t) = t.val := by
  refine Fin.cases ?_ (fun t => ?_) t
  · rw [FixedJoin.productAffineLetterEnum_zero]
    rfl
  · obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective t
    rw [FixedJoin.productAffineLetterEnum_succ]
    rfl

open Classical in
/-- The value of an entry of the pencil: `1`, `-1` or `0`. -/
noncomputable def linEntryVal (K : Type) [Field K] (y : List Bool) (l i j : ℕ) : K :=
  if linPlus y l i j then 1 else if linMinus y l i j then -1 else 0

/-- The code of the value of an entry is the coded entry. -/
theorem enc_linEntryVal (F : FieldCode) (c y : List Bool) (l i j : ℕ) :
    F.enc c (linEntryVal (F.K c) y l i j) = linEntryCode F c y l i j := by
  unfold linEntryVal linEntryCode
  split_ifs
  · exact (F.one_eq c).symm
  · rw [F.zero_eq, F.one_eq, F.sub_enc, zero_sub]
  · exact (F.zero_eq c).symm

section Values

variable {K : Type} [Field K] {y : List Bool} {l i j : ℕ}

private theorem val_one (h : linPlus y l i j) : linEntryVal K y l i j = 1 := by
  classical
  rw [linEntryVal, ite_eq_left h]

private theorem val_neg (h : ¬ linPlus y l i j) (h' : linMinus y l i j) :
    linEntryVal K y l i j = -1 := by
  classical
  rw [linEntryVal, ite_eq_right h, ite_eq_left h']

private theorem val_zero (h : ¬ linPlus y l i j) (h' : ¬ linMinus y l i j) :
    linEntryVal K y l i j = 0 := by
  classical
  rw [linEntryVal, ite_eq_right h, ite_eq_right h']

end Values

variable (u v w : Equiv.Perm (Fin n))

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "g" => paramCount α ζ
local notation "U" => linUpds u v w

/-- The number of the equation in row `i` is `i`. -/
theorem eqnNum_linEqn (i : Fin (linSize u v w)) : eqnNum ζ U (linEqn u v w i) = i.val := by
  rw [← eqnFin_val]
  exact congrArg Fin.val ((eqnFin ζ U).apply_symm_apply i)

/-- The number of the unknown in column `i` is `i`. -/
theorem unkNum_linUnk (i : Fin (linSize u v w)) : unkNum U (linUnk u v w i) = i.val := by
  rw [← unkFin_val]
  exact congrArg Fin.val ((unkFin U).apply_symm_apply i)

variable (hn : 2 ≤ n)
  (hb : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hu : (permutationCoxeterSystem n).BruhatLE u w)
  (hv : (permutationCoxeterSystem n).BruhatLE v w) (j : LowerPos n → LowerPos n)
  (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
  (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w))

local notation "Y" => primeIn u v w j E 0
local notation "Lb" => Label.ofData j E

include hn hb hu hv hL in
/-- **The entries of the pencil of `Lin(Σ)`**: the entry of `A_o` in the equation `e` and the
unknown `x` is decided, from the input, by `linPlus` and `linMinus` at the numbers of `o`, `e`
and `x`. -/
theorem coeffs_lin_entry (K : Type) [Field K] (o : Option (Fin g ⊕ Fin (paramCount α′ ζ)))
    (e : Eqn ζ U) (x : Unk U) :
    coeffs K (anchorRows ζ Lb) U o e x =
      linEntryVal K Y (optNum o) (eqnNum ζ U e) (unkNum U x) := by
  have hy : tripOf Y = tripleCode u v w := tripOf_primeIn u v w
  have hn0 : 0 < n := by omega
  have hNL : numLower (nOf Y) = numLower n := by rw [nOf_of u v w hy hn0]
  have h0 : nPar Y 0 = g := nPar_eq_paramCount u v w hy hn0 0
  have hcount : linCount Y = (U).length := linCount_eq u v w hy hn0
  have hInj := unkNum_injective U
  change coeffEntry K (anchorRows ζ Lb) U o e x = _
  rcases e with (f | k) | p
  · have hi : (posIdx n f.1).val < numLower n := (posIdx n f.1).isLt
    have hal : alw Y (posIdx n f.1) := (alw_of u v w hy hn0 f.1).2 f.2
    have hanc : ancPos Y (alRk Y (posIdx n f.1)) = unkNum U (.inl (anchorRows ζ Lb f)) := by
      rw [alRk_of u v w hy hn0 f, ancPos_of j E 0 hn hb hu hv hL f]
      rfl
    have hP : linPlus Y (optNum o) (posIdx n f.1) (unkNum U x) ↔
        optNum o = 0 ∧ x = .inl (anchorRows ζ Lb f) := by
      rw [← hInj.eq_iff (a := x) (b := .inl (anchorRows ζ Lb f)), ← hanc]
      unfold linPlus
      rw [hNL]
      constructor
      · rintro (⟨-, hl, ⟨-, hj⟩ | ⟨hna, -⟩⟩ | ⟨hle, -⟩ | ⟨hle, -⟩)
        · exact ⟨hl, hj⟩
        · exact absurd hal hna
        · omega
        · omega
      · rintro ⟨hl, hj⟩
        exact Or.inl ⟨hi, hl, Or.inl ⟨hal, hj⟩⟩
    have hM : ¬ linMinus Y (optNum o) (posIdx n f.1) (unkNum U x) := by
      unfold linMinus
      rw [hNL]
      rintro ⟨hle, -⟩
      omega
    change _ = linEntryVal K Y (optNum o) (posIdx n f.1) (unkNum U x)
    rcases o with _ | m
    · by_cases hx : x = .inl (anchorRows ζ Lb f)
      · rw [val_one (hP.2 ⟨rfl, hx⟩)]
        simp [coeffEntry, hx]
      · rw [val_zero (fun h => hx (hP.1 h).2) hM]
        simp [coeffEntry, hx]
    · rw [val_zero (fun h => absurd (hP.1 h).1 (by simp [optNum])) hM]
      rfl
  · have hk := k.2
    have hT : linHolder Y k (linTgtIdx Y k) = unkNum U (hold U k ((U)[k.val]'hk).tgt) := by
      rw [linTgtIdx_eq u v w hy hn0 hk]
      exact linHolder_eq u v w hy hn0 _ hk.le
    have hS : linHolder Y k (linSrcIdx Y k) = unkNum U (hold U k ((U)[k.val]'hk).src) := by
      rw [linSrcIdx_eq u v w hy hn0 hk]
      exact linHolder_eq u v w hy hn0 _ hk.le
    have hLet : linLet Y (linKey Y k) = (finSumFinEquiv ((U)[k.val]'hk).letter).val := by
      rw [linLet_eq u v w hy hn0 hk, h0]
      have hs : ∀ s : Fin g ⊕ Fin (paramCount α′ ζ),
          s.elim (fun i => i.val) (fun j => g + j.val) = (finSumFinEquiv s).val := by
        rintro (a | b) <;> simp
      exact hs _
    have e1 : unkNum U x = numLower n + k.val ↔ x = .inr k := hInj.eq_iff (b := .inr k)
    have e2 : unkNum U x = unkNum U (hold U k ((U)[k.val]'hk).tgt) ↔
        x = hold U k ((U)[k.val]'hk).tgt := hInj.eq_iff
    have e3 : unkNum U x = unkNum U (hold U k ((U)[k.val]'hk).src) ↔
        x = hold U k ((U)[k.val]'hk).src := hInj.eq_iff
    have hsub : numLower n + k.val - numLower n = k.val := by omega
    have hP (l : ℕ) : linPlus Y l (numLower n + k.val) (unkNum U x) ↔
        (l = 0 ∧ x = .inr k ∧ x ≠ hold U k ((U)[k.val]'hk).tgt) ∨
          (l ≠ 0 ∧ l - 1 < g ∧ (finSumFinEquiv ((U)[k.val]'hk).letter).val = l - 1 ∧
            x = hold U k ((U)[k.val]'hk).src) := by
      unfold linPlus
      rw [hNL, hsub, hT, hS, hLet, h0]
      simp only [ne_eq, e1, e2, e3]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩)
        · omega
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inr (Or.inl ⟨by omega, h⟩)
        · exact Or.inr (Or.inr ⟨by omega, h⟩)
    have hM (l : ℕ) : linMinus Y l (numLower n + k.val) (unkNum U x) ↔
        (l = 0 ∧ x = hold U k ((U)[k.val]'hk).tgt ∧ x ≠ .inr k) ∨
          (l ≠ 0 ∧ ¬ l - 1 < g ∧ (finSumFinEquiv ((U)[k.val]'hk).letter).val = l - 1 ∧
            x = hold U k ((U)[k.val]'hk).src) := by
      unfold linMinus
      rw [hNL, hsub, hT, hS, hLet, h0]
      simp only [ne_eq, e1, e2, e3]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    change _ = linEntryVal K Y (optNum o) (numLower n + k.val) (unkNum U x)
    rcases o with _ | m
    · change _ = linEntryVal K Y 0 (numLower n + k.val) (unkNum U x)
      have hc : coeffEntry K (anchorRows ζ Lb) U none (.inl (.inr k)) x =
          (if x = .inr k then 1 else 0) -
            (if x = hold U k ((U)[k.val]'hk).tgt then 1 else 0) := rfl
      rw [hc]
      by_cases ha : x = .inr k <;> by_cases hh : x = hold U k ((U)[k.val]'hk).tgt
      · rw [val_zero (fun h => by
            rcases (hP 0).1 h with h | h
            · exact h.2.2 hh
            · exact h.1 rfl)
          (fun h => by
            rcases (hM 0).1 h with h | h
            · exact h.2.2 ha
            · exact h.1 rfl), ite_eq_left ha, ite_eq_left hh, sub_self]
      · rw [val_one ((hP 0).2 (Or.inl ⟨rfl, ha, hh⟩)), ite_eq_left ha, ite_eq_right hh, sub_zero]
      · rw [val_neg (fun h => by
            rcases (hP 0).1 h with h | h
            · exact ha h.2.1
            · exact h.1 rfl)
          ((hM 0).2 (Or.inl ⟨rfl, hh, ha⟩)), ite_eq_right ha, ite_eq_left hh, zero_sub]
      · rw [val_zero (fun h => by
            rcases (hP 0).1 h with h | h
            · exact ha h.2.1
            · exact h.1 rfl)
          (fun h => by
            rcases (hM 0).1 h with h | h
            · exact hh h.2.1
            · exact h.1 rfl), ite_eq_right ha, ite_eq_right hh, sub_zero]
    · have hl : optNum (some m) - 1 = (finSumFinEquiv m).val := rfl
      have hl0 : optNum (some m) ≠ 0 := Nat.succ_ne_zero _
      have hlet : (finSumFinEquiv ((U)[k.val]'hk).letter).val = (finSumFinEquiv m).val ↔
          ((U)[k.val]'hk).letter = m := by
        rw [← Fin.ext_iff]
        exact finSumFinEquiv.injective.eq_iff
      have hc : coeffEntry K (anchorRows ζ Lb) U (some m) (.inl (.inr k)) x =
          if ((U)[k.val]'hk).letter = m ∧ x = hold U k ((U)[k.val]'hk).src then
            letterSign K m else 0 := rfl
      rw [hc]
      rcases m with a | b
      · have ha : (finSumFinEquiv (Sum.inl a : Fin g ⊕ Fin (paramCount α′ ζ))).val < g := by
          simp
        by_cases hd : ((U)[k.val]'hk).letter = .inl a ∧ x = hold U k ((U)[k.val]'hk).src
        · rw [ite_eq_left hd, val_one ((hP _).2 (Or.inr ⟨hl0, by rw [hl]; exact ha,
            by rw [hl]; exact hlet.2 hd.1, hd.2⟩))]
          rfl
        · rw [ite_eq_right hd, val_zero (fun h => by
              rcases (hP _).1 h with h | h
              · exact hl0 h.1
              · rw [hl] at h
                exact hd ⟨hlet.1 h.2.2.1, h.2.2.2⟩)
            (fun h => by
              rcases (hM _).1 h with h | h
              · exact hl0 h.1
              · rw [hl] at h
                exact h.2.1 ha)]
      · have hge : ¬ (finSumFinEquiv (Sum.inr b : Fin g ⊕ Fin (paramCount α′ ζ))).val < g := by
          simp
        by_cases hd : ((U)[k.val]'hk).letter = .inr b ∧ x = hold U k ((U)[k.val]'hk).src
        · rw [ite_eq_left hd, val_neg (fun h => by
              rcases (hP _).1 h with h | h
              · exact hl0 h.1
              · rw [hl] at h
                exact hge h.2.1)
            ((hM _).2 (Or.inr ⟨hl0, by rw [hl]; exact hge, by rw [hl]; exact hlet.2 hd.1,
              hd.2⟩))]
          rfl
        · rw [ite_eq_right hd, val_zero (fun h => by
              rcases (hP _).1 h with h | h
              · exact hl0 h.1
              · rw [hl] at h
                exact hd ⟨hlet.1 h.2.2.1, h.2.2.2⟩)
            (fun h => by
              rcases (hM _).1 h with h | h
              · exact hl0 h.1
              · rw [hl] at h
                exact hd ⟨hlet.1 h.2.2.1, h.2.2.2⟩)]
  · have hi : (posIdx n p.1).val < numLower n := (posIdx n p.1).isLt
    have hal : ¬ alw Y (posIdx n p.1) := fun h => p.2 ((alw_of u v w hy hn0 p.1).1 h)
    have hhold : linHolder Y (linCount Y) (posIdx n p.1) =
        unkNum U (hold U (U).length p.1) := by
      rw [hcount]
      exact linHolder_eq u v w hy hn0 p.1 le_rfl
    have hP : linPlus Y (optNum o) (posIdx n p.1) (unkNum U x) ↔
        optNum o = 0 ∧ x = hold U (U).length p.1 := by
      rw [← hInj.eq_iff (a := x) (b := hold U (U).length p.1), ← hhold]
      unfold linPlus
      rw [hNL]
      constructor
      · rintro (⟨-, hl, ⟨ha, -⟩ | ⟨-, hj⟩⟩ | ⟨hle, -⟩ | ⟨hle, -⟩)
        · exact absurd ha hal
        · exact ⟨hl, hj⟩
        · omega
        · omega
      · rintro ⟨hl, hj⟩
        exact Or.inl ⟨hi, hl, Or.inr ⟨hal, hj⟩⟩
    have hM : ¬ linMinus Y (optNum o) (posIdx n p.1) (unkNum U x) := by
      unfold linMinus
      rw [hNL]
      rintro ⟨hle, -⟩
      omega
    change _ = linEntryVal K Y (optNum o) (posIdx n p.1) (unkNum U x)
    rcases o with _ | m
    · by_cases hx : x = hold U (U).length p.1
      · rw [val_one (hP.2 ⟨rfl, hx⟩)]
        simp [coeffEntry, hx]
      · rw [val_zero (fun h => hx (hP.1 h).2) hM]
        simp [coeffEntry, hx]
    · rw [val_zero (fun h => absurd (hP.1 h).1 (by simp [optNum])) hM]
      rfl

include hn hb hu hv hL in
/-- **The code of the pencil of `Lin(Σ)`** over a coded field (Lemma 6.10): with
`LinearizeCode.linPencilCode_FP`, the pencil `linCoeffs` is written from the codes of the triple
and of the label in deterministic polynomial time. -/
theorem linPencilCode_eq (F : FieldCode) (c : List Bool) :
    linPencilCode F c Y = FixedJoin.productAffineCode F (linCoeffs u v w (F.K c) Lb) := by
  have hy : tripOf Y = tripleCode u v w := tripOf_primeIn u v w
  have hn0 : 0 < n := by omega
  have hs : linSizeOf Y = linSize u v w := by
    rw [linSizeOf, nOf_of u v w hy hn0, linCount_eq u v w hy hn0]
    rfl
  have hl : nPar Y 0 + nPar Y 1 = g + paramCount α′ ζ := by
    have e0 : nPar Y 0 = g := nPar_eq_paramCount u v w hy hn0 0
    have e1 : nPar Y 1 = paramCount α′ ζ := nPar_eq_paramCount u v w hy hn0 1
    rw [e0, e1]
  unfold linPencilCode FixedJoin.productAffineCode FPNormRank.subCode
  rw [hl, hs]
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.1 ht
  set s := linSize u v w
  have hss : 0 < s * s := Nat.pos_of_ne_zero fun h => by simp [h] at ht'
  have h1 : t / (s * s) < g + paramCount α′ ζ + 1 :=
    Nat.div_lt_of_lt_mul (by rwa [mul_comm] at ht')
  have h2 : t % (s * s) / s < s := Nat.div_lt_of_lt_mul (Nat.mod_lt _ hss)
  have h3 : t % (s * s) % s < s := Nat.mod_lt _ (Nat.pos_of_mul_pos_left hss)
  rw [FPNormRank.yAt, dite_eq_left ⟨h1, h2, h3⟩, Function.comp_apply, linCoeffs, submatrix_apply,
    coeffs_lin_entry u v w hn hb hu hv j E hL, optNum_enum, eqnNum_linEqn, unkNum_linUnk,
    enc_linEntryVal]

end Counting.AnchorBlock
