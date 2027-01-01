module

public import SchubertCounting.Paper.CountingPrimeReaderCode
public import SchubertCounting.Paper.CountingPrimeReaderIdx
public import SchubertCounting.Paper.CountingPrimeTestSound

/-!
# The reading at `θ = 0` on strings computes `readOut`

On the codes of the output of the leading-data test, the checks on strings are the checks at
`θ = 0` (`codeReg_iff`, `codeValZero_iff`, `codeValPrime_iff`: `C(0)` regular, in `𝔽_p`,
zero), and on the input `pair ((w, label), 1^{p₀}) (true :: leadEnc …)` the string reading
`primeReader` is the reading `readOut` at `θ = 0` with `m` classes and the anchor columns
`allowedRank (labelCol …)` (`primeReader_leadEnc`).
-/

@[expose] public section

namespace Counting

open Complexity Polynomial BruhatIntervals.TypeA

section Codes

variable {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]} [Fact (Irreducible q)] (hq : q.Monic) {N : ℕ}
  (hN : q.natDegree ≤ N)
include hN

/-- The vanishing of a coefficient, on codes. -/
theorem codeCoefZero_iff (P : (AdjoinRoot q)[X]) (i : ℕ) :
    CodeCoefZero N (extPolyEnc hq P) i ↔ P.coeff i = 0 := by
  rw [extCoord_zero_iff hq hN (P.coeff i)]
  simp only [CodeCoefZero, polyCoord_extPolyEnc]

/-- **Regularity at zero**, on codes. -/
theorem codeReg_iff {cn cd : (AdjoinRoot q)[X]} (hd : cd.natDegree < N) :
    CodeReg N (extPolyEnc hq cn) (extPolyEnc hq cd) ↔
      ∀ i < cd.natTrailingDegree, cn.coeff i = 0 := by
  simp only [CodeReg, trailOf_extPolyEnc hq hN cd hd, codeCoefZero_iff hq hN]

/-- **The value at zero vanishes**, on codes. -/
theorem codeValZero_iff {cn cd : (AdjoinRoot q)[X]} (hd : cd.natDegree < N) :
    CodeValZero N (extPolyEnc hq cn) (extPolyEnc hq cd) ↔ OptData.atZeroQ cn cd = 0 := by
  simp only [CodeValZero, trailOf_extPolyEnc hq hN cd hd, codeCoefZero_iff hq hN,
    OptData.atZeroQ, div_eq_zero_iff]

/-- **The value at zero lies in `𝔽_p`**, on codes. -/
theorem codeValPrime_iff {cn cd : (AdjoinRoot q)[X]} (hd : cd.natDegree < N) :
    CodeValPrime N p (extPolyEnc hq cn) (extPolyEnc hq cd) ↔
      ∃ c : ZMod p, OptData.atZeroQ cn cd = algebraMap (ZMod p) (AdjoinRoot q) c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcoord : ∀ c : ZMod p, (∀ l < N, polyCoord (extPolyEnc hq cn) cd.natTrailingDegree l =
      c.val * polyCoord (extPolyEnc hq cd) cd.natTrailingDegree l % p) ↔
      cn.coeff cd.natTrailingDegree =
        algebraMap (ZMod p) (AdjoinRoot q) c * cd.coeff cd.natTrailingDegree := by
    intro c
    rw [extCoord_eq_iff hq hN]
    simp only [polyCoord_extPolyEnc, extCoord_algebraMap_mul]
  simp only [CodeValPrime, trailOf_extPolyEnc hq hN cd hd, codeCoefZero_iff hq hN, OptData.atZeroQ]
  constructor
  · rintro (h | ⟨c, hc, h⟩)
    · exact ⟨0, by rw [h, div_zero, map_zero]⟩
    · by_cases hb : cd.coeff cd.natTrailingDegree = 0
      · exact ⟨0, by rw [hb, div_zero, map_zero]⟩
      · have hv : ((c : ZMod p)).val = c := ZMod.val_cast_of_lt hc
        have he := (hcoord (c : ZMod p)).1 (by rw [hv]; exact h)
        exact ⟨(c : ZMod p), by rw [he, mul_div_cancel_right₀ _ hb]⟩
  · rintro ⟨c, hc⟩
    by_cases hb : cd.coeff cd.natTrailingDegree = 0
    · exact Or.inl hb
    · refine Or.inr ⟨c.val, ZMod.val_lt c, (hcoord c).2 ?_⟩
      rw [← hc, div_mul_cancel₀ _ hb]

end Codes

/-- The empty code has lowest degree `0`. -/
theorem trailOf_nil (N : ℕ) : trailOf [] N = 0 := by
  unfold trailOf
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨-, k, -, l, -, h⟩
  exact h (by simp [polyCoord, extCoord, nthBlock_nil])

/-- The empty entry is regular. -/
theorem codeReg_nil (N : ℕ) : CodeReg N (pairFst []) (pairSnd []) := by
  intro i hi
  have h0 : pairSnd [] = [] := rfl
  rw [h0, trailOf_nil] at hi
  exact absurd hi (Nat.not_lt_zero _)

section Main

variable {n : ℕ} {u v w : Equiv.Perm (Fin n)} {j : LowerPos n → LowerPos n}
  {E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ}
  {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]} (hq : q.Monic) {r s ℓ : ℕ}
  (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) (AdjoinRoot q)) (χn χd : (AdjoinRoot q)[X])
  (Cn Cd : Fin (numLower n) × Fin ℓ → Fin s × Fin ℓ → (AdjoinRoot q)[X])

/-- The entry `((i, 0), (j, 0))` read. -/
theorem rdNumDen_leadEnc (y : List Bool) (hℓ : 0 < ℓ) (i : Fin (numLower n)) (k : Fin s) :
    rdNumC (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)) i k =
        extPolyEnc hq (Cn (i, ⟨0, hℓ⟩) (k, ⟨0, hℓ⟩)) ∧
      rdDenC (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)) i k =
        extPolyEnc hq (Cd (i, ⟨0, hℓ⟩) (k, ⟨0, hℓ⟩)) := by
  have h := rdEnt_leadEnc hq Z χn χd Cn Cd y i ⟨0, hℓ⟩ k ⟨0, hℓ⟩
  simp only [Nat.add_zero] at h
  simp only [rdNumC, rdDenC, rdEll_leadEnc, h, pairFst_pair, pairSnd_pair, and_self]

variable (hn : 2 ≤ n)
  (hbal : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hu : (permutationCoxeterSystem n).BruhatLE u w) (hw : (permutationCoxeterSystem n).BruhatLE v w)
  (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w))
include hn hbal hu hw

omit [Fact p.Prime] in
/-- The index data read from the input. -/
theorem rd_primeIn (y : List Bool) :
    numPos (rdTrip (pair (primeIn u v w j E p) y)) = numLower n ∧
      rdPrime (pair (primeIn u v w j E p) y) = p ∧
      ∀ k < numLower n, rdAnc (pair (primeIn u v w j E p) y) k = anchorIdx j k := by
  simp only [rdTrip, rdPrime, rdAnc, rdLab, primeIn, pairFst_pair, pairSnd_pair,
    List.length_replicate]
  exact ⟨numPos_tripleCode u v w (by omega), trivial,
    fun k hk => ancRead_tripleCode u v w hn hbal hu hw j E hk⟩

include hL

omit [Fact p.Prime] in
/-- The number of classes and the anchor columns read from the input. -/
theorem rdNum_primeIn (y : List Bool) :
    rdNum (pair (primeIn u v w j E p) y) = Fintype.card (AllowedPos (Fin.revPerm * w)) ∧
      ∀ i : Fin (numLower n), rdCls (pair (primeIn u v w j E p) y) i =
        allowedRank (labelCol hL ((posIdx n).symm i)) := by
  obtain ⟨hpos, -, hanc⟩ := rd_primeIn (p := p) hn hbal hu hw y
  refine ⟨?_, fun i => ?_⟩
  · rw [rdNum, hpos, card_allowedPos_fixed hL]
    exact congrArg Finset.card (Finset.filter_congr fun k hk => by
      rw [hanc k (Finset.mem_range.1 hk)]; rfl)
  · rw [allowedRank_labelCol hL, OrderIso.apply_symm_apply, rdCls, hanc i i.isLt]
    exact congrArg Finset.card (Finset.filter_congr fun k hk => by
      rw [hanc k ((Finset.mem_range.1 hk).trans (anchorIdx_lt j i.isLt))]; rfl)

/-- **The string reading is the reading `readOut` at `θ = 0`**, on the input and the output of
the leading-data test. -/
theorem primeReader_leadEnc [Fact (Irreducible q)]
    (hs : Fintype.card (AllowedPos (Fin.revPerm * w)) ≤ s) :
    primeReader (pair (primeIn u v w j E p) (true :: leadEnc hq ℓ Z χn χd Cn Cd)) =
      readOut χn χd Cn Cd (Fintype.card (AllowedPos (Fin.revPerm * w)))
        fun i => allowedRank (labelCol hL ((posIdx n).symm i)) := by
  obtain ⟨hpos, hpr, -⟩ := rd_primeIn (p := p) hn hbal hu hw (true :: leadEnc hq ℓ Z χn χd Cn Cd)
  obtain ⟨hnum, hcls⟩ := rdNum_primeIn (p := p) hn hbal hu hw hL
    (true :: leadEnc hq ℓ Z χn χd Cn Cd)
  have hell := rdEll_leadEnc hq Z χn χd Cn Cd (primeIn u v w j E p)
  obtain ⟨hqN, -, hχd⟩ := degrees_chi_lt hq Z χn χd Cn Cd (primeIn u v w j E p)
  have hN := hqN.le
  have hclt : ∀ i, allowedRank (labelCol hL ((posIdx n).symm i)) <
      Fintype.card (AllowedPos (Fin.revPerm * w)) := fun i => allowedRank_lt _
  unfold primeReader readOut
  by_cases hℓ : 0 < ℓ
  swap
  · rw [dite_eq_right (fun h => hℓ h.1), ite_eq_right (fun h => hℓ (hell ▸ h.1))]
  rw [dite_eq_left ⟨hℓ, fun i => (hclt i).trans_le hs⟩]
  have hiff : ReadChecks (pair (primeIn u v w j E p) (true :: leadEnc hq ℓ Z χn χd Cn Cd)) ↔
      OutOK hℓ χn χd Cn Cd (Fintype.card (AllowedPos (Fin.revPerm * w)))
        fun i => allowedRank (labelCol hL ((posIdx n).symm i)) := by
    constructor
    · rintro ⟨-, hreg, hchi, hprime, hoff⟩
      refine ⟨fun ⟨i, α⟩ ⟨k, β⟩ => ?_, ?_, fun i k hk => ?_, fun i k hk hne => ?_⟩
      · obtain ⟨h1, h2, -, h4⟩ := entries_lt hq Z χn χd Cn Cd (primeIn u v w j E p) i α k β
        have h := hreg _ h1 _ h2
        rwa [rdEnt_leadEnc, pairFst_pair, pairSnd_pair, codeReg_iff hq hN h4] at h
      · rwa [rdChi_leadEnc, pairFst_pair, pairSnd_pair, trailOf_extPolyEnc hq hN χd hχd,
          codeCoefZero_iff hq hN] at hchi
      · have h := hprime i (by rw [hpos]; exact i.isLt) k (by rw [hnum]; exact hk)
        obtain ⟨e1, e2⟩ := rdNumDen_leadEnc hq Z χn χd Cn Cd (primeIn u v w j E p) hℓ i k
        rw [e1, e2, hpr, codeValPrime_iff hq hN
          (entries_lt hq Z χn χd Cn Cd (primeIn u v w j E p) i ⟨0, hℓ⟩ k ⟨0, hℓ⟩).2.2.2] at h
        exact h
      · have h := hoff i (by rw [hpos]; exact i.isLt) k (by rw [hnum]; exact hk)
          (by rw [hcls i]; exact hne)
        obtain ⟨e1, e2⟩ := rdNumDen_leadEnc hq Z χn χd Cn Cd (primeIn u v w j E p) hℓ i k
        rw [e1, e2, codeValZero_iff hq hN
          (entries_lt hq Z χn χd Cn Cd (primeIn u v w j E p) i ⟨0, hℓ⟩ k ⟨0, hℓ⟩).2.2.2] at h
        exact h
    · intro hok
      refine ⟨by rw [hell]; exact hℓ, fun r hr c hc => ?_, ?_, fun i hi k hk => ?_,
        fun i hi k hk hne => ?_⟩
      · by_cases hrt : r < numLower n * ℓ
        · have hr' : r = r / ℓ * ℓ + r % ℓ := by rw [Nat.mul_comm]; exact (Nat.div_add_mod r ℓ).symm
          have hri : r / ℓ < numLower n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrt)
          by_cases hcs : c < s * ℓ
          · have hc' : c = c / ℓ * ℓ + c % ℓ := by
              rw [Nat.mul_comm]; exact (Nat.div_add_mod c ℓ).symm
            have hci : c / ℓ < s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcs)
            have h4 := (entries_lt hq Z χn χd Cn Cd (primeIn u v w j E p) ⟨r / ℓ, hri⟩
              ⟨r % ℓ, Nat.mod_lt _ hℓ⟩ ⟨c / ℓ, hci⟩ ⟨c % ℓ, Nat.mod_lt _ hℓ⟩).2.2.2
            have he := rdEnt_leadEnc hq Z χn χd Cn Cd (primeIn u v w j E p) ⟨r / ℓ, hri⟩
              ⟨r % ℓ, Nat.mod_lt _ hℓ⟩ ⟨c / ℓ, hci⟩ ⟨c % ℓ, Nat.mod_lt _ hℓ⟩
            dsimp only at he
            rw [← hr', ← hc'] at he
            rw [he, pairFst_pair, pairSnd_pair, codeReg_iff hq hN h4]
            exact hok.reg _ _
          · have he := rdEnt_leadEnc_col hq Z χn χd Cn Cd (primeIn u v w j E p) ⟨r / ℓ, hri⟩
              ⟨r % ℓ, Nat.mod_lt _ hℓ⟩ (not_lt.1 hcs)
            dsimp only at he
            rw [← hr'] at he
            rw [he]
            exact codeReg_nil _
        · rw [rdEnt_leadEnc_row hq Z χn χd Cn Cd _ (not_lt.1 hrt)]
          exact codeReg_nil _
      · rw [rdChi_leadEnc, pairFst_pair, pairSnd_pair, trailOf_extPolyEnc hq hN χd hχd,
          codeCoefZero_iff hq hN]
        exact hok.chi
      · rw [hpos] at hi
        rw [hnum] at hk
        have ks : k < s := hk.trans_le hs
        obtain ⟨e1, e2⟩ := rdNumDen_leadEnc hq Z χn χd Cn Cd (primeIn u v w j E p) hℓ ⟨i, hi⟩
          ⟨k, ks⟩
        dsimp only at e1 e2
        rw [e1, e2, hpr, codeValPrime_iff hq hN (entries_lt hq Z χn χd Cn Cd
          (primeIn u v w j E p) ⟨i, hi⟩ ⟨0, hℓ⟩ ⟨k, ks⟩ ⟨0, hℓ⟩).2.2.2]
        exact hok.prime ⟨i, hi⟩ ⟨k, ks⟩ hk
      · rw [hpos] at hi
        rw [hnum] at hk
        have ks : k < s := hk.trans_le hs
        have hc := hcls ⟨i, hi⟩
        dsimp only at hc
        rw [hc] at hne
        obtain ⟨e1, e2⟩ := rdNumDen_leadEnc hq Z χn χd Cn Cd (primeIn u v w j E p) hℓ ⟨i, hi⟩
          ⟨k, ks⟩
        dsimp only at e1 e2
        rw [e1, e2, codeValZero_iff hq hN (entries_lt hq Z χn χd Cn Cd
          (primeIn u v w j E p) ⟨i, hi⟩ ⟨0, hℓ⟩ ⟨k, ks⟩ ⟨0, hℓ⟩).2.2.2]
        exact hok.off ⟨i, hi⟩ ⟨k, ks⟩ hk hne
  by_cases hok : OutOK hℓ χn χd Cn Cd (Fintype.card (AllowedPos (Fin.revPerm * w)))
      fun i => allowedRank (labelCol hL ((posIdx n).symm i))
  · rw [ite_eq_left hok, ite_eq_left (hiff.2 hok)]
    refine congrArg (List.cons true) ?_
    rw [hpos]
    apply List.ext_getElem (by simp)
    intro k h1 h2
    have hk : k < numLower n := by simpa using h1
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [decide_eq_decide]
    simp only [List.getElem_range]
    have hc := hcls ⟨k, hk⟩
    dsimp only at hc
    rw [hc]
    obtain ⟨e1, e2⟩ := rdNumDen_leadEnc hq Z χn χd Cn Cd (primeIn u v w j E p) hℓ ⟨k, hk⟩
      ⟨_, (hclt ⟨k, hk⟩).trans_le hs⟩
    dsimp only at e1 e2
    rw [e1, e2, codeValZero_iff hq hN (entries_lt hq Z χn χd Cn Cd (primeIn u v w j E p) ⟨k, hk⟩
      ⟨0, hℓ⟩ ⟨_, (hclt ⟨k, hk⟩).trans_le hs⟩ ⟨0, hℓ⟩).2.2.2]
    rfl
  · rw [ite_eq_right hok, ite_eq_right (fun h => hok (hiff.1 h))]

end Main

end Counting
