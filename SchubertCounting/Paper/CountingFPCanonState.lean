module

public import SchubertCounting.Paper.CountingFPCanonStep

/-!
# One round of the canonical form on codes

A round keeps the candidates passing the selection test (`Counting.CanonFP.keptB`) and lists
them in the order of their numbers: the `i`-th kept candidate is the first candidate that is
kept with exactly `i` kept candidates before it (`Counting.CanonFP.pickB`). On a list code the
round gives the list code of the kept candidates (`Counting.CanonFP.roundS_listCode`), in
polynomial time (`Counting.CanonFP.roundS_FP`).
-/

@[expose] public section

namespace Counting

namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP

/-! ### Counting and picking -/

section Count

variable (p : ℕ → Bool)

/-- The number of `t' < t` with `p t'`. -/
def cntB (t : ℕ) : ℕ := ((Finset.range t).filter fun t' => p t' = true).card

/-- The index of number `i` (from `0`) among the indices with `p`, searched below `n`. -/
def pickB (n i : ℕ) : ℕ := firstIdx (fun t => p t = true ∧ cntB p t = i) n

variable {p}

/-- One more index. -/
theorem cntB_succ (t : ℕ) : cntB p (t + 1) = cntB p t + if p t = true then 1 else 0 := by
  unfold cntB
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

/-- The count is monotone. -/
theorem cntB_mono {t t' : ℕ} (h : t ≤ t') : cntB p t ≤ cntB p t' :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- The count grows past an index with `p`. -/
theorem cntB_lt {t t' : ℕ} (hp : p t = true) (h : t < t') : cntB p t < cntB p t' := by
  have := cntB_mono (p := p) (show t + 1 ≤ t' by omega)
  rw [cntB_succ] at this
  simp only [hp, ↓reduceIte] at this
  omega

/-- Every number below the count is the count before some index with `p`. -/
theorem exists_of_lt_cntB {n i : ℕ} (h : i < cntB p n) : ∃ t < n, p t = true ∧ cntB p t = i := by
  induction n with
  | zero => simp [cntB] at h
  | succ n ih =>
    rw [cntB_succ] at h
    by_cases hi : i < cntB p n
    · obtain ⟨t, ht, h1, h2⟩ := ih hi
      exact ⟨t, by omega, h1, h2⟩
    · by_cases hp : p n = true
      · simp only [hp, ↓reduceIte] at h
        exact ⟨n, by omega, hp, by omega⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, add_zero] at h
        omega

/-- **The picked index**: below `n`, with `p`, and with `i` indices with `p` before it. -/
theorem pickB_spec {n i : ℕ} (h : i < cntB p n) :
    pickB p n i < n ∧ p (pickB p n i) = true ∧ cntB p (pickB p n i) = i := by
  have hlt : pickB p n i < n := firstIdx_lt_iff.2 (exists_of_lt_cntB h)
  exact ⟨hlt, (firstIdx_spec hlt).1, (firstIdx_spec hlt).2⟩

/-- Every index with `p` is picked. -/
theorem pickB_cntB {n t : ℕ} (ht : t < n) (hp : p t = true) : pickB p n (cntB p t) = t :=
  firstIdx_eq_of ht.le (fun _ hk hk' => (cntB_lt hk'.1 hk).ne hk'.2) fun _ => ⟨hp, rfl⟩

end Count

/-! ### A round -/

variable (F : FieldCode)

/-- The number of kept candidates of a round. -/
def nKept (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) (c : List Bool) : ℕ :=
  cntB (keptB F z s cmp g R D c) (nCand g D)

/-- **One round of the canonical form on codes**: the list code of the kept candidates, in the
order of their numbers (at most `D` of them, each slot of fixed length). -/
def roundS (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) (c : List Bool) : List Bool :=
  ucode (D + 1) (min (nKept F z s cmp g R D c) D) ++ (List.range D).flatMap fun i =>
    fitTo (D * (2 * g + 1)) (if i < min (nKept F z s cmp g R D c) D then
      candS g D c (pickB (keptB F z s cmp g R D c) (nCand g D) i) else emptyW g D)

/-- The length of a round code. -/
theorem length_roundS (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) (c : List Bool) :
    (roundS F z s cmp g R D c).length = D + 1 + D * (D * (2 * g + 1)) := by
  unfold roundS
  rw [List.length_append, length_ucode (by omega),
    length_flatMap_range_const _ _ _ fun _ => length_fitTo _ _]

variable {F}

/-- The kept candidates as words. -/
def roundW {g : ℕ} (kept : ℕ → Bool) (T : List (List (Fin g × Bool))) (n : ℕ) :
    List (List (Fin g × Bool)) :=
  (List.range (cntB kept n)).map fun i => candW T (pickB kept n i)

/-- **A round on a list code** gives the list code of the kept candidates. -/
theorem roundS_listCode {z s : List Bool} {cmp : WordCmp} {g R D : ℕ}
    {T : List (List (Fin g × Bool))} (hT : T.length ≤ D) (hTl : ∀ q ∈ T, q.length < D)
    (hk : nKept F z s cmp g R D (listCode g D T) ≤ D) :
    roundS F z s cmp g R D (listCode g D T) =
      listCode g D (roundW (keptB F z s cmp g R D (listCode g D T)) T (nCand g D)) := by
  rw [roundS, min_eq_left hk]
  conv_rhs => rw [listCode]
  unfold roundW
  rw [List.length_map, List.length_range, ← nKept]
  congr 1
  refine List.flatMap_congr fun i _ => ?_
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range,
      candS_listCode hT hTl (pickB_spec h).1, fitTo_of_length (length_wordCode' _ _ _)]
  · rw [List.getD_eq_default _ _ (by simpa using h), emptyW_eq,
      fitTo_of_length (length_wordCode' _ _ _)]

/-- The members of a round. -/
theorem mem_roundW {g : ℕ} {kept : ℕ → Bool} {T : List (List (Fin g × Bool))} {n : ℕ}
    (y : List (Fin g × Bool)) : y ∈ roundW kept T n ↔ ∃ t < n, kept t = true ∧ candW T t = y := by
  unfold roundW
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, (pickB_spec hi).1, (pickB_spec hi).2.1, rfl⟩
  · rintro ⟨t, ht, hk, rfl⟩
    exact ⟨cntB kept t, cntB_lt hk ht, by rw [pickB_cntB ht hk]⟩

/-! ### Polynomial time -/

variable {Z S C : List Bool → List Bool} {G Rr Dd : List Bool → ℕ} {cmp : List Bool → WordCmp}

/-- The number of kept candidates is a polynomial-time number. -/
theorem nKept_unary (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G)
    (hR : UnaryFn Rr) (hD : UnaryFn Dd) (hC : C ∈ FP) :
    UnaryFn fun q => nKept F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) (C q) := by
  have h1 : ∀ {Y : List Bool → List Bool}, Y ∈ FP → (fun y => Y (pairFst y)) ∈ FP :=
    fun h => mem_FP_comp pairFst_mem_FP h
  refine (UnaryFn.count (nCand_unary hG hD) (keptB_FP (F := F) hcmp (h1 hZ) (h1 hS)
    (hG.comp pairFst_mem_FP) (hR.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP) (h1 hC)
    UnaryFn.idx)).of_eq fun q => ?_
  simp [nKept, cntB, pairFst_pair, pairSnd_pair]

/-- Picking the `i`-th kept candidate is polynomial-time. -/
theorem pickKept_unary (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G)
    (hR : UnaryFn Rr) (hD : UnaryFn Dd) (hC : C ∈ FP) {I : List Bool → ℕ} (hI : UnaryFn I) :
    UnaryFn fun q => pickB (keptB F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) (C q))
      (nCand (G q) (Dd q)) (I q) := by
  have h1 : ∀ {Y : List Bool → List Bool}, Y ∈ FP → (fun y => Y (pairFst y)) ∈ FP :=
    fun h => mem_FP_comp pairFst_mem_FP h
  have hk1 := keptB_FP (F := F) hcmp (h1 hZ) (h1 hS) (hG.comp pairFst_mem_FP)
    (hR.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP) (h1 hC) UnaryFn.idx
  have hk2 := keptB_FP (F := F) hcmp (h1 (h1 hZ)) (h1 (h1 hS))
    ((hG.comp pairFst_mem_FP).comp pairFst_mem_FP) ((hR.comp pairFst_mem_FP).comp pairFst_mem_FP)
    ((hD.comp pairFst_mem_FP).comp pairFst_mem_FP) (h1 (h1 hC)) UnaryFn.idx
  have hcnt := UnaryFn.count UnaryFn.idx hk2
  refine UnaryFn.firstIdx_of_iff (nCand_unary hG hD)
    (FPPred.and hk1 (FPPred.eq hcnt (hI.comp pairFst_mem_FP))) fun q j _ => ?_
  simp [cntB, pairFst_pair, pairSnd_pair]

/-- **A round on codes is polynomial-time.** -/
theorem roundS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G)
    (hR : UnaryFn Rr) (hD : UnaryFn Dd) (hC : C ∈ FP) :
    (fun q => roundS F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) (C q)) ∈ FP := by
  have h1 : ∀ {Y : List Bool → List Bool}, Y ∈ FP → (fun y => Y (pairFst y)) ∈ FP :=
    fun h => mem_FP_comp pairFst_mem_FP h
  have hG1 := hG.comp pairFst_mem_FP
  have hD1 := hD.comp pairFst_mem_FP
  have hn := nKept_unary (F := F) hcmp hZ hS hG hR hD hC
  have hm := hn.min hD
  refine Cobham.appendFn_mem_FP (ucode_FP (hD.add (UnaryFn.const 1)) hm)
    (flatMap_range_mem_FP' hD (fitTo_mem_FP (hD1.mul (((UnaryFn.const 2).mul hG1).add
      (UnaryFn.const 1))) (FPPred.ite_mem_FP (FPPred.lt UnaryFn.idx (hm.comp pairFst_mem_FP))
      (candS_FP hG1 hD1 (h1 hC) (pickKept_unary (F := F) hcmp (h1 hZ) (h1 hS) hG1
        (hR.comp pairFst_mem_FP) hD1 (h1 hC) UnaryFn.idx)) (emptyW_FP hG1 hD1))))

end CanonFP

end Counting
