module

public import SchubertCounting.Paper.CountingFPMagnusGram

/-!
# Bases of the Magnus word columns

At each level, apply each transition matrix to every column of the preceding basis.
Retain the independent candidates, in the order of the letters and then of the columns.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- The storage width of a list of columns. -/
def magBasisWidth (W n : ℕ) : ℕ := n + 1 + n * (n * W)

private theorem magBasisWidth_unary {W N : List Bool → ℕ} (hW : UnaryFn W) (hN : UnaryFn N) :
    UnaryFn fun q => magBasisWidth (W q) (N q) :=
  (hN.add (UnaryFn.const 1)).add (hN.mul (hN.mul hW))

/-- The all-false string of the storage width, which codes the empty list of columns. -/
def magBasisEmpty (W n : ℕ) : List Bool := List.replicate (magBasisWidth W n) false

private theorem magBasisEmpty_code (W n : ℕ) :
    magBasisEmpty W n = magBasisCode W ([] : List (Fin n → ℤ)) := by
  unfold magBasisEmpty
  symm
  refine List.eq_replicate_iff.2 ⟨length_magBasisCode W [] (by simp), ?_⟩
  have hz : word W 0 = List.replicate W false := by
    simpa only [Nat.cast_zero, toBitsLE_zero] using word_natCast W 0
  simp [magBasisCode, List.mem_flatMap, ucode, vecStr, padVec, hz]

/-- Append one column below the storage bound. -/
def pushMagBasisS (W n : ℕ) (b c : List Bool) : List Bool :=
  let m := magBasisSize n b
  ucode (n + 1) (m + 1) ++ (List.range n).flatMap fun i =>
    if i = m then fitTo (n * W) c else magBasisAt W n b i

private theorem length_pushMagBasisS (W n : ℕ) (b c : List Bool) :
    (pushMagBasisS W n b c).length = magBasisWidth W n := by
  have hm : magBasisSize n b ≤ n := Nat.min_le_right _ _
  rw [pushMagBasisS, List.length_append, length_ucode (by omega), magBasisWidth]
  exact congrArg (fun r => n + 1 + r) (length_flatMap_range_const _ _ _ fun i => by
    split <;> simp [magBasisAt])

private theorem pushMagBasisS_code {W n : ℕ} (B : List (Fin n → ℤ)) (c : Fin n → ℤ)
    (hB : B.length < n) :
    pushMagBasisS W n (magBasisCode W B) (vecStr W (padVec c) n) = magBasisCode W (B ++ [c]) := by
  rw [pushMagBasisS, magBasisSize_code _ B hB.le]
  conv_rhs => unfold magBasisCode
  rw [List.length_append, List.length_singleton]
  dsimp only
  congr 1
  refine List.flatMap_congr fun i h => ?_
  have hi := List.mem_range.1 h
  split_ifs with h
  · subst i
    have hc : (vecStr W (padVec c) n).length = n * W :=
      length_flatMap_range_const _ _ _ fun _ => length_word _ _
    rw [fitTo_of_length hc]
    simp [List.getD]
  · rw [magBasisAt_code B hB.le hi]
    rcases Nat.lt_or_ge i B.length with hlt | hge
    · rw [List.getD_append _ _ _ _ hlt]
    · have hl : i ≥ (B ++ [c]).length := by simp; omega
      rw [List.getD_eq_default _ _ hl, List.getD_eq_default _ _ hge]

/-- One step of the greedy column selection on codes. -/
def greedyMagS (W n : ℕ) (b c : List Bool) : List Bool :=
  if magBasisSize n b < n ∧ magIndepS W n b c = true then pushMagBasisS W n b c else b

private theorem length_greedyMagS {W n : ℕ} {b c : List Bool}
    (hb : b.length = magBasisWidth W n) : (greedyMagS W n b c).length = magBasisWidth W n := by
  unfold greedyMagS
  split_ifs
  · exact length_pushMagBasisS _ _ _ _
  · exact hb

private theorem greedyMagS_code {n : ℕ} (B : List (Fin n → ℤ)) (c : Fin n → ℤ) (hi : IndepList B)
    (hB : ∀ b ∈ B ++ [c], ∀ i, |b i| ≤ (2 : ℤ) ^ (n * n)) :
    greedyMagS (magWidth n) n (magBasisCode (magWidth n) B) (vecStr (magWidth n) (padVec c) n) =
      magBasisCode (magWidth n) (greedyIns B c) := by
  rw [greedyMagS, magBasisSize_code _ B (length_le_of_indepList hi), magIndepS_eq B c hi hB]
  unfold greedyIns
  by_cases h : indepTest B c = true
  · have hn := length_le_of_indepList ((indepTest_iff hi c).1 h)
    rw [List.length_append, List.length_singleton] at hn
    rw [ite_eq_left h, ite_eq_left ⟨by omega, h⟩]
    exact pushMagBasisS_code B c (by omega)
  · rw [ite_eq_right h, ite_eq_right fun hr => h hr.2]

/-- Accumulate the eligible images of a basis under one letter. -/
def magExtendS (W g : ℕ) (x : List Bool) (n j : ℕ) (b s : List Bool) : List Bool :=
  loopN (fun k acc => greedyMagS W n acc (magActS W g x n j false (magBasisAt W n b k)))
    (magBasisSize n b) (fitTo (magBasisWidth W n) s)

/-- The next degree reads the letters in increasing order. -/
def magLevelS (W g : ℕ) (x : List Bool) (n : ℕ) (b : List Bool) : List Bool :=
  loopN (fun j acc => magExtendS W g x n j b acc) g (magBasisEmpty W n)

private theorem length_magExtendS (W g : ℕ) (x : List Bool) (n j : ℕ) (b s : List Bool) :
    (magExtendS W g x n j b s).length = magBasisWidth W n :=
  length_loopN (fun _ _ => length_greedyMagS) (length_fitTo _ _) _

private theorem length_magLevelS (W g : ℕ) (x : List Bool) (n : ℕ) (b : List Bool) :
    (magLevelS W g x n b).length = magBasisWidth W n :=
  length_loopN (fun _ _ _ => length_magExtendS _ _ _ _ _ _ _) (List.length_replicate ..) _

private theorem loopN_foldl_code {A B C : Type} (f : A → B → A) (enc : A → C)
    (step : ℕ → C → C) (L : List B) (s : A)
    (h : ∀ i (hi : i < L.length),
      step i (enc ((L.take i).foldl f s)) = enc (f ((L.take i).foldl f s) L[i])) :
    loopN step L.length (enc s) = enc (L.foldl f s) := by
  have hloop : ∀ i ≤ L.length, loopN step i (enc s) = enc ((L.take i).foldl f s) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i < L.length := by omega
      rw [loopN_succ, ih hi'.le, List.take_succ_eq_append_getElem hi', List.foldl_append]
      exact h i hi'
  simpa using hloop L.length le_rfl

private theorem magExtendS_code {g D : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D)
    (j : Fin g) (B : List (Fin (x.length + 1) → ℤ)) (hB : B.length ≤ x.length + 1)
    (S : List (Fin (x.length + 1) → ℤ)) (hS : IndepList S)
    (hbound : ∀ b ∈ S ++ B.map (magnusMat x j *ᵥ ·), ∀ i,
      |b i| ≤ (2 : ℤ) ^ ((x.length + 1) * (x.length + 1))) :
    magExtendS (magWidth (x.length + 1)) g (wordCode g D x) (x.length + 1) j
      (magBasisCode (magWidth (x.length + 1)) B) (magBasisCode (magWidth (x.length + 1)) S) =
      magBasisCode (magWidth (x.length + 1)) ((B.map (magnusMat x j *ᵥ ·)).foldl greedyIns S) := by
  let n := x.length + 1
  let W := magWidth n
  let L := B.map (magnusMat x j *ᵥ ·)
  have hL : L.length = B.length := List.length_map _
  have hlen : (magBasisCode W S).length = magBasisWidth W n :=
    length_magBasisCode _ _ (length_le_of_indepList hS)
  rw [magExtendS, magBasisSize_code _ B hB, fitTo_of_length hlen, ← hL]
  refine loopN_foldl_code greedyIns (magBasisCode W) _ L S fun k hk => ?_
  have hkB : k < B.length := hk.trans_le hL.le
  rw [magBasisAt_code B hB (hkB.trans_le hB),
    List.getD_eq_getElem _ _ hkB, magActS_vecStr x hx j false]
  have hc : L[k] = magnusMat x j *ᵥ B[k] := by simp [L]
  simp only [Bool.false_eq_true, ite_false, ← hc]
  obtain ⟨hs, hm, -⟩ := foldl_greedyIns (L.take k) hS
  rw [greedyMagS_code _ _ hs]
  intro b hb i
  apply hbound b _ i
  rcases List.mem_append.1 hb with hb | hb
  · rcases hm b hb with hb | hb
    · exact List.mem_append_left _ hb
    · exact List.mem_append_right _ (List.mem_of_mem_take hb)
  · exact List.mem_append_right _ ((List.mem_singleton.1 hb).symm ▸ List.getElem_mem hk)

private theorem magLevelS_code {g D m : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D)
    (hm : m < x.length + 1) :
    magLevelS (magWidth (x.length + 1)) g (wordCode g D x) (x.length + 1)
      (magBasisCode (magWidth (x.length + 1)) (colBasis x m)) =
      magBasisCode (magWidth (x.length + 1)) (colBasis x (m + 1)) := by
  let n := x.length + 1
  let W := magWidth n
  let B := colBasis x m
  let T := List.finRange g
  let cs (j : Fin g) := B.map (magnusMat x j *ᵥ ·)
  have hcs (j : Fin g) (b : Fin n → ℤ) (hb : b ∈ cs j) (i : Fin n) :
      |b i| ≤ (2 : ℤ) ^ (n * n) := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    obtain ⟨w, hw, rfl⟩ := mem_colBasis hc
    rw [← wordCol_cons]
    exact abs_magWordCol_le x (j :: w) (by simp; omega) i
  have h0 : IndepList ([] : List (Fin n → ℤ)) := fun x _ => funext fun i => i.elim0
  have hb : colBasis x (m + 1) = T.foldl (fun S j => (cs j).foldl greedyIns S) [] := by
    rw [colBasis, show (allIdx : List (Fin g)) = T from Fin.sort_univ g, greedyBasis,
      List.foldl_flatMap]
  have hTl : T.length = g := List.length_finRange
  rw [magLevelS, magBasisEmpty_code, hb]
  conv_lhs => arg 2; rw [← hTl]
  refine loopN_foldl_code (fun S j => (cs j).foldl greedyIns S) (magBasisCode W) _ T []
    fun j hj => ?_
  let S := (T.take j).foldl (fun S j => (cs j).foldl greedyIns S) []
  have he : S = ((T.take j).flatMap cs).foldl greedyIns [] := List.foldl_flatMap.symm
  have hs := foldl_greedyIns ((T.take j).flatMap cs) h0
  have hJ : (T[j] : ℕ) = j := by simp [T]
  have hSi : IndepList S := he.symm ▸ hs.1
  have hbounds (b : Fin n → ℤ) (hb : b ∈ S ++ cs T[j]) (i : Fin n) :
      |b i| ≤ (2 : ℤ) ^ (n * n) := by
    rcases List.mem_append.1 hb with hb | hb
    · rw [he] at hb
      rcases hs.2.1 b hb with he | he
      · simp at he
      · obtain ⟨j', -, hb'⟩ := List.mem_flatMap.1 he
        exact hcs j' b hb' i
    · exact hcs _ b hb i
  simpa only [hJ] using magExtendS_code x hx T[j] B (length_colBasis_le _ _) S hSi hbounds

/-- The code of the all-ones column of length `n`, with entries of width `W`. -/
def magOnes (W n : ℕ) : List Bool := (List.range n).flatMap fun _ => word W 1

private theorem magOnes_code (W n : ℕ) :
    magOnes W n = vecStr W (padVec (1 : Fin n → ℤ)) n := by
  refine flatMap_range_eq_vecStr fun i hi => ?_
  simp [padVec, hi]

/-- The bases at successive degrees, starting from the all-ones column. -/
def magBasisS (W g : ℕ) (x : List Bool) (n m : ℕ) : List Bool :=
  loopN (fun _ => magLevelS W g x n) m
    (pushMagBasisS W n (magBasisEmpty W n) (magOnes W n))

/-- The Magnus basis algorithm computes the encoded basis at the given degree. -/
theorem magBasisS_code {g D m : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D)
    (hm : m ≤ x.length + 1) :
    magBasisS (magWidth (x.length + 1)) g (wordCode g D x) (x.length + 1) m =
      magBasisCode (magWidth (x.length + 1)) (colBasis x m) := by
  induction m with
  | zero =>
    rw [magBasisS, loopN_zero, magBasisEmpty_code, magOnes_code,
      pushMagBasisS_code [] 1 (by simp)]
    rfl
  | succ m ih =>
    rw [magBasisS, loopN_succ, ← magBasisS, ih (by omega), magLevelS_code x hx (by omega)]

section Polytime

variable {W G N J M : List Bool → ℕ} {X B C S : List Bool → List Bool}

private theorem magBasisEmpty_FP (hW : UnaryFn W) (hN : UnaryFn N) :
    (fun q => magBasisEmpty (W q) (N q)) ∈ FP :=
  (magBasisWidth_unary hW hN).replicate_mem_FP false

private theorem pushMagBasisS_FP (hW : UnaryFn W) (hN : UnaryFn N) (hB : B ∈ FP) (hC : C ∈ FP) :
    (fun q => pushMagBasisS (W q) (N q) (B q) (C q)) ∈ FP := by
  have hm := magBasisSize_unary hN hB
  have hW' := hW.comp pairFst_mem_FP
  have hN' := hN.comp pairFst_mem_FP
  have hB' := mem_FP_comp pairFst_mem_FP hB
  have hC' := mem_FP_comp pairFst_mem_FP hC
  exact Cobham.appendFn_mem_FP (ucode_FP (hN.add (UnaryFn.const 1)) (hm.add (UnaryFn.const 1)))
    (flatMap_range_mem_FP' hN
      (FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx (hm.comp pairFst_mem_FP))
        (fitTo_mem_FP (hN'.mul hW') hC') (magBasisAt_FP hW' hN' hB' UnaryFn.idx)))

private theorem greedyMagS_FP (hW : UnaryFn W) (hN : UnaryFn N) (hB : B ∈ FP) (hC : C ∈ FP) :
    (fun q => greedyMagS (W q) (N q) (B q) (C q)) ∈ FP :=
  FPPred.ite_mem_FP ((FPPred.lt (magBasisSize_unary hN hB) hN).and (magIndepS_FP hW hN hB hC))
    (pushMagBasisS_FP hW hN hB hC) hB

private theorem magExtendS_FP (hW : UnaryFn W) (hG : UnaryFn G) (hN : UnaryFn N) (hJ : UnaryFn J)
    (hX : X ∈ FP) (hB : B ∈ FP) (hS : S ∈ FP) :
    (fun q => magExtendS (W q) (G q) (X q) (N q) (J q) (B q) (S q)) ∈ FP := by
  have hW₂ := hW.comp ctx₂_mem_FP
  have hN₂ := hN.comp ctx₂_mem_FP
  have hslot := magBasisAt_FP hW₂ hN₂ (mem_FP_comp ctx₂_mem_FP hB) UnaryFn.idx
  have hc := magActS_FP hW₂ (hG.comp ctx₂_mem_FP) hN₂ (mem_FP_comp ctx₂_mem_FP hX)
    (hJ.comp ctx₂_mem_FP) false hslot
  have hstate := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hwidth := magBasisWidth_unary hW hN
  exact loopN_mem_FP (step := fun q k s =>
    greedyMagS (W q) (N q) s (magActS (W q) (G q) (X q) (N q) (J q) false
      (magBasisAt (W q) (N q) (B q) k))) (greedyMagS_FP hW₂ hN₂ hstate hc)
    (fitTo_mem_FP hwidth hS) (magBasisSize_unary hN hB) hwidth
    (fun _ _ _ => length_greedyMagS) (fun _ => length_fitTo _ _)

private theorem magLevelS_FP (hW : UnaryFn W) (hG : UnaryFn G) (hN : UnaryFn N)
    (hX : X ∈ FP) (hB : B ∈ FP) :
    (fun q => magLevelS (W q) (G q) (X q) (N q) (B q)) ∈ FP := by
  exact loopN_mem_FP (step := fun q j s => magExtendS (W q) (G q) (X q) (N q) j (B q) s)
    (magExtendS_FP (hW.comp ctx₂_mem_FP) (hG.comp ctx₂_mem_FP) (hN.comp ctx₂_mem_FP)
      UnaryFn.idx (mem_FP_comp ctx₂_mem_FP hX) (mem_FP_comp ctx₂_mem_FP hB)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
    (magBasisEmpty_FP hW hN) hG (magBasisWidth_unary hW hN)
    (fun _ _ _ _ => length_magExtendS _ _ _ _ _ _ _) (fun _ => List.length_replicate ..)

private theorem magOnes_FP (hW : UnaryFn W) (hN : UnaryFn N) :
    (fun q => magOnes (W q) (N q)) ∈ FP :=
  flatMap_range_mem_FP' hN (WordFn.const (hW.comp pairFst_mem_FP) 1)

/-- The bases of Magnus word columns are computed in polynomial time. -/
theorem magBasisS_FP (hW : UnaryFn W) (hG : UnaryFn G) (hN : UnaryFn N)
    (hX : X ∈ FP) (hM : UnaryFn M) :
    (fun q => magBasisS (W q) (G q) (X q) (N q) (M q)) ∈ FP := by
  exact loopN_mem_FP (step := fun q _ => magLevelS (W q) (G q) (X q) (N q))
    (magLevelS_FP (hW.comp ctx₂_mem_FP) (hG.comp ctx₂_mem_FP) (hN.comp ctx₂_mem_FP)
      (mem_FP_comp ctx₂_mem_FP hX) (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
    (pushMagBasisS_FP hW hN (magBasisEmpty_FP hW hN) (magOnes_FP hW hN)) hM
    (magBasisWidth_unary hW hN) (fun _ _ _ _ => length_magLevelS _ _ _ _ _)
    (fun _ => length_pushMagBasisS _ _ _ _)

/-- Scan a column-major integer matrix, retaining the independent columns in order. -/
def integerColumnBasisS (W n t : ℕ) (A : List Bool) : List Bool :=
  loopN (fun i s => greedyMagS W n s (blockOf (n * W) A i)) t (magBasisEmpty W n)

end Polytime

end CanonFP
end Counting
