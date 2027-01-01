module

public import SchubertCounting.Paper.CountingFPImpEntFP
public import SchubertCounting.Paper.CountingFPImpRows

/-!
# The improving and retaining tests on codes

A comparison of read dimensions is a comparison of two sums of chain ranks.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra Complexity LinearProgramming SkewFP CanonFP

variable {F : FieldCode} {G D : List Bool → ℕ}

/-- Compare the increases in rank from the two reading rows. -/
def chainGainLtS (O : CanonOps F G D (fun _ _ => 0)) (z s ys xs xt vs vt : List Bool)
    (e m n h N r r' : ℕ) : Bool :=
  decide (chainRkS O z s ys xs xt e m n h N r true + chainRkS O z s ys vs vt e m n h N r' false <
    chainRkS O z s ys vs vt e m n h N r' true + chainRkS O z s ys xs xt e m n h N r false)

/-- The improving test on the word code of a chain and the letter index of one direction. -/
def testImprovingS (O : CanonOps F G D (fun _ _ => 0)) (z s ys w : List Bool)
    (e m n h N d : ℕ) : Bool :=
  let g := e * (h * h)
  let rows := emptyRowsS g N
  chainGainLtS O z s ys (appendWordS g N rows (appS g N w d)) (readTagsS g N 0 0)
    (appendWordS g N rows w) (readTagsS g N 0 (d + 1)) e m n h N 1 1

/-- The retaining test on the codes of the retained chains and one candidate. -/
def testRetainS (O : CanonOps F G D (fun _ _ => 0)) (z s ys rows w : List Bool)
    (e m n h N d : ℕ) : Bool :=
  let g := e * (h * h)
  let r := uval rows
  chainGainLtS O z s ys rows (readTagsS g N r 0)
    (appendWordS g N rows w) (readTagsS g N r (d + 1)) e m n h N r (r + 1)

private theorem chainRowsCode_append {e h N : ℕ}
    (Ls : List (List (Direction e h) × Option (Direction e h))) (hLs : Ls.length < N)
    (l : List (Direction e h) × Option (Direction e h)) :
    appendWordS (e * (h * h)) N (chainRowsCode N Ls)
      (wordCode (e * (h * h)) N (chainWord l.1)) = chainRowsCode N (Ls ++ [l]) := by
  unfold chainRowsCode
  rw [appendWordS_listCode _ (by simpa using hLs), List.map_append, List.map_singleton]

private theorem chainRowsCode_single {e h N : ℕ} (hN : 0 < N)
    (js : List (Direction e h)) (o : Option (Direction e h)) :
    appendWordS (e * (h * h)) N (emptyRowsS (e * (h * h)) N)
      (wordCode (e * (h * h)) N (chainWord js)) = chainRowsCode N [(js, o)] := by
  rw [emptyRowsS_eq, appendWordS_listCode [] hN]
  rfl

private theorem chainTagsCode_single {e h N : ℕ} (js : List (Direction e h))
    (o : Option (Direction e h)) :
    readTagsS (e * (h * h)) N 0 (chainTagVal o) = chainTagsCode N [(js, o)] := by
  unfold readTagsS chainTagsCode
  refine List.flatMap_congr fun i _ => ?_
  by_cases hi : i = 0
  · subst i
    simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [hi, chainTagVal]

variable (O : CanonOps F G D (fun _ _ => 0)) (z : List Bool) {e m n h N : ℕ}
  (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
  (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
  (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
  (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z)))
  (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
  (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))

include h₁ h₂ hC in
private theorem chainRkS_single {js : List (Direction e h)} {o : Option (Direction e h)}
    (hL : js.length ≤ N) (hN : 1 ≤ N)
    (hD : let H := (N + 1) * h; widthD (G z) (e * (m * H) + n * H) ≤ D z) (rd : Bool) :
    chainRkS O z (sysListCode F z (G z) m n sys) (subCode F z e h Y) (chainRowsCode N [(js, o)])
      (chainTagsCode N [(js, o)]) e m n h N 1 rd =
      chainsRank (tensMat C Y) (dirMat C) N [(js, o)] rd := by
  apply chainRkS_eq O z sys Qi h₁ h₂ C hC Y [(js, o)] hN ?_ (by simpa using hD) rd
  intro i
  rw [List.mem_singleton.1 (List.get_mem [(js, o)] i)]
  exact hL

include h₁ h₂ hC in
/-- **The improving test on codes detects an image outside the range of the current matrix.** -/
theorem testImprovingS_iff {js : List (Direction e h)} (hN : js.length + 1 < N)
    (hD : let H := (N + 1) * h; widthD (G z) (e * (m * H) + n * H) ≤ D z)
    (j : Direction e h) :
    testImprovingS O z (sysListCode F z (G z) m n sys) (subCode F z e h Y)
      (wordCode (e * (h * h)) N (chainWord js)) e m n h N (letIdx (dirLetter j)) = true ↔
      ¬ (chainSub (tensMat C Y) (dirMat C) js).map (mulVecRight (dirMat C j)) ≤
        LinearMap.range (mulVecRight (tensMat C Y)) := by
  have hN0 : 0 < N := by omega
  have hlen : js.length ≤ N := by omega
  have hlen' : (j :: js).length ≤ N := by simpa using hN.le
  simp only [testImprovingS]
  have ht₀ : readTagsS (e * (h * h)) N 0 0 = chainTagsCode N [(j :: js, none)] :=
    chainTagsCode_single (j :: js) none
  have ht₁ : readTagsS (e * (h * h)) N 0 (letIdx (dirLetter j) + 1) =
      chainTagsCode N [(js, some j)] := chainTagsCode_single js (some j)
  rw [appS_wordCode (chainWord js) (by rw [chainWord, List.length_map, List.length_reverse]; omega)
    (letIdx_lt (dirLetter j)), letOf_letIdx, ← chainWord_cons,
    chainRowsCode_single hN0 _ none, chainRowsCode_single hN0 _ (some j),
    ht₀, ht₁]
  unfold chainGainLtS
  simp only [decide_eq_true_iff, chainRkS_single O z sys Qi h₁ h₂ C hC Y hlen' hN0 hD,
    chainRkS_single O z sys Qi h₁ h₂ C hC Y hlen hN0 hD]
  exact improveRanks_lt_iff (tensMat C Y) (dirMat C) hN j

include h₁ h₂ hC in
/-- **The retaining test on codes detects a new chain outside the retained span.** -/
theorem testRetainS_iff {Rs : List (List (Direction e h))} (hRs : Rs.length < N)
    (hN : ∀ p ∈ Rs, p.length < N) (hnil : [] ∈ Rs) {js : List (Direction e h)}
    (hjs : js.length < N) (j : Direction e h)
    (hinside : (chainSub (tensMat C Y) (dirMat C) js).map (mulVecRight (dirMat C j)) ≤
      LinearMap.range (mulVecRight (tensMat C Y)))
    (hD : ∀ r ≤ N, let H := (r * N + 1) * h; widthD (G z) (e * (m * H) + n * H) ≤ D z) :
    testRetainS O z (sysListCode F z (G z) m n sys) (subCode F z e h Y)
      (chainRowsCode N (retainedReads Rs)) (wordCode (e * (h * h)) N (chainWord js))
      e m n h N (letIdx (dirLetter j)) = true ↔
      ¬ chainSub (tensMat C Y) (dirMat C) (j :: js) ≤ retSpan (tensMat C Y) (dirMat C) Rs := by
  let A := retainedReads Rs
  let B := A ++ [(js, some j)]
  have hA : A.length = Rs.length := List.length_map ..
  have hB : B.length = Rs.length + 1 := by simp [B, hA]
  have hslotsA : ∀ l ∈ A, l.1.length < N := by
    rintro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    exact hN p hp
  have hslotsB : ∀ l ∈ B, l.1.length < N := by
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact hslotsA _ hl
    · rwa [List.mem_singleton.1 hl]
  have eA rd := chainRkS_eq O z sys Qi h₁ h₂ C hC Y A (by omega)
    (fun i => (hslotsA _ (List.get_mem ..)).le) (hD A.length (by omega)) rd
  have eB rd := chainRkS_eq O z sys Qi h₁ h₂ C hC Y B (by omega)
    (fun i => (hslotsB _ (List.get_mem ..)).le) (hD B.length (by omega)) rd
  have hlen : uval (chainRowsCode N A) = Rs.length := by
    rw [chainRowsCode, uval_listCode _ (by simpa only [List.length_map, hA] using hRs.le),
      List.length_map, hA]
  simp only [testRetainS]
  rw [show retainedReads Rs = A from rfl, hlen, ← chainTagsCode_retainedReads,
    chainRowsCode_append A (by omega) (js, some j), ← chainTagsCode_append]
  unfold chainGainLtS
  rw [decide_eq_true_iff, ← hB, ← hA, eA, eA, eB, eB]
  exact extendRanks_lt_iff (tensMat C Y) (dirMat C) hnil hN hjs j hinside

end FPNormRank

end Counting
