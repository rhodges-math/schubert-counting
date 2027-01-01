module

public import SchubertCounting.Paper.CountingFPRoundMove
public import SchubertCounting.FPLinearAlgebra.ZModCode

/-!
# Growing the square of whole blocks on codes

Store the ordered row and column indices and the last successful specialization. Try each
candidate row, column and trial scalar in fixed order.
-/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LinearProgramming

/-- Read a stored unary index. -/
def roundSqRead (W : ℕ) (s : List Bool) (i : ℕ) : ℕ := uval (blockOf W s i)

/-- Reading a stored unary index is polynomial-time. -/
theorem roundSqRead_unary {W I : List Bool → ℕ} {S : List Bool → List Bool}
    (hW : UnaryFn W) (hS : S ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun q => roundSqRead (W q) (S q) (I q) :=
  uval_unary (blockOf_mem_FP hW hS hI)

private theorem blockOf_roundSet {W d i j : ℕ} (s a : List Bool) (hj : j < d) :
    blockOf W (roundSet W d i s a) j = if j = i then fitTo W a else blockOf W s j := by
  apply blockOf_flatMap _ _ _ hj
  intro l
  split_ifs <;> simp

/-- Add a candidate row and column at position `k` and store its trial scalar. -/
def roundSqCandidate (n T t k : ℕ) (s : List Bool) (v : ℕ) : List Bool :=
  let W := n + T
  let d := 2 * t + 1
  let s₁ := roundSet W d (2 * k) s (ucode W (v / T / n))
  let s₂ := roundSet W d (2 * k + 1) s₁ (ucode W (v / T % n))
  roundSet W d (2 * t) s₂ (ucode W (v % T))

/-- The stored indices after adding a candidate: the new trial scalar, row and column, and the old
entries elsewhere. -/
theorem roundSqCandidate_read {n T t k v i : ℕ} (s : List Bool)
    (hv : v < n * n * T) (hi : i < 2 * t + 1) :
    roundSqRead (n + T) (roundSqCandidate n T t k s v) i =
      if i = 2 * t then v % T else if i = 2 * k + 1 then v / T % n
      else if i = 2 * k then v / T / n else roundSqRead (n + T) s i := by
  have ht : 0 < T := by
    by_contra! h
    have ht0 : T = 0 := by omega
    simp [ht0] at hv
  have hn : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    simp [hn0] at hv
  have hv' := (Nat.div_lt_iff_lt_mul ht).2 hv
  have hq := (Nat.div_lt_iff_lt_mul hn).2 hv'
  have hr := Nat.mod_lt (v / T) hn
  have hs := Nat.mod_lt v ht
  unfold roundSqRead roundSqCandidate
  rw [blockOf_roundSet _ _ hi, blockOf_roundSet _ _ hi, blockOf_roundSet _ _ hi]
  split_ifs <;> simp [fitTo_of_length, length_ucode, uval_ucode,
    show v % T ≤ n + T by omega, show v / T % n ≤ n + T by omega,
    show v / T / n ≤ n + T by omega]

/-- Find the first extension that passes the rank test. -/
def roundSqStep (n T t k : ℕ) (test : ℕ → List Bool → Bool) (s : List Bool) : List Bool :=
  let j := firstIdx (fun v => test (k + 1) (roundSqCandidate n T t k s v) = true) (n * n * T)
  roundSqCandidate n T t k s j

/-- The selected square after `t` steps. -/
def roundSqRunS (n T t : ℕ) (test : ℕ → List Bool → Bool) : List Bool :=
  loopN (fun k s => roundSqStep n T t k test s) t (List.replicate ((2 * t + 1) * (n + T)) false)

private theorem roundSqCandidate_FP {N T M K V : List Bool → ℕ} {S : List Bool → List Bool}
    (hN : UnaryFn N) (hT : UnaryFn T) (hM : UnaryFn M) (hK : UnaryFn K) (hV : UnaryFn V)
    (hS : S ∈ FP) :
    (fun q => roundSqCandidate (N q) (T q) (M q) (K q) (S q) (V q)) ∈ FP := by
  have hw := hN.add hT
  have hd := ((UnaryFn.const 2).mul hM).add (UnaryFn.const 1)
  have hr := roundSet_FP hw hd ((UnaryFn.const 2).mul hK) hS
    (ucode_FP hw ((hV.div hT).div hN))
  have hs := roundSet_FP hw hd (((UnaryFn.const 2).mul hK).add (UnaryFn.const 1)) hr
    (ucode_FP hw ((hV.div hT).mod hN))
  exact roundSet_FP hw hd ((UnaryFn.const 2).mul hM) hs (ucode_FP hw (hV.mod hT))

private theorem roundSqStep_FP {N T M : List Bool → ℕ}
    {Test : List Bool → ℕ → List Bool → Bool} {Z S : List Bool → List Bool} {K : List Bool → ℕ}
    (hN : UnaryFn N) (hT : UnaryFn T) (hM : UnaryFn M)
    (hTest : ∀ {Z' S' : List Bool → List Bool} {I : List Bool → ℕ},
      Z' ∈ FP → S' ∈ FP → UnaryFn I → (fun q => [Test (Z' q) (I q) (S' q)]) ∈ FP)
    (hZ : Z ∈ FP) (hS : S ∈ FP) (hK : UnaryFn K) :
    (fun q => roundSqStep (N (Z q)) (T (Z q)) (M (Z q)) (K q) (Test (Z q)) (S q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hCand := roundSqCandidate_FP (hN.comp hz) (hT.comp hz) (hM.comp hz)
    (hK.comp pairFst_mem_FP) UnaryFn.idx (mem_FP_comp pairFst_mem_FP hS)
  have hFind := unary_firstIdx_bool (((hN.mul hN).mul hT).comp hZ)
    (g := fun q v => Test (Z q) (K q + 1)
      (roundSqCandidate (N (Z q)) (T (Z q)) (M (Z q)) (K q) (S q) v))
    (hTest hz hCand ((hK.comp pairFst_mem_FP).add (UnaryFn.const 1)))
  exact roundSqCandidate_FP (hN.comp hZ) (hT.comp hZ) (hM.comp hZ) hK hFind hS

/-- Growing the square by bounded trial queries is polynomial-time. -/
theorem roundSqRunS_FP {N T M : List Bool → ℕ} {Test : List Bool → ℕ → List Bool → Bool}
    (hN : UnaryFn N) (hT : UnaryFn T) (hM : UnaryFn M)
    (hTest : ∀ {Z S : List Bool → List Bool} {I : List Bool → ℕ},
      Z ∈ FP → S ∈ FP → UnaryFn I → (fun q => [Test (Z q) (I q) (S q)]) ∈ FP) :
    (fun q => roundSqRunS (N q) (T q) (M q) (Test q)) ∈ FP := by
  have hw := (((UnaryFn.const 2).mul hM).add (UnaryFn.const 1)).mul (hN.add hT)
  apply loopN_mem_FP (ℓ := fun q => (2 * M q + 1) * (N q + T q))
    (roundSqStep_FP hN hT hM hTest ctx₂_mem_FP
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) UnaryFn.idx)
    (hw.replicate_mem_FP false) hM hw
  · intro z i s _
    exact length_roundSet ..
  · intro z
    exact List.length_replicate

end Counting.FPNormRank
