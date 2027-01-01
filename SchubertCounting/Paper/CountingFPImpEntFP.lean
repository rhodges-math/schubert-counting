module

public import SchubertCounting.Paper.CountingFPImpEnt
public import SchubertCounting.Paper.CountingFPNormRank

/-!
# The chain rank query in polynomial time

A chain substitution is assembled entry by entry. The rank algorithm for systems affine in the
signed letters computes the rank of its chain matrix.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra Complexity LinearProgramming SkewFP CanonFP

variable (F : FieldCode)

/-- Constructing one entry of a chain substitution is polynomial-time. -/
theorem chainEntryS_FP {Z Ys Rows Tags : List Bool → List Bool}
    {E H N Fn P Q : List Bool → ℕ} {Rd : List Bool → Bool}
    (hZ : Z ∈ FP) (hYs : Ys ∈ FP) (hRows : Rows ∈ FP) (hTags : Tags ∈ FP)
    (hE : UnaryFn E) (hH : UnaryFn H) (hN : UnaryFn N)
    (hF : UnaryFn Fn) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hRd : FPPred fun q => Rd q = true) :
    (fun q => chainEntryS F (Z q) (Ys q) (Rows q) (Tags q) (E q) (H q) (N q) (Rd q)
      (Fn q) (P q) (Q q)) ∈ FP := by
  have hzero := UnaryFn.const 0
  have hone := UnaryFn.const 1
  have hg := hE.mul (hH.mul hH)
  have hr := hP.div hH
  have hc := hQ.div hH
  have hj := (hc.sub hone).div hN
  have hb := (hc.sub hone).mod hN
  have hi := (hr.sub hone).div hN
  have ha := (hr.sub hone).mod hN
  have hw := wordAt_FP hg hN hRows hj
  have hlen := wlenS_unary hg hN hw
  have htag := slotS_unary hg hTags hj
  have hentry := ryS_FP (F := F) hZ hYs hH hF (hP.mod hH) (hQ.mod hH)
  have hdigit : UnaryFn fun q => dirDigit (H q) (Fn q) (P q % H q) (Q q % H q) :=
    ((UnaryFn.const 2).mul ((hF.mul (hH.mul hH)).add (((hP.mod hH).mul hH).add (hQ.mod hH)))).add
      hone
  have h0 := F.zero_FP' hZ
  have h1 := F.one_FP' hZ
  unfold chainEntryS
  exact FPPred.ite_mem_FP (FPPred.eq hc hzero) h0
    (FPPred.ite_mem_FP (FPPred.eq hr hzero)
      (FPPred.ite_mem_FP (hRd.and (FPPred.eq hb hlen))
        (FPPred.ite_mem_FP (FPPred.eq htag hzero) hentry
          (FPPred.ite_mem_FP (FPPred.eq htag hdigit) h1 h0)) h0)
      (FPPred.ite_mem_FP ((FPPred.eq hi hj).and (FPPred.le ha hlen))
        (FPPred.ite_mem_FP (FPPred.eq hb ha) hentry
          (FPPred.ite_mem_FP ((FPPred.eq (hb.add hone) ha).and
            (FPPred.eq (slotS_unary hg hw hb) hdigit)) (F.negC_FP hZ h1) h0)) h0))

/-- Constructing the chain substitution from its words and reading maps is polynomial-time. -/
theorem chainSubCode_FP {Z Ys Rows Tags : List Bool → List Bool}
    {E H N R : List Bool → ℕ} {Rd : List Bool → Bool}
    (hZ : Z ∈ FP) (hYs : Ys ∈ FP) (hRows : Rows ∈ FP) (hTags : Tags ∈ FP)
    (hE : UnaryFn E) (hH : UnaryFn H) (hN : UnaryFn N) (hR : UnaryFn R)
    (hRd : FPPred fun q => Rd q = true) :
    (fun q => chainSubCode F (Z q) (Ys q) (Rows q) (Tags q)
      (E q) (H q) (N q) (R q) (Rd q)) ∈ FP := by
  have hs := ((hR.mul hN).add (UnaryFn.const 1)).mul hH
  have hs' := hs.comp pairFst_mem_FP
  have hk := UnaryFn.idx
  have hf := hk.div (hs'.mul hs')
  have hp := (hk.mod (hs'.mul hs')).div hs'
  have hq := (hk.mod (hs'.mul hs')).mod hs'
  unfold chainSubCode
  exact flatMap_range_mem_FP' (hE.mul (hs.mul hs)) (chainEntryS_FP F
    (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hYs)
    (mem_FP_comp pairFst_mem_FP hRows) (mem_FP_comp pairFst_mem_FP hTags)
    (hE.comp pairFst_mem_FP) (hH.comp pairFst_mem_FP) (hN.comp pairFst_mem_FP) hf hp hq
    (hRd.comp pairFst_mem_FP))

variable {F} {G D : List Bool → ℕ}

/-- The rank of a chain matrix, computed on codes. -/
def chainRkS (O : CanonOps F G D (fun _ _ => 0)) (z s ys rows tags : List Bool) (e m n h N r : ℕ)
    (rd : Bool) : ℕ :=
  normRankS O z s e m n ((r * N + 1) * h) (chainSubCode F z ys rows tags e h N r rd)

/-- A chain rank query on codes is polynomial-time, given polynomial-time canonical arithmetic. -/
theorem chainRkS_unary (O : CanonOps F G D (fun _ _ => 0)) (hG : UnaryFn G) (hD : UnaryFn D)
    {Z Sg Ys Rows Tags : List Bool → List Bool} {E M N H S R : List Bool → ℕ}
    {Rd : List Bool → Bool}
    (hZ : Z ∈ FP) (hSg : Sg ∈ FP) (hYs : Ys ∈ FP) (hRows : Rows ∈ FP) (hTags : Tags ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H)
    (hS : UnaryFn S) (hR : UnaryFn R) (hRd : FPPred fun q => Rd q = true) :
    UnaryFn fun q =>
      chainRkS O (Z q) (Sg q) (Ys q) (Rows q) (Tags q) (E q) (M q) (N q) (H q) (S q) (R q) (Rd q) :=
  normRankS_unary O hG hD hZ hSg (chainSubCode_FP F hZ hYs hRows hTags hE hH hS hR hRd)
    hE hM hN (((hR.mul hS).add (UnaryFn.const 1)).mul hH)

/-- **The code query computes the chain rank** when the width covers the system. -/
theorem chainRkS_eq (O : CanonOps F G D (fun _ _ => 0)) (z : List Bool) {e m n h N : ℕ}
    (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
    (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
    (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
    (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z)))
    (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
    (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))
    (Ls : List (List (Direction e h) × Option (Direction e h))) (hLs : Ls.length ≤ N)
    (hN : ∀ i : Fin Ls.length, (Ls.get i).1.length ≤ N)
    (hD : let H := (Ls.length * N + 1) * h; widthD (G z) (e * (m * H) + n * H) ≤ D z)
    (rd : Bool) :
    chainRkS O z (sysListCode F z (G z) m n sys) (subCode F z e h Y) (chainRowsCode N Ls)
      (chainTagsCode N Ls) e m n h N Ls.length rd =
      chainsRank (tensMat C Y) (dirMat C) N Ls rd := by
  rw [chainRkS, chainSubCode_eq F z Y Ls hLs hN, normRankS_eq O z sys Qi h₁ h₂ C hC _ hD,
    chainsRank, progMat_eq_tensMat, rightRank_submatrix_equiv]

end FPNormRank

end Counting
