module

public import SchubertCounting.Paper.CountingFPLeadingDomainCodeRankSys
public import SchubertCounting.Paper.CountingFPNormRankCode
public import SchubertCounting.FPLinearAlgebra.ExtCodeArith
public import SchubertCounting.Paper.CountingFPCanonWord

/-! # The affine column-prefix rank system on codes -/

@[expose] public section

namespace Counting.LeadingCode

open Complexity LinearProgramming FPLinearAlgebra SkewFields SkewFP FPNormRank Matrix

/-- A bordered coefficient of the affine matrix restricted to its first `k` columns. -/
def domainRankEntS (F : FieldCode) (z X : List Bool) (n k f i j : ℕ) : List Bool :=
  if i < n ∧ n ≤ j ∧ j < n + k then
    if f = 0 ∨ f % 2 = 1 then F.negC z (ryS F z X n ((f + 1) / 2) i (j - n)) else F.zero z
  else if f = 0 then
    if i < n + k ∧ i = j then F.one z
    else if n ≤ i ∧ i < n + k ∧ n + k ≤ j ∧ i - n = j - (n + k) then F.negC z (F.one z)
    else if n + k ≤ i ∧ j < n ∧ i - (n + k) = j then F.one z
    else F.zero z
  else F.zero z

/-- Write the rank system in bordered coefficient order. -/
def domainRankCodeS (F : FieldCode) (z X : List Bool) (g n k : ℕ) : List Bool :=
  let w := (n + k + n) * (n + k + k)
  (List.range ((2 * g + 1) * w)).flatMap fun a =>
    domainRankEntS F z X n k (a / w) (a % w / (n + k + k)) (a % w % (n + k + k))

private theorem domainRankEntS_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {N K L I J : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hN : UnaryFn N) (hK : UnaryFn K) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun z => domainRankEntS F (Z z) (X z) (N z) (K z) (L z) (I z) (J z)) ∈ FP := by
  have hM := hN.add hK
  have h0 := F.zero_FP' hZ
  have h1 := F.one_FP' hZ
  have hl0 := FPPred.eq hL (UnaryFn.const 0)
  have hlOdd := FPPred.eq (hL.mod (UnaryFn.const 2)) (UnaryFn.const 1)
  exact FPPred.ite_mem_FP ((FPPred.lt hI hN).and ((FPPred.le hN hJ).and (FPPred.lt hJ hM)))
    (FPPred.ite_mem_FP (hl0.or hlOdd)
      (F.negC_FP hZ (ryS_FP hZ hX hN ((hL.add (UnaryFn.const 1)).div (UnaryFn.const 2)) hI
        (hJ.sub hN))) h0)
    (FPPred.ite_mem_FP hl0 (FPPred.ite_mem_FP ((FPPred.lt hI hM).and (FPPred.eq hI hJ)) h1
      (FPPred.ite_mem_FP ((FPPred.le hN hI).and ((FPPred.lt hI hM).and
        ((FPPred.le hM hJ).and (FPPred.eq (hI.sub hN) (hJ.sub hM))))) (F.negC_FP hZ h1)
        (FPPred.ite_mem_FP ((FPPred.le hM hI).and
          ((FPPred.lt hJ hN).and (FPPred.eq (hI.sub hM) hJ))) h1 h0))) h0)

/-- Forming the rank system takes polynomial time. -/
theorem domainRankCodeS_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {G N K : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hG : UnaryFn G) (hN : UnaryFn N) (hK : UnaryFn K) :
    (fun z => domainRankCodeS F (Z z) (X z) (G z) (N z) (K z)) ∈ FP := by
  have hM := hN.add hK
  have hC := hM.add hK
  have hW := (hM.add hN).mul hC
  have ht := UnaryFn.idx.mod hW.lift
  exact flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul hW)
    (domainRankEntS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
      hN.lift hK.lift (UnaryFn.idx.div hW.lift) (ht.div hC.lift) (ht.mod hC.lift))

section Exact

variable {F : FieldCode} {z : List Bool} {g n k : ℕ}
  (B : Option (Fin g) → Matrix (Fin n) (Fin n) (F.K z)) (hk : k ≤ n)

/-- The code of the `g + 1` coefficient matrices `B`, indexed through `finSuccEquiv`. -/
def domainAffineCode : List Bool :=
  subCode F z (g + 1) n fun f => B (finSuccEquiv g f)

/-- The first `k` columns of the coefficient matrix `B f`. -/
def domainColumnPrefix (f : Option (Fin g)) : Matrix (Fin n) (Fin k) (F.K z) :=
  (B f).submatrix id (Fin.castLE hk)

private theorem domainAffineRead (f : Fin (g + 1)) (i : Fin n) (j : Fin k) :
    ryS F z (domainAffineCode B) n f i j =
      F.enc z (domainColumnPrefix B hk (finSuccEquiv g f) i j) := by
  have hj := j.isLt.trans_le hk
  rw [domainAffineCode, ryS_subCode _ f.isLt i.isLt hj, yAt, dite_eq_left ⟨f.isLt, i.isLt, hj⟩]
  rfl

private def domainRankBordEquiv (n k p : ℕ) :
    ((Fin n ⊕ Fin k) ⊕ Fin p) ≃ Fin (n + k + p) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

private def domainRankBordIdx {n k p : ℕ} (i : (Fin n ⊕ Fin k) ⊕ Fin p) : ℕ :=
  match i with
  | .inl (.inl i) => i
  | .inl (.inr i) => n + i
  | .inr i => n + k + i

private theorem domainRankBordEquiv_val {n k p : ℕ} (i : (Fin n ⊕ Fin k) ⊕ Fin p) :
    (domainRankBordEquiv n k p i : ℕ) = domainRankBordIdx i := by
  rcases i with (i | i) | i <;>
    simp [domainRankBordEquiv, domainRankBordIdx, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right]

private theorem domainRankEntS_eq_zero (i : (Fin n ⊕ Fin k) ⊕ Fin n)
    (j : (Fin n ⊕ Fin k) ⊕ Fin k) :
    domainRankEntS F z (domainAffineCode B) n k 0 (domainRankBordIdx i) (domainRankBordIdx j) =
      F.enc z (bordL (domainRankBlocks (domainColumnPrefix B hk)) 0 i j) := by
  have hRead (u : Fin n) (v : Fin k) :
      ryS F z (domainAffineCode B) n 0 u v = F.enc z (domainColumnPrefix B hk none u v) := by
    simpa using domainAffineRead B hk 0 u v
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    have hi := i.isLt <;> have hj := j.isLt <;>
    simp (disch := omega) [domainRankEntS, domainRankBordIdx, bordL, LinSystem.bord₀,
      domainRankBlocks, Matrix.one_apply, Fin.ext_iff, F.zero_eq, F.one_eq, hRead, F.negC_enc]
  all_goals
    first
    | (intros; omega)
    | (split_ifs <;> first | rfl | omega | simp only [neg_zero])

private theorem domainRankEntS_eq_letter (l : Fin g × Bool) (i : (Fin n ⊕ Fin k) ⊕ Fin n)
    (j : (Fin n ⊕ Fin k) ⊕ Fin k) :
    domainRankEntS F z (domainAffineCode B) n k (letIdx l + 1) (domainRankBordIdx i)
        (domainRankBordIdx j) =
      F.enc z ((domainRankBlocks (domainColumnPrefix B hk)).bordℓ l i j) := by
  rcases l with ⟨l, b⟩
  have hRead (u : Fin n) (v : Fin k) :
      ryS F z (domainAffineCode B) n (l.val + 1) u v =
        F.enc z (domainColumnPrefix B hk (some l) u v) := by
    simpa using domainAffineRead B hk l.succ u v
  have hIndex : (2 * l.val + 1 + 1) / 2 = l.val + 1 := by omega
  cases b <;> rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    have hi := i.isLt <;> have hj := j.isLt <;>
    simp (disch := omega) [domainRankEntS, domainRankBordIdx, LinSystem.bordℓ,
      domainRankBlocks, letIdx, hIndex, hRead, F.zero_eq, F.negC_enc]
  all_goals intros; omega

private theorem domainRankEntS_eq (l : ℕ) (hl : l < 2 * g + 1) (i : (Fin n ⊕ Fin k) ⊕ Fin n)
    (j : (Fin n ⊕ Fin k) ⊕ Fin k) :
    domainRankEntS F z (domainAffineCode B) n k l (domainRankBordIdx i) (domainRankBordIdx j) =
      F.enc z (bordL (domainRankBlocks (domainColumnPrefix B hk)) l i j) := by
  by_cases h0 : l = 0
  · subst l
    exact domainRankEntS_eq_zero B hk i j
  have hlt : l - 1 < 2 * g := by omega
  let u := letOf (l - 1) hlt
  have hu : l = letIdx u + 1 := by
    rw [CanonFP.letIdx_letOf hlt]
    omega
  rw [bordL, ite_eq_right h0, dite_eq_left hlt]
  nth_rw 1 [hu]
  exact domainRankEntS_eq_letter B hk u i j

/-- The rank-system code represents the indicated first-column restriction. -/
theorem domainRankCodeS_eq :
    domainRankCodeS F z (domainAffineCode B) g n k =
      sysCode F z (domainRankSys (domainColumnPrefix B hk)) := by
  unfold domainRankCodeS sysCode
  refine List.flatMap_congr fun a ha => ?_
  let R := n + k + n
  let C := n + k + k
  have ha' : a < (2 * g + 1) * (R * C) := List.mem_range.mp ha
  have hL : a / (R * C) < 2 * g + 1 := div_lt_of_lt_mul' ha'
  have hT : a % (R * C) < R * C := mod_lt_of_lt_mul' ha'
  have hR : a % (R * C) / C < R := div_lt_of_lt_mul' hT
  have hC : a % (R * C) % C < C := mod_lt_of_lt_mul' hT
  let i := (domainRankBordEquiv n k n).symm ⟨a % (R * C) / C, hR⟩
  let j := (domainRankBordEquiv n k k).symm ⟨a % (R * C) % C, hC⟩
  have hi : domainRankBordIdx i = a % (R * C) / C := by
    rw [← domainRankBordEquiv_val, Equiv.apply_symm_apply]
  have hj : domainRankBordIdx j = a % (R * C) % C := by
    rw [← domainRankBordEquiv_val, Equiv.apply_symm_apply]
  rw [bordAt_eq_bordL, dite_eq_left ⟨hR, hC⟩, domainRankSys, bordL_reixSys]
  change domainRankEntS F z _ n k (a / (R * C)) (a % (R * C) / C) (a % (R * C) % C) =
    F.enc z (bordL (domainRankBlocks (domainColumnPrefix B hk)) _ i j)
  rw [← hi, ← hj]
  exact domainRankEntS_eq B hk _ hL i j

end Exact

end Counting.LeadingCode
