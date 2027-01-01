module

public import SchubertCounting.Paper.CountingFPNormRankBord
public import SchubertCounting.FPLinearAlgebra.ExtCodeArith

/-!
# Coding the kernel projector system

Copy the original square and the selected input and output entries. The identity states
give the original input to the correction equations and to the output.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open Complexity FPLinearAlgebra LinearProgramming SkewFP

/-- The location of an entry of the projector's bordered system. -/
def kernelBorderAt {A : Type*} (old : ℕ → ℕ → A) (zero one negOne : A)
    (R S : ℕ → ℕ) (m q r l i j : ℕ) : A :=
  let t := m + r
  let k := t + q
  if i < m then
    if j < m then old i j
    else if j < t then old i (m + S (j - m))
    else if j < k then old i (m + (j - t))
    else zero
  else if i < t then
    if j < m then old (m + R (i - m)) j else zero
  else if i < k then
    if j < t then zero
    else if j < k then if l = 0 ∧ i = j then one else zero
    else if l = 0 ∧ i - t = j - k then negOne else zero
  else if j < m then zero
  else if j < t then if l = 0 ∧ i - k = S (j - m) then one else zero
  else if j < k then if l = 0 ∧ i - k = j - t then one else zero
  else zero

/-- Read one block of a rectangular bordered-system code. -/
def kernelOldAtS (F : FieldCode) (z σ : List Bool) (m p q l i j : ℕ) : List Bool :=
  blockOf (F.w z) σ (l * ((m + p) * (m + q)) + (i * (m + q) + j))

/-- One coded coefficient of the kernel projector system. -/
def kernelLinAtS (F : FieldCode) (z σ : List Bool) (R S : ℕ → ℕ) (m p q r l i j : ℕ) :
    List Bool :=
  kernelBorderAt (kernelOldAtS F z σ m p q l) (F.zero z) (F.one z) (F.negC z (F.one z))
    R S m q r l i j

/-- Write the bordered code of the kernel projector system. -/
def kernelLinS (F : FieldCode) (z σ : List Bool) (R S : ℕ → ℕ) (g m p q r : ℕ) : List Bool :=
  let c := m + r + q + q
  let area := c * c
  (List.range ((2 * g + 1) * area)).flatMap fun v =>
    kernelLinAtS F z σ R S m p q r (v / area) (v % area / c) (v % area % c)

private theorem kernelOldAtS_FP (F : FieldCode) {Z X : List Bool → List Bool}
    {M P Q L I J : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q) (hL : UnaryFn L)
    (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun x => kernelOldAtS F (Z x) (X x) (M x) (P x) (Q x) (L x) (I x) (J x)) ∈ FP :=
  let hc := hM.add hQ
  blockOf_mem_FP (F.w_unary.comp hZ) hX ((hL.mul ((hM.add hP).mul hc)).add ((hI.mul hc).add hJ))

private theorem kernelLinAtS_FP (F : FieldCode) {Z X : List Bool → List Bool}
    {M P Q T L I J : List Bool → ℕ} {R S : List Bool → ℕ → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hT : UnaryFn T) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hR : UnaryFn fun x => R (pairFst x) (pairSnd x).length)
    (hS : UnaryFn fun x => S (pairFst x) (pairSnd x).length) :
    (fun x => kernelLinAtS F (Z x) (X x) (R x) (S x) (M x) (P x) (Q x) (T x)
      (L x) (I x) (J x)) ∈ FP := by
  have ht := hM.add hT
  have hk := ht.add hQ
  have hRow : UnaryFn fun x => R x (I x - M x) :=
    (hR.comp (mem_FP_pair id_mem_FP ((hI.sub hM).replicate_mem_FP true))).of_eq fun x => by simp
  have hCol : UnaryFn fun x => S x (J x - M x) :=
    (hS.comp (mem_FP_pair id_mem_FP ((hJ.sub hM).replicate_mem_FP true))).of_eq fun x => by simp
  have h0 := F.zero_FP' hZ
  have h1 := F.one_FP' hZ
  have hm1 := F.negC_FP hZ h1
  have hl := FPPred.eq hL (UnaryFn.const 0)
  have hji := FPPred.eq hI hJ
  have hIt := hI.sub ht
  have hIk := hI.sub hk
  have hJt := hJ.sub ht
  have hJk := hJ.sub hk
  have old {A B : List Bool → ℕ} (ha : UnaryFn A) (hb : UnaryFn B) :=
    kernelOldAtS_FP F hZ hX hM hP hQ hL ha hb
  exact FPPred.ite_mem_FP (FPPred.lt hI hM)
    (FPPred.ite_mem_FP (FPPred.lt hJ hM) (old hI hJ)
      (FPPred.ite_mem_FP (FPPred.lt hJ ht) (old hI (hM.add hCol))
        (FPPred.ite_mem_FP (FPPred.lt hJ hk) (old hI (hM.add hJt)) h0)))
    (FPPred.ite_mem_FP (FPPred.lt hI ht)
      (FPPred.ite_mem_FP (FPPred.lt hJ hM) (old (hM.add hRow) hJ) h0)
      (FPPred.ite_mem_FP (FPPred.lt hI hk)
        (FPPred.ite_mem_FP (FPPred.lt hJ ht) h0
          (FPPred.ite_mem_FP (FPPred.lt hJ hk) (FPPred.ite_mem_FP (hl.and hji) h1 h0)
            (FPPred.ite_mem_FP (hl.and (FPPred.eq hIt hJk)) hm1 h0)))
        (FPPred.ite_mem_FP (FPPred.lt hJ hM) h0
          (FPPred.ite_mem_FP (FPPred.lt hJ ht)
            (FPPred.ite_mem_FP (hl.and (FPPred.eq hIk hCol)) h1 h0)
            (FPPred.ite_mem_FP (FPPred.lt hJ hk)
              (FPPred.ite_mem_FP (hl.and (FPPred.eq hIk hJt)) h1 h0) h0)))))

/-- Writing the kernel system is polynomial-time from the code and the two pivot index maps. -/
theorem kernelLinS_FP (F : FieldCode) {Z X : List Bool → List Bool}
    {G M P Q T : List Bool → ℕ} {R S : List Bool → ℕ → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G) (hM : UnaryFn M) (hP : UnaryFn P)
    (hQ : UnaryFn Q) (hT : UnaryFn T)
    (hR : UnaryFn fun x => R (pairFst x) (pairSnd x).length)
    (hS : UnaryFn fun x => S (pairFst x) (pairSnd x).length) :
    (fun x => kernelLinS F (Z x) (X x) (R x) (S x) (G x) (M x) (P x) (Q x) (T x)) ∈ FP := by
  have hc := ((hM.add hT).add hQ).add hQ
  have ha := hc.mul hc
  have hn := (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul ha
  have hv := UnaryFn.index.mod ha.lift
  have hi : (fun x => pair (pairFst (pairFst x)) (pairSnd x)) ∈ FP :=
    mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP
  have hR' : UnaryFn fun x => R (pairFst (pairFst x)) (pairSnd x).length :=
    (hR.comp hi).of_eq fun x => by simp
  have hS' : UnaryFn fun x => S (pairFst (pairFst x)) (pairSnd x).length :=
    (hS.comp hi).of_eq fun x => by simp
  exact flatMap_range_mem_FP' hn (kernelLinAtS_FP F (mem_FP_comp pairFst_mem_FP hZ)
    (mem_FP_comp pairFst_mem_FP hX) hM.lift hP.lift hQ.lift hT.lift (UnaryFn.index.div ha.lift)
    (hv.div hc.lift) (hv.mod hc.lift) hR' hS')

end FPNormRank

end Counting

