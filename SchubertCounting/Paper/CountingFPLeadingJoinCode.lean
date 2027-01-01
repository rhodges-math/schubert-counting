module

public import SchubertCounting.Paper.CountingFPLeadingJoin
public import SchubertCounting.FPLinearAlgebra.ExtCodeOverStr

/-! # Joining bordered signed-system codes

The entries are read either from the original two bordered systems or from the equations
identifying the connecting unknowns with the second output.
-/

@[expose] public section

namespace Counting.LeadingCode

open Complexity LinearProgramming FPLinearAlgebra SkewFields SkewFP FPNormRank Matrix

/-- Read a bordered coefficient from a rectangular system code. -/
def sysReadS (F : FieldCode) (z x : List Bool) (m p q l i j : ℕ) : List Bool :=
  F.blk z x (l * ((m + p) * (m + q)) + (i * (m + q) + j))

/-- Reading a coefficient of a system code is polynomial-time. -/
theorem sysReadS_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {M P Q L I J : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hm : UnaryFn M) (hp : UnaryFn P) (hq : UnaryFn Q) (hl : UnaryFn L)
    (hi : UnaryFn I) (hj : UnaryFn J) :
    (fun z => sysReadS F (Z z) (X z) (M z) (P z) (Q z) (L z) (I z) (J z)) ∈ FP :=
  F.blk_FP hZ hX ((hl.mul ((hm.add hp).mul (hm.add hq))).add ((hi.mul (hm.add hq)).add hj))

/-- A bordered coefficient is read at its position in the given system. -/
theorem sysReadS_code {F : FieldCode} {z : List Bool} {g m p q : ℕ}
    (S : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p))
    {l i j : ℕ} (hl : l < 2 * g + 1) (hi : i < m + p) (hj : j < m + q) :
    sysReadS F z (sysCode F z S) m p q l i j = F.enc z (bordAt F z S l i j) := by
  rw [sysReadS, FieldCode.blk, blockOf_sysCode S hl (mk_lt_mul hi hj),
    (FieldCode.div_mod_pos hj).1, (FieldCode.div_mod_pos hj).2]

/-- A bordered coefficient of the product system. -/
def joinEntS (F : FieldCode) (z x y : List Bool) (m h n p q l i j : ℕ) : List Bool :=
  let N := m + (h + n)
  if i < m then
    if j < m + h then sysReadS F z x m p h l i j else F.zero z
  else if i < m + h then
    if l = 0 then
      if i = j then F.one z
      else if m + h ≤ j ∧ j < N then
        F.negC z (sysReadS F z y n h q 0 (n + (i - m)) (j - (m + h)))
      else F.zero z
    else F.zero z
  else if i < N then
    if m + h ≤ j then sysReadS F z y n h q l (i - (m + h)) (j - (m + h)) else F.zero z
  else if j < m then sysReadS F z x m p h l (m + (i - N)) j else F.zero z

/-- The code of the product system from the two given bordered system codes. -/
def joinCode (F : FieldCode) (z x y : List Bool) (g m h n p q : ℕ) : List Bool :=
  let R := m + (h + n) + p
  let C := m + (h + n) + q
  (List.range ((2 * g + 1) * (R * C))).flatMap fun v =>
    joinEntS F z x y m h n p q (v / (R * C)) (v % (R * C) / C) (v % (R * C) % C)

/-- Computing a coefficient of the product system takes polynomial time. -/
theorem joinEntS_FP {F : FieldCode} {Z X Y : List Bool → List Bool}
    {M H N P Q L I J : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hm : UnaryFn M) (hh : UnaryFn H) (hn : UnaryFn N) (hp : UnaryFn P) (hq : UnaryFn Q)
    (hl : UnaryFn L) (hi : UnaryFn I) (hj : UnaryFn J) :
    (fun z => joinEntS F (Z z) (X z) (Y z) (M z) (H z) (N z) (P z) (Q z)
      (L z) (I z) (J z)) ∈ FP := by
  have hmh := hm.add hh
  have htotal := hm.add (hh.add hn)
  have hzero := F.zero_FP' hZ
  exact FPPred.ite_mem_FP (FPPred.lt hi hm)
    (FPPred.ite_mem_FP (FPPred.lt hj hmh) (sysReadS_FP hZ hX hm hp hh hl hi hj) hzero)
    (FPPred.ite_mem_FP (FPPred.lt hi hmh)
      (FPPred.ite_mem_FP (FPPred.eq hl (UnaryFn.const 0))
        (FPPred.ite_mem_FP (FPPred.eq hi hj) (F.one_FP' hZ)
          (FPPred.ite_mem_FP ((FPPred.le hmh hj).and (FPPred.lt hj htotal))
            (F.negC_FP hZ (sysReadS_FP hZ hY hn hh hq (UnaryFn.const 0)
              (hn.add (hi.sub hm)) (hj.sub hmh))) hzero)) hzero)
      (FPPred.ite_mem_FP (FPPred.lt hi htotal)
        (FPPred.ite_mem_FP (FPPred.le hmh hj)
          (sysReadS_FP hZ hY hn hh hq hl (hi.sub hmh) (hj.sub hmh)) hzero)
        (FPPred.ite_mem_FP (FPPred.lt hj hm)
          (sysReadS_FP hZ hX hm hp hh hl (hm.add (hi.sub htotal)) hj) hzero)))

/-- Building the product system on codes takes polynomial time. -/
theorem joinCode_FP {F : FieldCode} {Z X Y : List Bool → List Bool}
    {G M H N P Q : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hg : UnaryFn G) (hm : UnaryFn M) (hh : UnaryFn H) (hn : UnaryFn N)
    (hp : UnaryFn P) (hq : UnaryFn Q) :
    (fun z => joinCode F (Z z) (X z) (Y z) (G z) (M z) (H z) (N z) (P z) (Q z)) ∈ FP := by
  have htot := hm.add (hh.add hn)
  have hc := htot.add hq
  have hw := (htot.add hp).mul hc
  have hlift := hw.comp pairFst_mem_FP
  have hcol := hc.comp pairFst_mem_FP
  have hi := UnaryFn.idx.mod hlift
  exact flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hg).add (UnaryFn.const 1)).mul hw)
    (joinEntS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
      (mem_FP_comp pairFst_mem_FP hY) (hm.comp pairFst_mem_FP) (hh.comp pairFst_mem_FP)
      (hn.comp pairFst_mem_FP) (hp.comp pairFst_mem_FP) (hq.comp pairFst_mem_FP)
      (UnaryFn.idx.div hlift) (hi.div hcol) (hi.mod hcol))

end Counting.LeadingCode
