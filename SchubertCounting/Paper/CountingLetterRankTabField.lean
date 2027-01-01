module

public import SchubertCounting.Paper.CountingFPNormRankLoop
public import SchubertCounting.Paper.CountingFPCanonOps
public import SchubertCounting.FPFields.TowerFrobenius
public import SchubertCounting.FPFields.TrialScalars

/-! # Coded working fields for last-group rank

The input field has characteristic two and an explicit multiplication table.
A tower over this field supplies enough trial scalars and a coordinate inclusion.
-/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPFields FPLinearAlgebra LinearProgramming SkewFields SkewFP

/-- Dimensions and the base field table for rank queries on represented coefficient matrices. -/
structure TabRankShape where
  /-- The dimension of the base field over the binary field. -/
  baseDim : List Bool → ℕ
  /-- The multiplication table of the base field. -/
  baseTable : List Bool → List Bool
  /-- The number of first-group generators in the coefficient systems. -/
  g : List Bool → ℕ
  /-- The number of coefficient matrices. -/
  e : List Bool → ℕ
  /-- The state size of each coefficient system. -/
  m : List Bool → ℕ
  /-- The size of the matrix pencil. -/
  n : List Bool → ℕ
  /-- The base field dimension is positive. -/
  baseDim_pos : ∀ z, 0 < baseDim z
  /-- The base dimension is polynomial-time in unary. -/
  baseDim_unary : UnaryFn baseDim
  /-- The base table is polynomial-time. -/
  baseTable_FP : baseTable ∈ FP
  /-- The generator count is polynomial-time in unary. -/
  g_unary : UnaryFn g
  /-- The coefficient count is polynomial-time in unary. -/
  e_unary : UnaryFn e
  /-- The state size is polynomial-time in unary. -/
  m_unary : UnaryFn m
  /-- The pencil size is polynomial-time in unary. -/
  n_unary : UnaryFn n

namespace TabRankShape

noncomputable section

variable (Q : TabRankShape)

/-- The characteristic used by the table routines. -/
abbrev rankPrime (_ : List Bool) : ℕ := 2

/-- The characteristic used by the table routines is prime. -/
instance rankPrime_fact (z : List Bool) : Fact (rankPrime z).Prime := ⟨Nat.prime_two⟩

/-- The base field encoded by the input multiplication table. -/
abbrev base : FieldCode :=
  robCode rankPrime Q.baseDim Q.baseTable Q.baseDim_pos (UnaryFn.const 2)
    Q.baseDim_unary Q.baseTable_FP

/-- A scalar count sufficient for rank improvement, rounding and affine specialization. -/
def trialBound (z : List Bool) : ℕ := max (normRankTrialBound (Q.n z)) ((Q.n z + 1) * (Q.n z + 1))

/-- The scalar count bound is polynomial-time in unary. -/
theorem trialBound_unary : UnaryFn Q.trialBound := by
  let h := Q.n_unary.add (UnaryFn.const 1)
  let t := Q.n_unary.mul h
  exact ((t.mul (t.add (UnaryFn.const 1))).add (UnaryFn.const 1)).max (h.mul h)

/-- A relative extension degree that supplies more than the trial bound in field elements. -/
def workDegree (z : List Bool) : ℕ := Nat.clog 2 (Q.trialBound z + 1)

/-- The working extension degree is polynomial-time in unary. -/
theorem workDegree_unary : UnaryFn Q.workDegree :=
  (UnaryFn.const 2).clog (Q.trialBound_unary.add (UnaryFn.const 1))

/-- The dimension of the working field over the binary field. -/
abbrev workDim (z : List Bool) : ℕ := max 1 (Q.workDegree z) * Q.baseDim z

/-- The working field dimension is positive. -/
theorem workDim_pos (z : List Bool) : 0 < Q.workDim z :=
  Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (Q.baseDim_pos z)

/-- The working field dimension is polynomial-time in unary. -/
theorem workDim_unary : UnaryFn Q.workDim :=
  ((UnaryFn.const 1).max Q.workDegree_unary).mul Q.baseDim_unary

/-- The multiplication table of the working extension. -/
abbrev workTable : List Bool → List Bool :=
  towerTable rankPrime Q.baseDim Q.workDegree Q.baseTable (UnaryFn.const 2)
    Q.baseDim_pos Q.baseDim_unary Q.workDegree_unary

/-- Constructing the working table is polynomial-time. -/
theorem workTable_FP : Q.workTable ∈ FP :=
  towerTable_FP rankPrime Q.baseDim Q.workDegree Q.baseTable (UnaryFn.const 2)
    Q.baseDim_pos Q.baseDim_unary Q.workDegree_unary Q.baseTable_FP

/-- The coded field used for the rank loop. -/
abbrev working : FieldCode :=
  towerField rankPrime Q.baseDim Q.workDegree Q.baseTable (UnaryFn.const 2)
    Q.baseDim_pos Q.baseDim_unary Q.workDegree_unary Q.baseTable_FP

/-- The working field is an algebra over the binary field. -/
instance workingAlgebra (z : List Bool) : Algebra (ZMod (rankPrime z)) (Q.working.K z) :=
  towerAlgebra rankPrime Q.baseDim Q.workDegree Q.baseTable (UnaryFn.const 2)
    Q.baseDim_pos Q.baseDim_unary Q.workDegree_unary Q.baseTable_FP z

/-- A valid input table gives a valid working table. -/
theorem workTable_valid (z : List Bool)
    (hv : ValidTab (rankPrime z) (Q.baseDim z) (Q.baseTable z)) :
    ValidTab (rankPrime z) (Q.workDim z) (Q.workTable z) :=
  towerTable_valid rankPrime Q.baseDim Q.workDegree Q.baseTable (UnaryFn.const 2)
    Q.baseDim_pos Q.baseDim_unary Q.workDegree_unary z hv

/-- The working tower has a relative basis and its scalar inclusion is coordinate padding. -/
theorem working_model (z : List Bool) (hv : ValidTab (rankPrime z) (Q.baseDim z) (Q.baseTable z)) :
    ∃ alg : Algebra (Q.base.K z) (Q.working.K z),
      letI := alg
      Nonempty (Module.Basis (Fin (max 1 (Q.workDegree z))) (Q.base.K z) (Q.working.K z)) ∧
      ∀ a, liftCoords (rankPrime z) (Q.baseDim z) (Q.workDim z) (Q.base.enc z a) =
        Q.working.enc z (algebraMap (Q.base.K z) (Q.working.K z) a) := by
  obtain ⟨_, e, σ, b, hb, hs, hf, he, hd⟩ :=
    towerExtension_with_basis rankPrime Q.baseDim Q.workDegree Q.baseTable (UnaryFn.const 2)
      Q.baseDim_pos Q.baseDim_unary Q.workDegree_unary Q.baseTable_FP z hv
  exact ⟨e.hom.toRingHom.toAlgebra, ⟨b⟩, he⟩

/-- The field has room for every requested trial index. -/
theorem trialBound_lt_pow (z : List Bool) : Q.trialBound z < 2 ^ Q.workDim z := by
  have hd : Q.workDegree z ≤ Q.workDim z :=
    (le_max_right 1 _).trans (Nat.le_mul_of_pos_right _ (Q.baseDim_pos z))
  exact (Nat.lt_succ_self _).trans_le
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) hd))

/-- The trial scalar of the coded working field. -/
def trial (z : List Bool) (hv : ValidTab (rankPrime z) (Q.baseDim z) (Q.baseTable z)) (i : ℕ) :
    Q.working.K z :=
  trialElt
      (robBasis (P := rankPrime) (Nn := Q.workDim) (T := Q.workTable) (Q.workTable_valid z hv)) i

/-- The binary digit code is the encoding of the corresponding trial scalar. -/
theorem trial_enc (z : List Bool)
    (hv : ValidTab (rankPrime z) (Q.baseDim z) (Q.baseTable z)) (i : ℕ) :
    trialS (rankPrime z) (Q.workDim z) i = Q.working.enc z (Q.trial z hv i) := by
  let b := robBasis (P := rankPrime) (Nn := Q.workDim) (T := Q.workTable) (Q.workTable_valid z hv)
  change trialS (rankPrime z) (Q.workDim z) i =
    robEnc rankPrime Q.workDim Q.workTable z (trialElt b i)
  exact (trialS_enc b i).trans (robEnc_of_valid (Q.workTable_valid z hv) (trialElt b i)).symm

/-- The requested trial scalars are distinct. -/
theorem trial_inj (z : List Bool) (hv : ValidTab (rankPrime z) (Q.baseDim z) (Q.baseTable z))
    {i j : ℕ} (hi : i ≤ Q.trialBound z) (hj : j ≤ Q.trialBound z)
    (he : Q.trial z hv i = Q.trial z hv j) : i = j := by
  let b : Module.Basis (Fin (Q.workDim z)) (ZMod (rankPrime z)) (Q.working.K z) :=
    robBasis (Q.workTable_valid z hv)
  exact trialElt_inj b (hi.trans_lt (Q.trialBound_lt_pow z))
      (hj.trans_lt (Q.trialBound_lt_pow z)) he

/-- Fixed-width concatenated codes of the trial scalars. -/
def trialsS (z : List Bool) : List Bool :=
  (List.range (Q.trialBound z + 1)).flatMap fun i => trialS (rankPrime z) (Q.workDim z) i

/-- Building the trial list is polynomial-time. -/
theorem trialsS_FP : Q.trialsS ∈ FP :=
  flatMap_range_mem_FP' (Q.trialBound_unary.add (UnaryFn.const 1))
    (trialS_FP (UnaryFn.const 2) Q.workDim_unary.lift UnaryFn.index)

/-- The trial list encodes the indexed trial scalars. -/
theorem trialsS_eq (z : List Bool) (hv : ValidTab (rankPrime z) (Q.baseDim z) (Q.baseTable z)) :
    Q.trialsS z = trialsCode Q.working z (fun i : Fin (Q.trialBound z + 1) => Q.trial z hv i) := by
  unfold trialsS trialsCode
  refine List.flatMap_congr fun i hi => ?_
  rw [dite_eq_left (List.mem_range.mp hi)]
  exact Q.trial_enc z hv i

end

end TabRankShape

end Counting.FPNormRank
