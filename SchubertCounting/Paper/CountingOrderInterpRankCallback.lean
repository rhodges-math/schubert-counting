module

public import SchubertCounting.Paper.CountingOrderInterpRankValue
public import SchubertCounting.Paper.CountingOrderInterpKernelCode

/-! # A polynomial-time two-group rank callback for packed affine systems -/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPFields FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP

/-- The coded rank request with base input `z`, system code `σ`, `m` states, `p` rows and
`q` columns. -/
def sampleRankRequest (z σ : List Bool) (m p q : ℕ) : List Bool :=
  pair (pair z σ) (pair (List.replicate m true)
    (pair (List.replicate p true) (List.replicate q true)))

/-- The base input of a rank request. -/
def sampleRankRequestBase (w : List Bool) : List Bool := pairFst (pairFst w)
/-- The system code of a rank request. -/
def sampleRankRequestCode (w : List Bool) : List Bool := pairSnd (pairFst w)
/-- The number of states of a rank request. -/
def sampleRankRequestStates (w : List Bool) : ℕ := (pairFst (pairSnd w)).length
/-- The number of rows of a rank request. -/
def sampleRankRequestRows (w : List Bool) : ℕ := (pairFst (pairSnd (pairSnd w))).length
/-- The number of columns of a rank request. -/
def sampleRankRequestCols (w : List Bool) : ℕ := (pairSnd (pairSnd (pairSnd w))).length

/-- Reading the base input of a rank request is polynomial-time. -/
theorem sampleRankRequestBase_FP : sampleRankRequestBase ∈ FP :=
  mem_FP_comp pairFst_mem_FP pairFst_mem_FP

private theorem sampleRankRequestCode_FP : sampleRankRequestCode ∈ FP :=
  mem_FP_comp pairFst_mem_FP pairSnd_mem_FP

/-- The number of states of a rank request is polynomial-time in unary. -/
theorem sampleRankRequestStates_unary : UnaryFn sampleRankRequestStates :=
  UnaryFn.length (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)

/-- The number of rows of a rank request is polynomial-time in unary. -/
theorem sampleRankRequestRows_unary : UnaryFn sampleRankRequestRows :=
  UnaryFn.length (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairFst_mem_FP)

/-- The number of columns of a rank request is polynomial-time in unary. -/
theorem sampleRankRequestCols_unary : UnaryFn sampleRankRequestCols :=
  UnaryFn.length (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP)

private theorem sampleRankRequest_FP {Z X : List Bool → List Bool} {M P Q : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q) :
    (fun w => sampleRankRequest (Z w) (X w) (M w) (P w) (Q w)) ∈ FP :=
  mem_FP_pair (mem_FP_pair hZ hX) (mem_FP_pair (hM.replicate_mem_FP true)
    (mem_FP_pair (hP.replicate_mem_FP true) (hQ.replicate_mem_FP true)))

variable {D G H : List Bool → ℕ} {T : List Bool → List Bool}
  (hDpos : ∀ z, 0 < D z) (hD : UnaryFn D) (hT : T ∈ FP)
  (hG : UnaryFn G) (hH : UnaryFn H)

local notation "hPos" => (fun w => hDpos (sampleRankRequestBase w))
local notation "hDim" => UnaryFn.comp hD sampleRankRequestBase_FP
local notation "hTable" => mem_FP_comp sampleRankRequestBase_FP hT
local notation "hFirst" => UnaryFn.comp hG sampleRankRequestBase_FP
local notation "hSecond" => UnaryFn.comp hH sampleRankRequestBase_FP

/-- The rank callback used for selecting pivots of a scalar or matrix affine system. -/
noncomputable def samplePackedRankCallback (z σ : List Bool) (m p q : ℕ) : ℕ :=
  samplePackedRankS hPos hDim hTable hFirst hSecond sampleRankRequestStates_unary
    sampleRankRequestRows_unary sampleRankRequestCols_unary sampleRankRequestCode
    (sampleRankRequest z σ m p q)

/-- The packed two-group rank routine supplies the projector constructor's FP interface. -/
theorem samplePackedRankCallback_FP :
    SampleAffineRankFP (samplePackedRankCallback hDpos hD hT hG hH) := by
  intro Z X M P Q hZ hX hM hP hQ
  exact (samplePackedRankS_unary hPos hDim hTable hFirst hSecond sampleRankRequestStates_unary
    sampleRankRequestRows_unary sampleRankRequestCols_unary sampleRankRequestCode_FP).comp
      (sampleRankRequest_FP hZ hX hM hP hQ)


local notation "F" => robCode TabRankShape.rankPrime D T hDpos (UnaryFn.const 2) hD hT

/-- For a full state matrix the callback returns the exact right rank of the represented output. -/
theorem samplePackedRankCallback_eq (z : List Bool) {m p q : ℕ}
    (hv : ValidTab (TabRankShape.rankPrime z) (D z) (T z))
    (sys : LinSystem ((F).K z) (Fin (G z + H z)) (Fin m) (Fin q) (Fin p))
    {Qi : Matrix (Fin m) (Fin m) (TwoGroupField ((F).K z) (Fin (G z)) (Fin (H z)))}
    (h₁ : samplePositiveSquare sys * Qi = 1) (h₂ : Qi * samplePositiveSquare sys = 1) :
    samplePackedRankCallback hDpos hD hT hG hH z (sysCode F z sys) m p q =
      rightRank (sys.C.map TwoGroupField.const * Qi * sys.B.map TwoGroupField.const) := by
  unfold samplePackedRankCallback
  generalize hRequest : sampleRankRequest z (sysCode F z sys) m p q = w
  have hBase : sampleRankRequestBase w = z := by
    rw [← hRequest]
    simp [sampleRankRequestBase, sampleRankRequest]
  have hCode : sampleRankRequestCode w = sysCode F z sys := by
    rw [← hRequest]
    simp [sampleRankRequestCode, sampleRankRequest]
  have hStates : sampleRankRequestStates w = m := by
    rw [← hRequest]
    simp [sampleRankRequestStates, sampleRankRequest]
  have hRows : sampleRankRequestRows w = p := by
    rw [← hRequest]
    simp [sampleRankRequestRows, sampleRankRequest]
  have hCols : sampleRankRequestCols w = q := by
    rw [← hRequest]
    simp [sampleRankRequestCols, sampleRankRequest]
  clear hRequest
  subst z
  subst m
  subst p
  subst q
  have he := samplePackedRankS_eq hPos hDim hTable hFirst hSecond sampleRankRequestStates_unary
    sampleRankRequestRows_unary sampleRankRequestCols_unary sampleRankRequestCode w hv sys hCode
  rw [he]
  change rightRank (evalDivisionPencil TwoGroupField.const
    (sampleRankPositivePencil (z := sampleRankRequestBase w) F sys) TwoGroupField.letter) -
      sampleRankRequestStates w = _
  rw [sampleRankPositivePencil_rank sys h₁ h₂]
  omega

end Counting.FPNormRank
