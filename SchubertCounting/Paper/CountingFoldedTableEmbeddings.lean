module

public import SchubertCounting.Paper.CountingFoldedTowerDegrees

/-! # Consecutive embeddings of the coded field tower -/

@[expose] public section

namespace Counting.FoldedTupleShape

open FPFields FPLinearAlgebra Complexity LinearProgramming

/-- The five consecutive table embeddings, with the coordinate proofs needed for descent. -/
structure TowerEmbeddingsOver {A W B C G F : Type} [Field A] [Field W] [Field B]
    [Field C] [Field G] [Field F] [Algebra (ZMod 2) A] [Algebra (ZMod 2) W]
    [Algebra (ZMod 2) B] [Algebra (ZMod 2) C] [Algebra (ZMod 2) G] [Algebra (ZMod 2) F]
    {dA dW dB dC dG dF : ℕ}
    (a : Module.Basis (Fin dA) (ZMod 2) A) (w : Module.Basis (Fin dW) (ZMod 2) W)
    (b : Module.Basis (Fin dB) (ZMod 2) B) (c : Module.Basis (Fin dC) (ZMod 2) C)
    (g : Module.Basis (Fin dG) (ZMod 2) G) (f : Module.Basis (Fin dF) (ZMod 2) F) where
  /-- The working field contains the original field. -/
  baseWorking : CoordEmbedding a w
  /-- The initial conjugation field contains the working field. -/
  workingPreConjugate : CoordEmbedding w b
  /-- The final quadratic conjugation step. -/
  preConjugateConjugate : CoordEmbedding b c
  /-- The initial wrap field contains the conjugation field. -/
  conjugatePreWrap : CoordEmbedding c g
  /-- The final quadratic wrap step. -/
  preWrapWrap : CoordEmbedding g f
  /-- The working-field inclusion respects relative basis blocks. -/
  blocks_baseWorking : baseWorking.HasBasisBlocks
  /-- The initial conjugation inclusion respects relative basis blocks. -/
  blocks_workingPreConjugate : workingPreConjugate.HasBasisBlocks
  /-- The final quadratic conjugation inclusion respects relative basis blocks. -/
  blocks_preConjugateConjugate : preConjugateConjugate.HasBasisBlocks
  /-- The initial wrap inclusion respects relative basis blocks. -/
  blocks_conjugatePreWrap : conjugatePreWrap.HasBasisBlocks
  /-- The final quadratic wrap inclusion respects relative basis blocks. -/
  blocks_preWrapWrap : preWrapWrap.HasBasisBlocks

variable (R : FoldedTupleShape) (z : List Bool)

/-- The embeddings for the particular fields used by the fixed tuple program. -/
abbrev TowerEmbeddings (ha : R.base.Valid z) (hw : R.working.Valid z)
    (hb : R.preConjugate.Valid z) (hc : R.conjugate.Valid z)
    (hg : R.preWrap.Valid z) (hf : R.wrap.Valid z) :=
  TowerEmbeddingsOver (R.base.absoluteBasis ha) (R.working.absoluteBasis hw)
    (R.preConjugate.absoluteBasis hb) (R.conjugate.absoluteBasis hc)
    (R.preWrap.absoluteBasis hg) (R.wrap.absoluteBasis hf)

/-- The consecutive field inclusions exist for every valid original table. -/
theorem towerEmbeddings_exists (hv : R.base.Valid z) :
    ∃ (hw : R.working.Valid z) (hb : R.preConjugate.Valid z) (hc : R.conjugate.Valid z)
      (hg : R.preWrap.Valid z) (hf : R.wrap.Valid z),
          Nonempty (R.TowerEmbeddings z hv hw hb hc hg hf) := by
  let A := R.base
  let W := R.working
  let B := R.preConjugate
  let C := R.conjugate
  let G := R.preWrap
  let F := R.wrap
  have hw : W.Valid z := A.tower_valid R.workingDegree R.workingDegree_unary hv
  have hb : B.Valid z := W.tower_valid R.preConjugateDegree R.preConjugateDegree_unary hw
  have hc : C.Valid z := B.tower_valid (fun _ => 2) (UnaryFn.const 2) hb
  have hg : G.Valid z := C.tower_valid R.preWrapDegree R.preWrapDegree_unary hc
  have hf : F.Valid z := G.tower_valid (fun _ => 2) (UnaryFn.const 2) hg
  obtain ⟨e₀, he₀⟩ := A.tower_embedding R.workingDegree R.workingDegree_unary hv
  obtain ⟨e₁, he₁⟩ := W.tower_embedding R.preConjugateDegree R.preConjugateDegree_unary hw
  obtain ⟨e₂, he₂⟩ := B.tower_embedding (fun _ => 2) (UnaryFn.const 2) hb
  obtain ⟨e₃, he₃⟩ := C.tower_embedding R.preWrapDegree R.preWrapDegree_unary hc
  obtain ⟨e₄, he₄⟩ := G.tower_embedding (fun _ => 2) (UnaryFn.const 2) hg
  exact ⟨hw, hb, hc, hg, hf, ⟨⟨e₀, e₁, e₂, e₃, e₄, he₀, he₁, he₂, he₃, he₄⟩⟩⟩

end Counting.FoldedTupleShape
