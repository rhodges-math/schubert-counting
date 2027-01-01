module

public import SchubertCounting.Paper.CountingProbePairCodeProbe
public import SchubertCounting.Paper.CountingUniSquare2Code

/-!
# The tuples and sizes of the proof of Theorem 6.12 (8.27)

From the input (the field table `B`, the numbers `m_F = G z`, `m_G = R z` of letters and the size
bound `s = N z`, all in unary):

* `shapeX`: Construction 7.36 with `m_F` letters and size bound `s`, the tuple `T_X` of size
  `h_X`; `sizeP = (m_F + 2) h_X` is the size `p` of the probe tuple `S_X` (Construction 8.12);
* `probePairBudget`: `b = p s`;
* `shapeY`: Construction 7.36 with `m_G` letters and size bound `2 p s`, the tuple `T_Y` of size
  `h_Y`; `sizeQ = (m_G + 2) h_Y`;
* `probePairH0`: `h_0 = h_X h_Y` of (8.27);
* `codeSX`, `codeSY`: the codes of the probe tuples `S_X`, `S_Y` at the basis index `0`;
* `probePairWidth`: the width `W + 10 b + 4` of the words storing the orders.

All of them are computed in polynomial time (`*_unary`, `*_FP`), and on every valid input the
codes encode the probe tuples of data of Construction 7.36 (`codeSX_spec`, `codeSY_spec`).
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming

noncomputable section

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- **Construction 7.36 for the first list**: `m_F` letters, size bound `s`. -/
def shapeX : FoldedTupleShape where
  base := B
  sizeBound := N
  active := G
  sizeBound_unary := hN
  active_unary := hG

/-- The size `p = (m_F + 2) h_X` of the probe tuple `S_X`. -/
def sizeP (z : List Bool) : ℕ := (G z + 2) * (shapeX B hG hN).tupleSize z

/-- `p` is a unary polynomial-time number. -/
theorem sizeP_unary : UnaryFn (sizeP B hG hN) :=
  (hG.add (UnaryFn.const 2)).mul (shapeX B hG hN).tupleSize_unary

/-- **The bound `b = p s`** of (8.27). -/
def probePairBudget (z : List Bool) : ℕ := sizeP B hG hN z * N z

/-- `b` is a unary polynomial-time number. -/
theorem probePairBudget_unary : UnaryFn (probePairBudget B hG hN) :=
  (sizeP_unary B hG hN).mul hN

/-- **Construction 7.36 for the second list**: `m_G` letters, size bound `2 p s`. -/
def shapeY : FoldedTupleShape where
  base := B
  sizeBound := fun z => 2 * probePairBudget B hG hN z
  active := R
  sizeBound_unary := (UnaryFn.const 2).mul (probePairBudget_unary B hG hN)
  active_unary := hR

/-- The size `q = (m_G + 2) h_Y` of the probe tuple `S_Y`. -/
def sizeQ (z : List Bool) : ℕ := (R z + 2) * (shapeY B hG hR hN).tupleSize z

/-- `q` is a unary polynomial-time number. -/
theorem sizeQ_unary : UnaryFn (sizeQ B hG hR hN) :=
  (hR.add (UnaryFn.const 2)).mul (shapeY B hG hR hN).tupleSize_unary

/-- **The size `h_0 = h_X h_Y`** of (8.27). -/
def probePairH0 (z : List Bool) : ℕ :=
  (shapeX B hG hN).tupleSize z * (shapeY B hG hR hN).tupleSize z

/-- `h_0` is a unary polynomial-time number. -/
theorem probePairH0_unary : UnaryFn (probePairH0 B hG hR hN) :=
  (shapeX B hG hN).tupleSize_unary.mul (shapeY B hG hR hN).tupleSize_unary

/-- **The code of `S_X`**: the probe tuple of `T_X` at the basis index `0`. -/
def codeSX (z : List Bool) : List Bool :=
  probeCodeS B.code z ((shapeX B hG hN).tupleCode z) (G z) ((shapeX B hG hN).tupleSize z) 0

/-- **The code of `S_Y`**: the probe tuple of `T_Y` at the basis index `0`. -/
def codeSY (z : List Bool) : List Bool :=
  probeCodeS B.code z ((shapeY B hG hR hN).tupleCode z) (R z)
    ((shapeY B hG hR hN).tupleSize z) 0

/-- `S_X` is computed in polynomial time. -/
theorem codeSX_FP : codeSX B hG hN ∈ FP :=
  probeCodeS_FP id_mem_FP (shapeX B hG hN).tupleCode_FP hG (shapeX B hG hN).tupleSize_unary
    (UnaryFn.const 0)

/-- `S_Y` is computed in polynomial time. -/
theorem codeSY_FP : codeSY B hG hR hN ∈ FP :=
  probeCodeS_FP id_mem_FP (shapeY B hG hR hN).tupleCode_FP hR
    (shapeY B hG hR hN).tupleSize_unary (UnaryFn.const 0)

/-- **The width of the order words**: `U = W + 10 b + 4`. -/
def probePairWidth (z : List Bool) (W : ℕ) : ℕ := W + 10 * probePairBudget B hG hN z + 4

/-- The tuple of a datum of Construction 7.36 has positive size. -/
theorem UniSquareData.size_pos' {K F L M : Type} [Field K] [Field F] [Field L] [Field M]
    [Fintype K] [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M] {s l : ℕ}
    (D : UniSquareData K F L M s l) : 0 < D.size :=
  Nat.mul_pos (Nat.succ_pos _) (Fin.pos_iff_nonempty.mpr D.basis.index_nonempty)

/-- **The code of `S_X` on a valid input** (Lemma 7.37 and Construction 8.12): there is a datum
`UX` of Construction 7.36 with `m_F` letters and size bound `s`, of size `h_X`, such that
`codeSX` encodes the probe tuple of `UX.tuple` at the basis index `0`. -/
theorem codeSX_spec (z : List Bool) (hv : B.Valid z) (hs : 0 < N z) :
    ∃ (_ : Fintype (B.code.K z)) (F₁ L₁ M₁ : Type) (_ : Field F₁) (_ : Field L₁)
      (_ : Field M₁) (_ : Fintype F₁) (_ : Finite L₁) (_ : Finite M₁)
      (_ : Algebra (B.code.K z) F₁) (_ : Algebra F₁ L₁) (_ : Algebra F₁ M₁)
      (_ : Algebra L₁ M₁) (_ : Algebra (B.code.K z) M₁) (_ : IsScalarTower F₁ L₁ M₁)
      (_ : IsScalarTower (B.code.K z) F₁ M₁)
      (UX : UniSquareData (B.code.K z) F₁ L₁ M₁ (N z) (G z)) (hpos : 0 < UX.size),
      UX.size = (shapeX B hG hN).tupleSize z ∧
        codeSX B hG hN z = FPNormRank.subCode B.code z (G z) ((G z + 2) * UX.size)
          (BitStep.probeTuple UX.tuple ⟨0, hpos⟩) := by
  obtain ⟨i1, F₁, L₁, M₁, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, D, hD, hc⟩ :=
    ((shapeX B hG hN).universal_square_complexity.2.2 z hv hs).2
  refine ⟨i1, F₁, L₁, M₁, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, D,
    UniSquareData.size_pos' D, hD, ?_⟩
  unfold codeSX
  rw [← hD]
  change probeCodeS B.code z ((shapeX B hG hN).tupleCode z) (G z) D.size
    (⟨0, UniSquareData.size_pos' D⟩ : Fin D.size).val = _
  rw [hc]
  exact probeCodeS_subCode D.tuple _

/-- **The code of `S_Y` on a valid input**: for every `n` equal to `2 b` (in the form needed by
the size bound of the datum, e.g. `2 * budget UX`), there is a datum `UY` of Construction 7.36
with `m_G` letters and size bound `n`, of size `h_Y`, such that `codeSY` encodes the probe tuple
of `UY.tuple` at the basis index `0`. -/
theorem codeSY_spec (z : List Bool) (hv : B.Valid z) (n : ℕ)
    (hn : 2 * probePairBudget B hG hN z = n) (hs : 0 < n) :
    ∃ (_ : Fintype (B.code.K z)) (F₁ L₁ M₁ : Type) (_ : Field F₁) (_ : Field L₁)
      (_ : Field M₁) (_ : Fintype F₁) (_ : Finite L₁) (_ : Finite M₁)
      (_ : Algebra (B.code.K z) F₁) (_ : Algebra F₁ L₁) (_ : Algebra F₁ M₁)
      (_ : Algebra L₁ M₁) (_ : Algebra (B.code.K z) M₁) (_ : IsScalarTower F₁ L₁ M₁)
      (_ : IsScalarTower (B.code.K z) F₁ M₁)
      (UY : UniSquareData (B.code.K z) F₁ L₁ M₁ n (R z)) (hpos : 0 < UY.size),
      UY.size = (shapeY B hG hR hN).tupleSize z ∧
        codeSY B hG hR hN z = FPNormRank.subCode B.code z (R z) ((R z + 2) * UY.size)
          (BitStep.probeTuple UY.tuple ⟨0, hpos⟩) := by
  subst hn
  obtain ⟨i1, F₁, L₁, M₁, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, D, hD, hc⟩ :=
    ((shapeY B hG hR hN).universal_square_complexity.2.2 z hv hs).2
  refine ⟨i1, F₁, L₁, M₁, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, D,
    UniSquareData.size_pos' D, hD, ?_⟩
  unfold codeSY
  rw [← hD]
  change probeCodeS B.code z ((shapeY B hG hR hN).tupleCode z) (R z) D.size
    (⟨0, UniSquareData.size_pos' D⟩ : Fin D.size).val = _
  rw [hc]
  exact probeCodeS_subCode D.tuple _

end

end Counting.ProbePair
