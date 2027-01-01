module

public import SchubertCounting.Paper.CountingFoldedOrder
public import SchubertCounting.Paper.CountingFPLeadingInterp
public import SchubertCounting.FPFields.TrialScalars

/-! # A binary scan finds the first admissible stretch generator -/

@[expose] public section

namespace Counting

open Complexity LinearProgramming FPLinearAlgebra

variable (F : FieldCode)

/-- Test that none of the first designated positive powers is one. -/
abbrev foldedOrderCodeTest (z x : List Bool) (m : ℕ) : Prop :=
  ∀ j : Fin m, F.isZero z (F.sub z (LeadingCode.powS F z x (j.val + 1)) (F.one z)) = false

/-- The first passing index among the first m squared plus one nonzero trials. -/
def foldedOrderCodeIndex (z : List Bool) (m : ℕ) (trial : ℕ → List Bool) : ℕ :=
  firstIdx (fun i => foldedOrderCodeTest F z (trial (i + 1)) m) (m * m + 1)

/-- Return the candidate at the first passing index. -/
def foldedOrderCode (z : List Bool) (m : ℕ) (trial : ℕ → List Bool) : List Bool :=
  trial (foldedOrderCodeIndex F z m trial + 1)

private theorem foldedOrderCodeTest_spec (z : List Bool) [Finite (F.K z)] (m : ℕ)
    (x : F.K z) (hx : x ≠ 0) :
    foldedOrderCodeTest F z (F.enc z x) m ↔ m < orderOf x := by
  rw [foldedOrder_test hx]
  have he (j : ℕ) : F.isZero z (F.sub z (LeadingCode.powS F z (F.enc z x) (j + 1)) (F.one z)) =
      false ↔ x ^ (j + 1) ≠ 1 := by
    rw [LeadingCode.powS_enc, F.one_eq, F.sub_enc, F.isZero_enc,
        decide_eq_false_iff_not, sub_eq_zero]
  exact forall_congr' fun j => he j.val

/-- The scan succeeds when the given candidates are distinct and nonzero. -/
theorem foldedOrderCode_spec (z : List Bool) [Finite (F.K z)] (m : ℕ)
    (x : ℕ → F.K z) (h0 : ∀ i < m * m + 1, x (i + 1) ≠ 0)
    (hInj : Function.Injective (fun i : Fin (m * m + 1) => x (i.val + 1))) :
    let j := foldedOrderCodeIndex F z m (fun i => F.enc z (x i))
    j < m * m + 1 ∧ m < orderOf (x (j + 1)) := by
  classical
  let W := Finset.univ.image (fun i : Fin (m * m + 1) => x (i.val + 1))
  have hW : m * m < W.card := by
    dsimp only [W]
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
    omega
  have hW0 : 0 ∉ W := by
    intro hW0
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hW0
    exact h0 i.val i.isLt hi
  obtain ⟨y, hy, hyOrder⟩ := exists_foldedOrder_of_large_trials m W hW hW0
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  have hj : foldedOrderCodeIndex F z m (fun i => F.enc z (x i)) < m * m + 1 :=
    firstIdx_lt_iff.mpr
      ⟨i.val, i.isLt, (foldedOrderCodeTest_spec F z m _ (h0 i.val i.isLt)).mpr hyOrder⟩
  exact ⟨hj, (foldedOrderCodeTest_spec F z m _ (h0 _ hj)).mp (firstIdx_spec hj)⟩

/-- The index scan takes polynomial time for a polynomial-time family of trial codes. -/
theorem foldedOrderCodeIndex_unary {Z : List Bool → List Bool} {M : List Bool → ℕ}
    {X : List Bool → ℕ → List Bool} (hZ : Z ∈ FP) (hM : UnaryFn M)
    (hX : ∀ {W : List Bool → List Bool} {I : List Bool → ℕ}, W ∈ FP → UnaryFn I →
      (fun q => X (W q) (I q)) ∈ FP) :
    UnaryFn fun q => foldedOrderCodeIndex F (Z q) (M q) (X q) := by
  have hZ₂ := mem_FP_comp ctx₂_mem_FP hZ
  have hX₂ := hX ctx₂_mem_FP ((UnaryFn.idx.comp pairFst_mem_FP).add (UnaryFn.const 1))
  have hPower := LeadingCode.powS_FP F hZ₂ hX₂ (UnaryFn.idx.add (UnaryFn.const 1))
  have hOne := mem_FP_comp hZ₂ F.one_FP
  have hZero := FPPred.of_flag (F.isZero_FP hZ₂ (F.sub_FP hZ₂ hPower hOne))
  refine UnaryFn.firstIdx_of_iff ((hM.mul hM).add (UnaryFn.const 1))
    (FPPred.forall_lt (hM.comp pairFst_mem_FP) hZero.not) ?_
  intro q i _
  simp [foldedOrderCodeTest, pairFst_pair, pairSnd_pair]
  exact ⟨fun h j => h j.val j.isLt, fun h j hj => h ⟨j, hj⟩⟩

/-- Reading the first passing candidate is polynomial-time. -/
theorem foldedOrderCode_FP {Z : List Bool → List Bool} {M : List Bool → ℕ}
    {X : List Bool → ℕ → List Bool} (hZ : Z ∈ FP) (hM : UnaryFn M)
    (hX : ∀ {W : List Bool → List Bool} {I : List Bool → ℕ}, W ∈ FP → UnaryFn I →
      (fun q => X (W q) (I q)) ∈ FP) :
    (fun q => foldedOrderCode F (Z q) (M q) (X q)) ∈ FP :=
  hX id_mem_FP ((foldedOrderCodeIndex_unary F hZ hM hX).add (UnaryFn.const 1))

end Counting
