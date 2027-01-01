module

public import SchubertCounting.Paper.CountingMinorCancellationLabel
public import SchubertCounting.Paper.CountingFormulaSpace

/-! # The anchored incidence graph in the cancelled minor example -/

@[expose] public section

namespace Counting

open Matrix

variable {K : Type*} [Field K]

private theorem ex2_right_shearInverse (q : ℕ → K) :
    shearXInv ex2A' ex2Z q = shear 1 0 (-q 2) * shear 2 1 (-q 1) * shear 1 0 (-q 0) := by
  have hw : insertionWord ex2A' = [(0 : Fin 3), 1, 0, 2, 1] := by decide
  have hs : scanChoices ex2A' ex2Z = [false, false, false, true, true] := by decide
  rw [shearXInv, hw, hs]
  simp only [shearListInv, one_mul, zero_add, Nat.reduceAdd]
  rfl

private theorem ex2_stabilizer (s₁₁ s₂₂ s₃₃ s₄₂ s₄₃ s₄₄ : K) :
    let S : Matrix (Fin 4) (Fin 4) K :=
        !![s₁₁, 0, 0, 0; 0, s₂₂, 0, 0; 0, 0, s₃₃, 0; 0, s₄₂, s₄₃, s₄₄]
    S = spaceElem (z := ex2Z) (fun e => S e.val.row e.val.col) := by
  intro S
  apply eq_spaceElem
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, S]
  · intro i j hij
    have hz (k : Fin 4) : ex2Z k = (![0, 3, 1, 2] : Fin 4 → Fin 4) k := rfl
    rw [hz, hz]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, S]

private theorem ex2_stabilizer_image_anchors (x y₁ y₂ y₃ s₁₁ s₂₂ s₃₃ s₄₂ s₄₃ s₄₄ : K) :
    let T := shear 1 0 x * !![s₁₁, 0, 0, 0; 0, s₂₂, 0, 0; 0, 0, s₃₃, 0; 0, s₄₂, s₄₃, s₄₄] *
      (shear 1 0 (-y₃) * shear 2 1 (-y₂) * shear 1 0 (-y₁))
    T 0 0 = s₁₁ ∧ T 1 1 = s₂₂ ∧ T 2 0 = y₁ * y₂ * s₃₃ ∧
      T 3 0 = -(y₁ + y₃) * s₄₂ + y₁ * y₂ * s₄₃ ∧ T 3 1 = s₄₂ - y₂ * s₄₃ ∧ T 3 3 = s₄₄ := by
  intro T
  simp only [T, shear, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.single_apply, Matrix.one_apply]
  simp
  repeat' apply And.intro
  all_goals ring

/-- The four nonanchor outputs of the solved chart graph. The other entries
are the prescribed anchor entries. -/
def ex2AnchoredOutput (g : LowerPos 4 → K) (x y₁ y₂ y₃ : K) (e : LowerPos 4) : K :=
  if e = ex2Pos21 then x * g ex2Pos11 - (y₁ + y₃) * g ex2Pos22 else
  if e = ex2Pos32 then -g ex2Pos31 / y₁ else
  if e = ex2Pos33 then g ex2Pos31 / (y₁ * y₂) else
  if e = ex2Pos43 then -(g ex2Pos41 + (y₁ + y₃) * g ex2Pos42) / (y₂ * y₃) else g e

private theorem ex2_anchorOutput_anchor (g : LowerPos 4 → K) (x y₁ y₂ y₃ : K) {e : LowerPos 4}
    (h : ex2ExampleLabel.anchor e = e) : ex2AnchoredOutput g x y₁ y₂ y₃ e = g e := by
  rcases (ex2_example_anchor_positions e).mp h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Solving the incidence pencil with these six anchors gives the four
displayed nonanchor entries. -/
theorem ex2_exists_anchor_output (g : LowerPos 4 → K) (x y₁ y₂ y₃ : K)
    (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0) :
    ∃ s : AllowedPos ex2Z → K, paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃] *ᵥ s =
      ex2AnchoredOutput g x y₁ y₂ y₃ := by
  let s₃₃ := g ex2Pos31 / (y₁ * y₂)
  let s₄₃ := -(g ex2Pos41 + (y₁ + y₃) * g ex2Pos42) / (y₂ * y₃)
  let s₄₂ := g ex2Pos42 + y₂ * s₄₃
  let S : Matrix (Fin 4) (Fin 4) K := !![g ex2Pos11, 0, 0, 0; 0, g ex2Pos22, 0, 0;
      0, 0, s₃₃, 0; 0, s₄₂, s₄₃, g ex2Pos44]
  let s (e : AllowedPos ex2Z) := S e.val.row e.val.col
  let X : Matrix (Fin 4) (Fin 4) K := shear 1 0 x
  let Yi : Matrix (Fin 4) (Fin 4) K := shear 1 0 (-y₃) * shear 2 1 (-y₂) * shear 1 0 (-y₁)
  let T := X * S * Yi
  have hS : S = spaceElem s := ex2_stabilizer _ _ _ _ _ _
  have hM : paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃] = spaceMap (z := ex2Z) X Yi := by
    unfold paramMatrix
    rw [shearX_ex2a, ex2_right_shearInverse]
    rfl
  have hRead (e : LowerPos 4) :
      (paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃] *ᵥ s) e = T e.row e.col := by
    rw [hM, ← mul_spaceElem_mul_eq]
    exact congrArg (fun A => (X * A * Yi) e.row e.col) hS.symm
  obtain ⟨h11, h22, h31, h41, h42, h44⟩ := ex2_stabilizer_image_anchors
    x y₁ y₂ y₃ (g ex2Pos11) (g ex2Pos22) s₃₃ s₄₂ s₄₃ (g ex2Pos44)
  change T 0 0 = g ex2Pos11 at h11
  change T 1 1 = g ex2Pos22 at h22
  change T 2 0 = y₁ * y₂ * s₃₃ at h31
  change T 3 0 = -(y₁ + y₃) * s₄₂ + y₁ * y₂ * s₄₃ at h41
  change T 3 1 = s₄₂ - y₂ * s₄₃ at h42
  change T 3 3 = g ex2Pos44 at h44
  have h31' : T 2 0 = g ex2Pos31 := by
    rw [h31]
    dsimp only [s₃₃]
    rw [mul_comm, div_mul_cancel₀ _ (mul_ne_zero h₁ h₂)]
  have h41' : T 3 0 = g ex2Pos41 := by
    rw [h41]
    dsimp only [s₄₂]
    have h := div_mul_cancel₀ (-(g ex2Pos41 + (y₁ + y₃) * g ex2Pos42)) (mul_ne_zero h₂ h₃)
    change s₄₃ * (y₂ * y₃) = _ at h
    calc
      _ = -(y₁ + y₃) * g ex2Pos42 - s₄₃ * (y₂ * y₃) := by ring
      _ = _ := by rw [h]; ring
  have h42' : T 3 1 = g ex2Pos42 := by
    rw [h42]
    dsimp only [s₄₂]
    rw [add_sub_cancel_right]
  obtain ⟨h21, h32, h43, h33⟩ := ex2_equations (x := x) h₁ h₂ h₃
    (g ex2Pos11) (g ex2Pos22) s₃₃ s₄₂ s₄₃ (g ex2Pos44)
  have h21' : T 1 0 = x * g ex2Pos11 - (y₁ + y₃) * g ex2Pos22 := by
    change T 1 0 = x * T 0 0 - (y₁ + y₃) * T 1 1 at h21
    rwa [h11, h22] at h21
  have h32' : T 2 1 = -g ex2Pos31 / y₁ := by
    change T 2 1 = -T 2 0 / y₁ at h32
    rwa [h31'] at h32
  have h33' : T 2 2 = g ex2Pos31 / (y₁ * y₂) := by
    change T 2 2 = T 2 0 / (y₁ * y₂) at h33
    rwa [h31'] at h33
  have h43' : T 3 2 = -(g ex2Pos41 + (y₁ + y₃) * g ex2Pos42) / (y₂ * y₃) := by
    change T 3 2 = -(T 3 0 + (y₁ + y₃) * T 3 1) / (y₂ * y₃) at h43
    rwa [h41', h42'] at h43
  refine ⟨s, funext fun e => ?_⟩
  rw [hRead]
  have he : e = ex2Pos11 ∨ e = ex2Pos21 ∨ e = ex2Pos22 ∨ e = ex2Pos31 ∨ e = ex2Pos32 ∨
      e = ex2Pos33 ∨ e = ex2Pos41 ∨ e = ex2Pos42 ∨ e = ex2Pos43 ∨ e = ex2Pos44 :=
    (show ∀ p : LowerPos 4,
        p = ex2Pos11 ∨ p = ex2Pos21 ∨ p = ex2Pos22 ∨ p = ex2Pos31 ∨ p = ex2Pos32 ∨
      p = ex2Pos33 ∨ p = ex2Pos41 ∨ p = ex2Pos42 ∨ p = ex2Pos43 ∨ p = ex2Pos44 from by decide) e
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h11
  · exact h21'
  · exact h22
  · exact h31'
  · exact h32'
  · exact h33'
  · exact h41'
  · exact h42'
  · exact h43'
  · exact h44

/-- The prescribed rows are an invertible anchor square, and its indexed
graph evaluates to the explicit solution of the anchor equations. -/
theorem ex2_anchorGraph_eq (g : LowerPos 4 → K) (x y₁ y₂ y₃ : K)
    (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0) :
    let M := paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃]
    let J := anchorRows ex2Z ex2ExampleLabel
    let B := M.submatrix J id
    IsUnit B.det ∧ (M * B⁻¹) *ᵥ (g ∘ J) = ex2AnchoredOutput g x y₁ y₂ y₃ := by
  intro M J B
  have hJ : Function.Injective J := anchorRows_injective ex2_example_isLabel.card_anchor
  have hSolve (g' : LowerPos 4 → K) : ∃ s : AllowedPos ex2Z → K,
      M *ᵥ s = ex2AnchoredOutput g' x y₁ y₂ y₃ ∧ B *ᵥ s = g' ∘ J := by
    obtain ⟨s, hs⟩ := ex2_exists_anchor_output g' x y₁ y₂ y₃ h₁ h₂ h₃
    refine ⟨s, hs, funext fun j => ?_⟩
    change (M *ᵥ s) (J j) = g' (J j)
    rw [hs]
    exact ex2_anchorOutput_anchor g' x y₁ y₂ y₃
        (anchor_anchorRows ex2_example_isLabel.card_anchor j)
  have hs : Function.Surjective (fun s => B *ᵥ s) := by
    let _ : Nonempty (AllowedPos ex2Z) := ⟨⟨ex2Pos11, by decide⟩⟩
    intro t
    let g' := t ∘ Function.invFun J
    obtain ⟨s, -, hs⟩ := hSolve g'
    exact ⟨s, hs.trans (funext fun j => congrArg t (Function.leftInverse_invFun hJ j))⟩
  have hB : IsUnit B.det :=
      (Matrix.isUnit_iff_isUnit_det B).mp (Matrix.mulVec_surjective_iff_isUnit.mp hs)
  obtain ⟨s, hs, ht⟩ := hSolve g
  refine ⟨hB, ?_⟩
  calc
    _ = M *ᵥ (B⁻¹ *ᵥ (B *ᵥ s)) := by rw [ht, Matrix.mulVec_mulVec]
    _ = M *ᵥ ((B⁻¹ * B) *ᵥ s) := congrArg (M *ᵥ ·) (Matrix.mulVec_mulVec s B⁻¹ B)
    _ = _ := by rw [Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec, hs]

end Counting
