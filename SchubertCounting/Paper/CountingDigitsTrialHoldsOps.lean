module

public import SchubertCounting.Paper.CountingDigitsTrialHoldsSys

/-!
# Constants, letters, sums and products of system outputs

The systems for the free rational matrices `L_R⁻¹ B_f L_V`, `L_R⁻¹` and `L_2⁻¹ L_1` (canonical
factors `L` at two weights) are assembled from systems for their
factors. This file gives the constructions at one cost list `a`; the systems are built from the data
of the factors only, so the same construction serves every cost list.
* `isSysOutAt_zero`, `isSysOutAt_const`, `isSysOutAt_letter`: no unknown, one unknown, one
  unknown;
* `IsSysOutAt.smul`: a constant left factor rescales the output row;
* `IsSysOutAt.add`: block diagonal system, the unknowns add;
* `IsSysOutAt.mul`: for `x = C₁Q₁⁻¹B₁` and `y = C₂Q₂⁻¹B₂` the unknowns are `w`, `t`, `v` with
  `Q₂v = B₂`, `t = C₂v`, `Q₁w = B₁t`, and the output is `C₁w = xy`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix CostChange

variable {k : Type} [Field k] {r : ℕ} (a : Fin r → ℤ)

/-- The family with `1` at the signed letter `j` and no other term. -/
def letFam (j : Fin r × Bool) : Option (Fin r × Bool) → Matrix (Fin 1) (Fin 1) k :=
  fun o => Matrix.of fun _ _ => if o = some j then 1 else 0

/-- The pencil of `letFam j` is the constant matrix with entry the signed letter `j`. -/
theorem sgnAt_letFam (j : Fin r × Bool) :
    sgnAt a (letFam (k := k) j) = fun _ _ => sgnLetter (letterL k r a) j :=
  Matrix.ext fun x y => by
    obtain rfl : x = y := Subsingleton.elim _ _
    simp [sgnPencil, letFam, apply_ite (constL k r), ite_mul]

/-- The empty system has output `0`. -/
theorem isSysOutAt_zero :
    IsSysOutAt (n := Fin 0) a (fun _ => 0) (fun _ => 0) (fun _ => (0 : Matrix (Fin 1) (Fin 0) k))
      0 :=
  ⟨(isUnit_iff_mulVec_eq_zero _).2 fun _ _ => funext fun i => i.elim0, fun _ => 0,
    funext fun i => i.elim0, by simp⟩

/-- A constant is the output of a system with one unknown. -/
theorem isSysOutAt_const (c : k) :
    IsSysOutAt (n := Fin 1) a (cstFam 1) (cstFam (Matrix.of fun _ _ => c)) (cstFam 1)
      (constL k r c) := by
  have h1 : sgnAt a (cstFam (r := r) (1 : Matrix (Fin 1) (Fin 1) k)) = 1 := by
    rw [sgnAt_cstFam, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨by rw [h1]; exact isUnit_one, fun _ => constL k r c, ?_, ?_⟩
  · rw [h1, one_mulVec, sgnAt_cstFam]
    rfl
  · simp [h1]

/-- A signed letter is the output of a system with one unknown. -/
theorem isSysOutAt_letter (j : Fin r × Bool) :
    IsSysOutAt (n := Fin 1) a (cstFam 1) (letFam (k := k) j) (cstFam 1)
      (sgnLetter (letterL k r a) j) := by
  have h1 : sgnAt a (cstFam (r := r) (1 : Matrix (Fin 1) (Fin 1) k)) = 1 := by
    rw [sgnAt_cstFam, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨by rw [h1]; exact isUnit_one, fun _ => sgnLetter (letterL k r a) j, ?_, ?_⟩
  · rw [h1, one_mulVec, sgnAt_letFam]
  · simp [h1]

section Ops

variable {n₁ n₂ : Type} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {Q₁ : Option (Fin r × Bool) → Matrix n₁ n₁ k} {B₁ : Option (Fin r × Bool) → Matrix n₁ (Fin 1) k}
  {C₁ : Option (Fin r × Bool) → Matrix (Fin 1) n₁ k} {Q₂ : Option (Fin r × Bool) → Matrix n₂ n₂ k}
  {B₂ : Option (Fin r × Bool) → Matrix n₂ (Fin 1) k}
  {C₂ : Option (Fin r × Bool) → Matrix (Fin 1) n₂ k}
  {x y : Laur (SkewD k r)}

/-- A constant left multiple: rescale the output row. -/
theorem IsSysOutAt.smul (c : k) (h : IsSysOutAt a Q₁ B₁ C₁ x) :
    IsSysOutAt a Q₁ B₁ (fun o => c • C₁ o) (constL k r c * x) := by
  obtain ⟨hU, u, hu, rfl⟩ := h
  refine ⟨hU, u, hu, ?_⟩
  rw [sgnAt_smul, Finset.mul_sum]
  simp [mul_assoc]

/-- **Sums**: the block diagonal system. -/
theorem IsSysOutAt.add (h₁ : IsSysOutAt a Q₁ B₁ C₁ x) (h₂ : IsSysOutAt a Q₂ B₂ C₂ y) :
    IsSysOutAt a (fun o => fromBlocks (Q₁ o) 0 0 (Q₂ o)) (fun o => fromRows (B₁ o) (B₂ o))
      (fun o => fromCols (C₁ o) (C₂ o)) (x + y) := by
  obtain ⟨hU₁, u₁, hu₁, rfl⟩ := h₁
  obtain ⟨hU₂, u₂, hu₂, rfl⟩ := h₂
  have hQ : sgnAt a (fun o => fromBlocks (Q₁ o) 0 0 (Q₂ o)) =
      fromBlocks (sgnAt a Q₁) 0 0 (sgnAt a Q₂) := by
    rw [sgnAt_fromBlocks, sgnAt_zero, sgnAt_zero]
  refine ⟨by rw [hQ]; exact isUnit_fromBlocks_upper hU₁ hU₂, Sum.elim u₁ u₂, ?_, ?_⟩
  · rw [hQ, sgnAt_fromRows, fromBlocks_mulVec]
    funext z
    rcases z with z | z
    · simpa using congrFun hu₁ z
    · simpa using congrFun hu₂ z
  · rw [sgnAt_fromCols, Fintype.sum_sum_type]
    simp

/-- **Products**: the block triangular system with unknowns `(w, t, v)`, `Q₂v = B₂`, `t = C₂v`,
`Q₁w = B₁t`, output `C₁w`. -/
theorem IsSysOutAt.mul (h₁ : IsSysOutAt a Q₁ B₁ C₁ x) (h₂ : IsSysOutAt a Q₂ B₂ C₂ y) :
    IsSysOutAt a
      (fun o => fromBlocks (Q₁ o) (fromCols (-B₁ o) 0) 0
        (fromBlocks (cstFam (r := r) (1 : Matrix (Fin 1) (Fin 1) k) o) (-C₂ o) 0 (Q₂ o)))
      (fun o => fromRows 0 (fromRows 0 (B₂ o))) (fun o => fromCols (C₁ o) 0) (x * y) := by
  obtain ⟨hU₁, u₁, hu₁, rfl⟩ := h₁
  obtain ⟨hU₂, u₂, hu₂, rfl⟩ := h₂
  set y := ∑ z, sgnAt a C₂ 0 z * u₂ z with hy
  have h1 : sgnAt a (cstFam (r := r) (1 : Matrix (Fin 1) (Fin 1) k)) = 1 := by
    rw [sgnAt_cstFam, Matrix.map_one _ (map_zero _) (map_one _)]
  have hQ : sgnAt a (fun o => fromBlocks (Q₁ o) (fromCols (-B₁ o) 0) 0
        (fromBlocks (cstFam (r := r) (1 : Matrix (Fin 1) (Fin 1) k) o) (-C₂ o) 0 (Q₂ o))) =
      fromBlocks (sgnAt a Q₁) (fromCols (-sgnAt a B₁) 0) 0
        (fromBlocks 1 (-sgnAt a C₂) 0 (sgnAt a Q₂)) := by
    rw [sgnAt_fromBlocks, sgnAt_fromCols, sgnAt_neg, sgnAt_zero, sgnAt_zero, sgnAt_fromBlocks,
      sgnAt_neg, sgnAt_zero, h1]
  refine ⟨by rw [hQ]; exact isUnit_fromBlocks_upper hU₁ (isUnit_fromBlocks_upper isUnit_one hU₂),
    Sum.elim (fun i => u₁ i * y) (Sum.elim (fun _ => y) u₂), ?_, ?_⟩
  · rw [hQ, sgnAt_fromRows, sgnAt_zero, sgnAt_fromRows, sgnAt_zero, fromBlocks_mulVec]
    funext z
    rcases z with z | z | z
    · have e := congrFun hu₁ z
      simp only [Sum.elim_inl, fromRows_apply_inl, Matrix.zero_apply, Pi.add_apply,
        fromCols_mulVec, Function.comp_def, Sum.elim_inr, Matrix.zero_mulVec, add_zero]
      rw [mulVec_mul_right]
      dsimp only
      rw [e]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.neg_apply]
      rw [← add_mul, add_neg_cancel, zero_mul]
    · obtain rfl : z = 0 := Subsingleton.elim _ _
      simp only [Sum.elim_inr, Sum.elim_inl, fromRows_apply_inr, fromRows_apply_inl,
        Matrix.zero_apply, Pi.add_apply, Matrix.zero_mulVec, zero_add,
        fromBlocks_mulVec, Function.comp_def, Matrix.one_mulVec, Matrix.neg_mulVec,
        Pi.neg_apply, hy]
      simp [Matrix.mulVec, dotProduct]
    · have e := congrFun hu₂ z
      simpa [fromBlocks_mulVec, Function.comp_def] using e
  · rw [sgnAt_fromCols, sgnAt_zero, Fintype.sum_sum_type]
    simp [Finset.sum_mul, mul_assoc]

end Ops

end Counting
