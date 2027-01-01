module

public import SchubertCounting.Paper.CountingDigitsWinModel

/-!
# Lattices in the window and shift-stable subspaces

Subspaces stable under the shift correspond by inverse image to lattices in the specified
range: for a right `𝒪`-closed set `V` with `π^l𝒪^s ⊆ V ⊆ π^{-l}𝒪^s`, its image
`winImg l V ⊆ E_l` is a shift-stable subspace (`shiftStable_winImg`) and `V` is the inverse image
of it (`winPre_winImg`); conversely the inverse image `winPre l X` of a shift-stable subspace is
right `𝒪`-closed and lies in the range (`isRClosed_winPre`, `isWin_winPre`), with image `X`
(`winImg_winPre`). Only the first `2l` coefficients of each integral right multiplier act
(`winVec_rMul`). Incidences act through `truncMat` (`winImg_map_le`, `mulVec_mem_winPre`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- **The shift** of `E_l`, induced by multiplication by `π`. -/
noncomputable def winShift (s l : ℕ) : Matrix (Fin s × Fin (2 * l)) (Fin s × Fin (2 * l)) D :=
  truncMat (2 * l) (diagonal fun _ : Fin s => (piPow 1 : Laur D))

/-- **The image of a set of columns** in `E_l`, as a right subspace. -/
noncomputable def winImg (l : ℕ) (V : Set (Fin s → Laur D)) : Submodule Dᵐᵒᵖ (Win D s l) :=
  Submodule.span Dᵐᵒᵖ (winVec l '' V)

/-- **The inverse image** of a subspace of `E_l` in `π^{-l}𝒪^s`. -/
def winPre (l : ℕ) (X : Submodule Dᵐᵒᵖ (Win D s l)) : Set (Fin s → Laur D) :=
  {x | x ∈ piLat s (-l) ∧ winVec l x ∈ X}

/-- A subspace of `E_l` is **shift stable**. -/
def ShiftStable (l : ℕ) (X : Submodule Dᵐᵒᵖ (Win D s l)) : Prop :=
  X.map (mulVecRight (winShift s l)) ≤ X

/-- `π^j` commutes with matrices: `π^j (A x) = A (π^j x)`. -/
theorem piPow_mul_mulVec (j : ℤ) (A : Matrix (Fin s) (Fin s) (Laur D)) (x : Fin s → Laur D) :
    (fun i => (piPow j : Laur D) * (A *ᵥ x) i) = A *ᵥ fun i => piPow j * x i := by
  funext i
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun (c : Fin s) _ => ?_)
  rw [← mul_assoc, piPow_comm j (A i c), mul_assoc]

/-- Integral matrices preserve `π^{-l}𝒪^s`. -/
theorem mulVec_mem_piLat {l : ℕ} {A : Matrix (Fin s) (Fin s) (Laur D)} (hA : IsIntMat A)
    {x : Fin s → Laur D} (hx : x ∈ piLat s (-l)) : A *ᵥ x ∈ piLat s (-l) := by
  rw [mem_piLat_iff_int, neg_neg] at hx ⊢
  intro i
  have := congrFun (piPow_mul_mulVec (l : ℤ) A x) i
  rw [this]
  exact isIntL_mulVec hA hx i

/-- The diagonal `π^n I` is integral. -/
theorem isIntMat_piPow_diag (n : ℕ) : IsIntMat (diagonal fun _ : Fin s => (piPow n : Laur D)) :=
  fun i j => by
    by_cases h : i = j
    · subst h; rw [diagonal_apply_eq]; exact isIntL_piPow (by omega)
    · rw [diagonal_apply_ne _ h]; exact isIntL_zero

/-- Description of `winImg` for a right `𝒪`-closed set. -/
theorem mem_winImg {l : ℕ} {V : Set (Fin s → Laur D)} (hV : IsRClosed V) {z : Win D s l} :
    z ∈ winImg l V ↔ ∃ x ∈ V, winVec l x = z := by
  refine ⟨fun h => ?_, fun ⟨x, hx, hz⟩ => Submodule.subset_span ⟨x, hx, hz⟩⟩
  induction h using Submodule.span_induction with
  | mem z hz => exact hz
  | zero => exact ⟨0, hV.1, winVec_zero l⟩
  | add z w _ _ hz hw =>
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨x + y, hV.2.1 x hx y hy, winVec_add l x y⟩
  | smul c z _ hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨rMul x (MNSeries.C c.unop), hV.2.2 x hx _ (isIntL_C _), ?_⟩
    rw [winVec_rMul_C, MulOpposite.op_unop]

/-- **A set in the range is the inverse image of its image.** -/
theorem winPre_winImg {l : ℕ} {V : Set (Fin s → Laur D)} (hV : IsRClosed V) (hW : IsWin l V) :
    winPre l (winImg l V) = V := by
  ext x
  constructor
  · rintro ⟨hx, hz⟩
    obtain ⟨y, hy, he⟩ := (mem_winImg hV).1 hz
    have hd := (winVec_eq_iff hx (hW.2 hy)).1 he.symm
    rw [← sub_add_cancel x y]
    exact hV.2.1 _ (hW.1 hd) _ hy
  · intro hx
    exact ⟨hW.2 hx, Submodule.subset_span ⟨x, hx, rfl⟩⟩

/-- `winPre` is monotone. -/
theorem winPre_mono {l : ℕ} {X X' : Submodule Dᵐᵒᵖ (Win D s l)} (h : X ≤ X') :
    winPre l X ⊆ winPre l X' := fun _ hx => ⟨hx.1, h hx.2⟩

/-- A column of `π^{-l}𝒪^s` with prescribed image in `E_l`. -/
noncomputable def winLift (l : ℕ) (z : Win D s l) : Fin s → Laur D :=
  fun i => ∑ t : Fin (2 * l), MNSeries.C (z (i, t)) * piPow ((t : ℤ) - l)

/-- `winVec (winLift z) = z`, and `winLift z ∈ π^{-l}𝒪^s`. -/
theorem winVec_winLift (l : ℕ) (z : Win D s l) :
    winVec l (winLift l z) = z ∧ winLift l z ∈ piLat s (-l) := by
  have hc : ∀ i (a : ℤ), coeffL (winLift l z i) a =
      ∑ t : Fin (2 * l), if a = (t : ℤ) - l then z (i, t) else 0 := by
    intro i a
    simp only [winLift, coeffL_sum, coeffL_C_mul, coeffL_piPow, mul_ite, mul_one, mul_zero]
  refine ⟨?_, mem_piLat.2 fun i a ha => ?_⟩
  · ext ⟨i, t⟩
    rw [winVec_apply, hc, Finset.sum_eq_single t]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext (by rw [sub_left_inj] at h; exact_mod_cast h.symm)) hb
    · simp
  · rw [hc]
    exact Finset.sum_eq_zero fun t _ => ite_eq_right_iff.2 fun h => absurd h (by omega)

/-- The image of the inverse image of a subspace is the subspace. -/
theorem winImg_winPre {l : ℕ} (X : Submodule Dᵐᵒᵖ (Win D s l)) : winImg l (winPre l X) = X := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun z hz => ?_
  · rintro _ ⟨x, hx, rfl⟩; exact hx.2
  · obtain ⟨h1, h2⟩ := winVec_winLift l z
    exact Submodule.subset_span ⟨winLift l z, ⟨h2, by rw [h1]; exact hz⟩, h1⟩

/-- **Incidences act through `F̂ = truncMat (2l) F`** on images. -/
theorem winImg_map_le {l : ℕ} {A : Matrix (Fin s) (Fin s) (Laur D)} (hA : IsIntMat A)
    {V R : Set (Fin s → Laur D)} (hV : IsRClosed V) (hW : V ⊆ piLat s (-l))
    (hAR : ∀ x ∈ V, A *ᵥ x ∈ R) :
    (winImg l V).map (mulVecRight (truncMat (2 * l) A)) ≤ winImg l R := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (mem_winImg hV).1 hz
  rw [mulVecRight_apply, ← winVec_mulVec hA (hW hx)]
  exact Submodule.subset_span ⟨_, hAR x hx, rfl⟩

/-- Incidences act through `F̂` on inverse images. -/
theorem mulVec_mem_winPre {l : ℕ} {A : Matrix (Fin s) (Fin s) (Laur D)} (hA : IsIntMat A)
    {X Y : Submodule Dᵐᵒᵖ (Win D s l)} (hXY : X.map (mulVecRight (truncMat (2 * l) A)) ≤ Y)
    {x : Fin s → Laur D} (hx : x ∈ winPre l X) : A *ᵥ x ∈ winPre l Y := by
  refine ⟨mulVec_mem_piLat hA hx.1, ?_⟩
  rw [winVec_mulVec hA hx.1]
  exact hXY ⟨_, hx.2, rfl⟩

/-- **The image of a right `𝒪`-closed set in the range is shift stable.** -/
theorem shiftStable_winImg {l : ℕ} {V : Set (Fin s → Laur D)} (hV : IsRClosed V)
    (hW : V ⊆ piLat s (-l)) : ShiftStable l (winImg l V) := by
  refine (winImg_map_le (isIntMat_piPow_diag 1) hV hW fun x hx => ?_).trans le_rfl
  rw [← Nat.cast_one, ← rMul_piPow]
  exact hV.2.2 x hx _ (isIntL_piPow (by omega))

end Counting
