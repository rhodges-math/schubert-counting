module

public import SchubertCounting.Paper.CountingResidueAnchorIndependence
public import SchubertCounting.Paper.CountingSpanDimension

/-! # Canonical representatives of the parameter-value cosets -/

@[expose] public section

namespace Counting

open Submodule

variable {Γ α ι : Type*} [AddCommGroup Γ] [Module ℚ Γ]
variable (ω : α → Γ) (W : ι → Γ)

/-- Target positions are equivalent when their value difference lies in the parameter span. -/
def LabelSameCoset (i j : α) : Prop := ω i - ω j ∈ span ℚ (Set.range W)

namespace LabelSameCoset

/-- Every position lies in its own coset. -/
protected theorem refl (i : α) : LabelSameCoset ω W i i := by
  unfold LabelSameCoset
  rw [sub_self]
  exact Submodule.zero_mem _

/-- Lying in the same coset is symmetric. -/
protected theorem symm {i j : α} (h : LabelSameCoset ω W i j) : LabelSameCoset ω W j i := by
  change ω j - ω i ∈ _
  rw [← neg_sub]
  exact Submodule.neg_mem _ h

/-- Lying in the same coset is transitive. -/
protected theorem trans {i j l : α} (h : LabelSameCoset ω W i j) (h' : LabelSameCoset ω W j l) :
    LabelSameCoset ω W i l := by
  change ω i - ω l ∈ _
  rw [← sub_add_sub_cancel (ω i) (ω j) (ω l)]
  exact Submodule.add_mem _ h h'

end LabelSameCoset

variable [Fintype α]

/-- The finite set of positions in one parameter-value coset. -/
noncomputable def labelCoset (i : α) : Finset α := by
  classical
  exact Finset.univ.filter fun j => LabelSameCoset ω W j i

/-- Membership in the coset of `i`. -/
theorem mem_labelCoset {i j : α} : j ∈ labelCoset ω W i ↔ LabelSameCoset ω W j i := by
  classical
  simp [labelCoset]

variable [LinearOrder α]

/-- The least position in each coset is its anchor. -/
noncomputable def cosetAnchor (i : α) : α :=
  (labelCoset ω W i).min' ⟨i, (mem_labelCoset ω W).mpr (LabelSameCoset.refl ω W i)⟩

/-- The anchor of a coset lies in that coset. -/
theorem cosetAnchor_same (i : α) : LabelSameCoset ω W (cosetAnchor ω W i) i :=
  (mem_labelCoset ω W).mp (Finset.min'_mem _ _)

/-- The anchor of a coset is its least element. -/
theorem cosetAnchor_le {i j : α} (h : LabelSameCoset ω W j i) : cosetAnchor ω W i ≤ j :=
  Finset.min'_le _ _ ((mem_labelCoset ω W).mpr h)

/-- Positions in the same coset have the same anchor. -/
theorem cosetAnchor_eq {i j : α} (h : LabelSameCoset ω W i j) :
    cosetAnchor ω W i = cosetAnchor ω W j := by
  apply le_antisymm
  · exact cosetAnchor_le ω W (LabelSameCoset.trans ω W (cosetAnchor_same ω W j)
      (LabelSameCoset.symm ω W h))
  · exact cosetAnchor_le ω W (LabelSameCoset.trans ω W (cosetAnchor_same ω W i) h)

/-- The anchor of an anchor is itself. -/
theorem cosetAnchor_fixed (i : α) : cosetAnchor ω W (cosetAnchor ω W i) = cosetAnchor ω W i :=
  cosetAnchor_eq ω W (cosetAnchor_same ω W i)

/-- Two positions have the same anchor exactly when they lie in the same coset. -/
theorem cosetAnchor_eq_iff {i j : α} :
    cosetAnchor ω W i = cosetAnchor ω W j ↔ LabelSameCoset ω W i j := by
  refine ⟨fun h => ?_, cosetAnchor_eq ω W⟩
  exact LabelSameCoset.trans ω W (LabelSameCoset.symm ω W (cosetAnchor_same ω W i))
    (h.symm ▸ cosetAnchor_same ω W j)

/-- The chosen coset representatives as a finite family. -/
noncomputable def cosetAnchors : Finset α := by
  classical
  exact Finset.univ.filter fun i => cosetAnchor ω W i = i

/-- A position is an anchor exactly when it is the anchor of its coset. -/
theorem mem_cosetAnchors {i : α} : i ∈ cosetAnchors ω W ↔ cosetAnchor ω W i = i := by
  classical
  simp [cosetAnchors]

/-- The anchor values and all parameter values span the target values. -/
theorem span_target_le_span_anchors_add :
    span ℚ (Set.range ω) ≤ span ℚ (ω '' (cosetAnchors ω W : Set α)) ⊔ span ℚ (Set.range W) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e, rfl⟩
  have ha : ω (cosetAnchor ω W e) ∈ span ℚ (ω '' (cosetAnchors ω W : Set α)) :=
    subset_span ⟨cosetAnchor ω W e, (mem_cosetAnchors ω W).mpr (cosetAnchor_fixed ω W e), rfl⟩
  have he := LabelSameCoset.symm ω W (cosetAnchor_same ω W e)
  rw [show ω e = ω (cosetAnchor ω W e) + (ω e - ω (cosetAnchor ω W e)) by abel]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right he)

/-- The number of cosets is at least the number of target values minus the number of
parameter values. -/
theorem card_le_card_cosetAnchors_add [Fintype ι] (hω : LinearIndependent ℚ ω) :
    Fintype.card α ≤ (cosetAnchors ω W).card + Fintype.card ι := by
  classical
  let C := (cosetAnchors ω W).image ω
  let V := span ℚ (C : Set Γ)
  let U := span ℚ (Set.range W)
  let _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ C.finite_toSet
  let _ : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ (Set.finite_range W)
  have hSpan : span ℚ (Set.range ω) ≤ V ⊔ U := by
    change _ ≤ span ℚ (↑((cosetAnchors ω W).image ω) : Set Γ) ⊔ _
    rw [Finset.coe_image]
    exact span_target_le_span_anchors_add ω W
  have hDim := Submodule.finrank_mono hSpan
  rw [finrank_span_eq_card hω] at hDim
  have hSup := Submodule.finrank_add_le_finrank_add_finrank V U
  have hV := finrank_span_finset_le_card (R := ℚ) C
  have hU := finrank_range_le_card (R := ℚ) W
  have hC := Finset.card_image_le (s := cosetAnchors ω W) (f := ω)
  change Module.finrank ℚ V ≤ C.card at hV
  change Module.finrank ℚ U ≤ Fintype.card ι at hU
  change C.card ≤ _ at hC
  omega

end Counting
