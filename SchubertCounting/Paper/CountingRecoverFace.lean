module

public import SchubertCounting.Paper.CountingRecoverHull

/-!
# The minimizing vertices of `𝒬` at `W*`, and selected vertices

* `Counting.EnlargedHull.vertex_min`: for a consistent label `L`, the points of `𝒬` minimizing
  `kW* − χΩ` are exactly the transversal points of `L`, and all of them are points of `𝒬`
  (agreement of the faces of `𝒫` and `𝒬`, and the transversal points of the face of `𝒫`).
* `Counting.IsSel`: a point selected by the perturbed objective (its unique minimizer); it exists
  and is unique on a finite set of points of the box, and it minimizes `ka − χb`
  (`Counting.IsSel.obj_le`). A minimizer of `ka − χb` with the least key among the minimizers is the
  selected point (`Counting.isSel_of_key`).
-/

@[expose] public section

namespace Counting

open Finset

variable {n d : ℕ}

/-- A point of a nonempty convex hull of the images of a set of points lies over a point of the
set. -/
theorem nonempty_of_mem_convexHull {S : Set (Pt n d)} {x : (Fin d → ℝ) × (LowerPos n → ℝ)}
    (h : x ∈ convexHull ℝ (toReal '' S)) : S.Nonempty := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Set.image_empty, convexHull_empty] at h; exact absurd h (Set.notMem_empty x)
  · exact hS

/-- A point in the convex hull of the image of a set of points all equal to `y` is `y`. -/
theorem eq_of_mem_convexHull {S : Set (Pt n d)} {p y : Pt n d} (hS : ∀ q ∈ S, q = y)
    (h : toReal p ∈ convexHull ℝ (toReal '' S)) : p = y := by
  have hsub : toReal '' S ⊆ {toReal y} := by
    rintro _ ⟨q, hq, rfl⟩; rw [hS q hq]; rfl
  have := convexHull_mono hsub h
  rw [convexHull_singleton] at this
  exact toReal_injective this

namespace EnlargedHull

variable {a a' z : Equiv.Perm (Fin n)} (H : EnlargedHull a a' z) {L : Label n (numParams a a' z)}
  (hn : 0 < n) (hL : L.IsLabel z) (hA : IsConsistent a a' z stdWeight L)
include hn hL hA

/-- On the points of `𝒬`, `kW* − χΩ` is at least its value at the base point. -/
theorem base_le {p : Pt n (numParams a a' z)} (hp : p ∈ H.pts) :
    commonVal L (basePt L) ≤ commonVal L p := by
  have hb := basePt_mem_minSet hn hL hA
  rw [← H.face hn L hL hA] at hb
  have := hb.2 (toReal p) (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)
  rw [commonLin_toReal, commonLin_toReal] at this
  exact_mod_cast this

/-- The convex hull of the points of `𝒬` is on or above the value at the base point, and its
points with that value lie over the points of `𝒬` with that value. -/
theorem hull_le {x : (Fin (numParams a a' z) → ℝ) × (LowerPos n → ℝ)}
    (hx : x ∈ convexHull ℝ (toReal '' (H.pts : Set (Pt n (numParams a a' z))))) :
    (commonVal L (basePt L) : ℝ) ≤ commonLin L x ∧ (commonLin L x = commonVal L (basePt L) →
      x ∈ convexHull ℝ (toReal '' {p | p ∈ H.pts ∧ commonVal L p = commonVal L (basePt L)})) := by
  classical
  rw [← Finset.coe_image] at hx
  have hm : ∀ s ∈ H.pts.image toReal, (commonVal L (basePt L) : ℝ) ≤ commonLin L s := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    rw [commonLin_toReal]
    exact_mod_cast H.base_le hn hL hA ht
  obtain ⟨h1, h2⟩ := le_of_mem_convexHull real_smul_pos (commonLin L) _ hm hx
  refine ⟨h1, fun hv => convexHull_mono ?_ (h2 hv)⟩
  rintro s ⟨hs, hsv⟩
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
  rw [commonLin_toReal] at hsv
  exact ⟨t, ⟨ht, by exact_mod_cast hsv⟩, rfl⟩

/-- **The minimizing points of `𝒬` at `W*` are the transversal points.** -/
theorem eq_base_iff {p : Pt n (numParams a a' z)} (hp : p ∈ H.pts) :
    commonVal L p = commonVal L (basePt L) ↔ p ∈ TransPts L := by
  classical
  refine ⟨fun hv => ?_, fun ht => (trans_commonVal hn hL hA ht).2⟩
  have hmin : toReal p ∈ minSet (convexHull ℝ (toReal '' (H.pts : Set _))) (commonLin L) := by
    refine ⟨subset_convexHull ℝ _ ⟨p, hp, rfl⟩, fun y hy => ?_⟩
    rw [commonLin_toReal, hv]
    exact (H.hull_le hn hL hA hy).1
  rw [H.face hn L hL hA] at hmin
  have h1 := minSet_minorHull_sub hn hL hA hmin
  set T := (minorPoints a a' z).filter fun q => q ∈ TransPts L
  have hT : {q | q ∈ minorPoints a a' z ∧ q ∈ TransPts L} = (T : Set _) := by ext; simp [T]
  rw [hT] at h1
  have h2 := mem_convexHull_chi (fun t ht => minorPoints_chi (mem_filter.1 ht).1)
    ((H.box p hp).2.1) h1
  obtain ⟨t, ⟨htT, hχ⟩⟩ := nonempty_of_mem_convexHull h2
  have ht := (mem_filter.1 htT).2
  have hpt : p = t := by
    refine eq_of_mem_convexHull ?_ h2
    intro q hq
    exact transPts_eq_of_chi (mem_filter.1 hq.1).2 ht (hq.2.trans hχ.symm)
  rw [hpt]; exact ht

/-- **Every transversal point is a point of `𝒬`.** -/
theorem trans_mem {p : Pt n (numParams a a' z)} (hp : p ∈ TransPts L) : p ∈ H.pts := by
  classical
  obtain ⟨hpm, hpv⟩ := trans_commonVal hn hL hA hp
  have hb := basePt_mem_minSet hn hL hA
  have hmin : toReal p ∈ minSet (minorHull a a' z) (commonLin L) := by
    refine ⟨subset_convexHull ℝ _ ⟨p, hpm, rfl⟩, fun y hy => ?_⟩
    rw [commonLin_toReal, hpv, ← commonLin_toReal]
    exact hb.2 y hy
  rw [← H.face hn L hL hA] at hmin
  have h1 := (H.hull_le hn hL hA hmin.1).2 (by rw [commonLin_toReal, hpv])
  set T := H.pts.filter fun q => commonVal L q = commonVal L (basePt L)
  have hT : {q | q ∈ H.pts ∧ commonVal L q = commonVal L (basePt L)} = (T : Set _) := by
    ext; simp [T]
  rw [hT] at h1
  have hp01 : ∀ e, p.2 e = 0 ∨ p.2 e = 1 := minorPoints_chi hpm
  have h2 := mem_convexHull_chi (fun t ht => (H.box t (mem_filter.1 ht).1).2.1) hp01 h1
  obtain ⟨t, ⟨htT, hχ⟩⟩ := nonempty_of_mem_convexHull h2
  obtain ⟨htV, htv⟩ := mem_filter.1 htT
  have := transPts_eq_of_chi ((H.eq_base_iff hn hL hA htV).1 htv) hp hχ
  rw [← this]; exact htV

/-- The base point is a point of `𝒬`. -/
theorem base_mem : basePt L ∈ H.pts :=
  H.trans_mem hn hL hA ⟨_, isTransversal_anchors hL, (transPoint_anchors hL).symm⟩

end EnlargedHull

/-! ### Selected points -/

variable {B : ℕ} {ρ : LowerPos n → ℕ} {ca : Fin d → ℤ} {cb : LowerPos n → ℤ}

/-- `p` is **the point selected** in `V` by the perturbed objective: its
unique minimizer. -/
def IsSel (V : Finset (Pt n d)) (B : ℕ) (ρ : LowerPos n → ℕ) (ca : Fin d → ℤ)
    (cb : LowerPos n → ℤ) (p : Pt n d) : Prop :=
  p ∈ V ∧ ∀ q ∈ V, q ≠ p → pert B ρ ca cb p < pert B ρ ca cb q

/-- A minimizer of the perturbed objective on a set of points of the box is selected. -/
theorem isSel_of_min (hB : 2 ≤ B) (hρ : IsPriority ρ) {V : Finset (Pt n d)}
    (hV : ∀ p ∈ V, InBox B p) {p : Pt n d} (hp : p ∈ V)
    (hmin : ∀ q ∈ V, pert B ρ ca cb p ≤ pert B ρ ca cb q) : IsSel V B ρ ca cb p := by
  refine ⟨hp, fun q hq hne => lt_of_le_of_ne (hmin q hq) fun h => hne ?_⟩
  have hobj : ptObj ca cb p = ptObj ca cb q := by
    rcases lt_trichotomy (ptObj ca cb p) (ptObj ca cb q) with hl | he | hg
    · exact absurd ((pert_lt_iff hB hρ (hV p hp) (hV q hq)).2 (Or.inl hl))
        (by rw [h]; exact lt_irrefl _)
    · exact he
    · exact absurd ((pert_lt_iff hB hρ (hV q hq) (hV p hp)).2 (Or.inl hg))
        (by rw [h]; exact lt_irrefl _)
  have h' := h
  unfold pert at h'
  rw [hobj] at h'
  have hk : selKey B ρ p = selKey B ρ q := by exact_mod_cast (add_left_cancel h')
  exact (selKey_injective hB hρ (hV p hp) (hV q hq) hk).symm

/-- The selected point minimizes `ka − χb`. -/
theorem IsSel.obj_le (hB : 2 ≤ B) (hρ : IsPriority ρ) {V : Finset (Pt n d)}
    (hV : ∀ p ∈ V, InBox B p) {p : Pt n d} (hp : IsSel V B ρ ca cb p) {q : Pt n d} (hq : q ∈ V) :
    ptObj ca cb p ≤ ptObj ca cb q := by
  by_cases hqp : q = p
  · rw [hqp]
  rcases (pert_lt_iff hB hρ (hV p hp.1) (hV q hq)).1 (hp.2 q hq hqp) with h | h
  · exact h.le
  · exact h.1.le

/-- **Selection by the key.** A minimizer of `ka − χb` on `V` whose key is less than that of every
other minimizer is the selected point. -/
theorem isSel_of_key (hB : 2 ≤ B) (hρ : IsPriority ρ) {V : Finset (Pt n d)}
    (hV : ∀ p ∈ V, InBox B p) {p : Pt n d} (hp : p ∈ V)
    (hmin : ∀ q ∈ V, ptObj ca cb p ≤ ptObj ca cb q)
    (hkey : ∀ q ∈ V, ptObj ca cb q = ptObj ca cb p → q ≠ p → selKey B ρ p < selKey B ρ q) :
    IsSel V B ρ ca cb p := by
  refine ⟨hp, fun q hq hne => (pert_lt_iff hB hρ (hV p hp) (hV q hq)).2 ?_⟩
  rcases (hmin q hq).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hkey q hq h.symm hne⟩

end Counting
