module

public import SchubertCounting.Paper.CountingRecoverSelect
public import SchubertCounting.Paper.CountingVectorsMax

/-!
# The enlarged polytope `𝒬` and its face at `W*`

`Counting.EnlargedHull a a' z` records what the label test uses of the enlarged polytope `𝒬`:
* `𝒬` is a lattice polytope: the convex hull of a finite set `pts` of
  integer points;
* the box conditions at these points: `0 ≤ kᵢ ≤ m`, `χ_e ∈ {0, 1}`, `∑_e χ_e = m`;
* `𝒫 ⊆ 𝒬`;
* **Face agreement**: for a consistent label the faces of `𝒫` and `𝒬` minimizing `kW* − χΩ`
  coincide.

From these, for a consistent label `L` (`Counting.EnlargedHull.vertex_min`): on the points of
`𝒬`, `kW* − χΩ` is at least its value at `(k_0, 1_J)`, with equality exactly at the transversal
points `(k_0 + ∑_{e ∈ I} α_e, 1_I)` of `L`, and all of these are points of `𝒬`. So the possible
row sets are precisely the transversals of `L`. This follows from the agreement of the faces and
the description of the face of `𝒫` by its transversal points; a `0/1` coordinate vector is not a
convex combination of other `0/1` vectors (`Counting.mem_convexHull_chi`).
-/

@[expose] public section

namespace Counting

open Finset

variable {n : ℕ}

/-- The points of a set `S` minimizing a real function `φ` on `S`. -/
def minSet {E : Type*} (S : Set E) (φ : E → ℝ) : Set E := {x | x ∈ S ∧ ∀ y ∈ S, φ x ≤ φ y}

/-- The real linear function `kW* − χΩ` of a label. -/
noncomputable def commonLin {d : ℕ} (L : Label n d) : ((Fin d → ℝ) × (LowerPos n → ℝ)) →ₗ[ℝ] ℝ :=
  vecLin n d fun i => (commonValues L i : ℝ)

/-- **The enlarged polytope `𝒬`** for the triple `(a, a'; z)`, as used in the label test: a lattice
polytope given by a finite set of integer points satisfying the box conditions,
containing `𝒫`, whose face minimizing `kW* − χΩ` is that of `𝒫` for every consistent
label. -/
structure EnlargedHull (a a' z : Equiv.Perm (Fin n)) where
  /-- Integer points whose convex hull is `𝒬`. -/
  pts : Finset (Pt n (numParams a a' z))
  /-- The box conditions: `0 ≤ kᵢ ≤ m`, `χ_e ∈ {0, 1}`, `∑_e χ_e = m`. -/
  box : ∀ p ∈ pts, (∀ i, 0 ≤ p.1 i ∧ p.1 i ≤ Fintype.card (AllowedPos z)) ∧
    (∀ e, p.2 e = 0 ∨ p.2 e = 1) ∧ ∑ e, p.2 e = Fintype.card (AllowedPos z)
  /-- `𝒫 ⊆ 𝒬`. -/
  minor_sub : ∀ p ∈ minorPoints a a' z, toReal p ∈ convexHull ℝ (toReal '' (pts : Set _))
  /-- **Face agreement**: for a consistent label, the faces of `𝒫` and `𝒬` minimizing
  `kW* − χΩ` coincide. -/
  face : 0 < n → ∀ L : Label n (numParams a a' z), L.IsLabel z →
    IsConsistent a a' z stdWeight L →
    minSet (convexHull ℝ (toReal '' (pts : Set _))) (commonLin L) =
      minSet (minorHull a a' z) (commonLin L)

/-- `kW* − χΩ` at an integer point is the rational `commonVal`. -/
theorem commonLin_toReal {d : ℕ} (L : Label n d) (p : Pt n d) :
    commonLin L (toReal p) = (commonVal L p : ℝ) := by
  simp [commonLin, vecLin, commonVal, toReal]

/-- In `ℝ`, positive multiples of positive numbers are positive. -/
theorem real_smul_pos (c v : ℝ) (hc : 0 < c) (hv : 0 < v) : 0 < c • v := by
  rw [smul_eq_mul]; exact mul_pos hc hv

section Cube

variable {d : ℕ}

/-- The linear function `∑_e ± x_e` that is least, among `0/1` vectors, exactly at `χ`. -/
noncomputable def cubeLin (χ : LowerPos n → ℤ) : ((Fin d → ℝ) × (LowerPos n → ℝ)) →ₗ[ℝ] ℝ where
  toFun x := ∑ e, (if χ e = 1 then -x.2 e else x.2 e)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp only [Prod.snd_add, Pi.add_apply, neg_add]
  map_smul' c x := by
    rw [smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp

/-- On `0/1` vectors, `cubeLin χ` is at least `−∑ χ`, with equality exactly at `χ`. -/
theorem cubeLin_toReal {χ : LowerPos n → ℤ} (hχ : ∀ e, χ e = 0 ∨ χ e = 1) {p : Pt n d}
    (hp : ∀ e, p.2 e = 0 ∨ p.2 e = 1) :
    -(∑ e, (χ e : ℝ)) ≤ cubeLin χ (toReal p) ∧
      (cubeLin χ (toReal p) = -(∑ e, (χ e : ℝ)) → p.2 = χ) := by
  have hterm : ∀ e, 0 ≤ (if χ e = 1 then -(p.2 e : ℝ) else (p.2 e : ℝ)) + (χ e : ℝ) := fun e => by
    rcases hχ e with h | h <;> rcases hp e with h' | h' <;> simp [h, h']
  have hsum : cubeLin χ (toReal p) + ∑ e, (χ e : ℝ) =
      ∑ e, ((if χ e = 1 then -(p.2 e : ℝ) else (p.2 e : ℝ)) + (χ e : ℝ)) := by
    rw [Finset.sum_add_distrib]; rfl
  refine ⟨by linarith [Finset.sum_nonneg fun e (_ : e ∈ univ) => hterm e], fun h => ?_⟩
  have h0 : ∑ e, ((if χ e = 1 then -(p.2 e : ℝ) else (p.2 e : ℝ)) + (χ e : ℝ)) = 0 := by
    rw [← hsum, h]; ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hterm e).1 h0
  funext e
  have := hz e (mem_univ _)
  rcases hχ e with h1 | h1 <;> rcases hp e with h2 | h2 <;> simp_all

/-- **`0/1` vectors are vertices of the cube.** If `p` has a `0/1` vector `χ` and lies in the convex
hull of a finite set of points with `0/1` vectors, it lies in the convex hull of those with the
vector `χ`. -/
theorem mem_convexHull_chi {T : Finset (Pt n d)} (hT : ∀ t ∈ T, ∀ e, t.2 e = 0 ∨ t.2 e = 1)
    {p : Pt n d} (hp : ∀ e, p.2 e = 0 ∨ p.2 e = 1)
    (h : toReal p ∈ convexHull ℝ (toReal '' (T : Set (Pt n d)))) :
    toReal p ∈ convexHull ℝ (toReal '' {t | t ∈ T ∧ t.2 = p.2}) := by
  classical
  have hS : toReal '' (T : Set (Pt n d)) = ((T.image toReal : Finset _) : Set _) := by simp
  rw [hS] at h
  have hm : ∀ s ∈ T.image toReal, -(∑ e, (p.2 e : ℝ)) ≤ cubeLin p.2 s := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    exact (cubeLin_toReal hp (hT t ht)).1
  have hval : cubeLin p.2 (toReal p) = -(∑ e, (p.2 e : ℝ)) := by
    simp only [cubeLin, LinearMap.coe_mk, AddHom.coe_mk, toReal]
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun e _ => by rcases hp e with h | h <;> simp [h]
  have := (le_of_mem_convexHull real_smul_pos (cubeLin p.2) (T.image toReal) hm h).2 hval
  refine convexHull_mono ?_ this
  rintro s ⟨hs, hsv⟩
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
  exact ⟨t, ⟨ht, (cubeLin_toReal hp (hT t ht)).2 hsv⟩, rfl⟩

end Cube

variable {a a' z : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)}

/-- The base point `(k_0, 1_J)` of a label. -/
noncomputable def basePt (L : Label n (numParams a a' z)) : Pt n (numParams a a' z) :=
  (baseExp a a' z stdWeight L, indicator (Finset.univ.image (anchorRows z L)))

/-- The transversal points of a label. -/
def TransPts (L : Label n (numParams a a' z)) : Set (Pt n (numParams a a' z)) :=
  {p | ∃ s, IsTransversal L s ∧ p = transPoint a a' z stdWeight L s}

/-- Distinct transversal points have distinct indicator vectors. -/
theorem transPts_eq_of_chi {p q : Pt n (numParams a a' z)} (hp : p ∈ TransPts L)
    (hq : q ∈ TransPts L) (h : p.2 = q.2) : p = q := by
  obtain ⟨s, -, rfl⟩ := hp
  obtain ⟨t, -, rfl⟩ := hq
  have hst : s = t := indicator_injective h
  rw [hst]

variable (hn : 0 < n) (hL : L.IsLabel z) (hA : IsConsistent a a' z stdWeight L)
include hn hL hA

/-- On the generating points of `𝒫`, `kW* − χΩ` is least at the base point, and the least value
is taken exactly at the transversal points. -/
theorem minor_commonVal {p : Pt n (numParams a a' z)} (hp : p ∈ minorPoints a a' z) :
    commonVal L (basePt L) ≤ commonVal L p ∧
      (commonVal L p = commonVal L (basePt L) ↔ p ∈ TransPts L) := by
  have hω := linearIndependent_stdWeight (n := n)
  have hb : basePt L ∈ minorPoints a a' z := by
    have := (transPoint_mem hL hA hω (isTransversal_anchors hL)).1
    rwa [transPoint_anchors hL] at this
  obtain ⟨hle, hiff⟩ := pointVal_minorPoints hL hA hω hp
  refine ⟨(commonVal_le_iff hL hn hb hp).2 hle, ?_⟩
  rw [commonVal_eq_iff hL hn hp hb]
  exact hiff

/-- The transversal points are generating points of `𝒫` with the least value. -/
theorem trans_commonVal {p : Pt n (numParams a a' z)} (hp : p ∈ TransPts L) :
    p ∈ minorPoints a a' z ∧ commonVal L p = commonVal L (basePt L) := by
  obtain ⟨s, hs, rfl⟩ := hp
  have hω := linearIndependent_stdWeight (n := n)
  obtain ⟨hm, hv⟩ := transPoint_mem hL hA hω hs
  have hb : basePt L ∈ minorPoints a a' z := by
    have := (transPoint_mem hL hA hω (isTransversal_anchors hL)).1
    rwa [transPoint_anchors hL] at this
  exact ⟨hm, (commonVal_eq_iff hL hn hm hb).2 hv⟩

/-- The base point lies on the minimizing face of `𝒫`. -/
theorem basePt_mem_minSet :
    toReal (basePt L) ∈ minSet (minorHull a a' z) (commonLin L) := by
  classical
  have hb := (trans_commonVal hn hL hA (p := basePt L) ⟨_, isTransversal_anchors hL,
    (transPoint_anchors hL).symm⟩).1
  refine ⟨subset_convexHull ℝ _ ⟨_, hb, rfl⟩, fun y hy => ?_⟩
  rw [minorHull, ← Finset.coe_image] at hy
  refine (le_of_mem_convexHull real_smul_pos (commonLin L) _ (fun s hs => ?_) hy).1
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
  rw [commonLin_toReal, commonLin_toReal]
  exact_mod_cast (minor_commonVal hn hL hA ht).1

/-- The minimizing face of `𝒫` is the convex hull of the transversal points. -/
theorem minSet_minorHull_sub {x : (Fin (numParams a a' z) → ℝ) × (LowerPos n → ℝ)}
    (hx : x ∈ minSet (minorHull a a' z) (commonLin L)) :
    x ∈ convexHull ℝ (toReal '' {p | p ∈ minorPoints a a' z ∧ p ∈ TransPts L}) := by
  classical
  have hm : ∀ s ∈ (minorPoints a a' z).image toReal,
      (commonVal L (basePt L) : ℝ) ≤ commonLin L s := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    rw [commonLin_toReal]
    exact_mod_cast (minor_commonVal hn hL hA ht).1
  have hb := basePt_mem_minSet hn hL hA
  have hx1 := hx.1
  rw [minorHull, ← Finset.coe_image] at hx1
  have hxv : commonLin L x = commonVal L (basePt L) := by
    refine le_antisymm ?_ (le_of_mem_convexHull real_smul_pos _ _ hm hx1).1
    rw [← commonLin_toReal]
    exact hx.2 _ hb.1
  have := (le_of_mem_convexHull real_smul_pos _ _ hm hx1).2 hxv
  refine convexHull_mono ?_ this
  rintro s ⟨hs, hsv⟩
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
  rw [commonLin_toReal] at hsv
  exact ⟨t, ⟨ht, ((minor_commonVal hn hL hA ht).2).1 (by exact_mod_cast hsv)⟩, rfl⟩

end Counting
