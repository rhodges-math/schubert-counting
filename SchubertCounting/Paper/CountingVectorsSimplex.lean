module

public import SchubertCounting.Paper.CountingVectorsTransversalExp
public import SchubertCounting.Paper.CountingVectorsFace

/-!
# The face of a consistent label

For a consistent label `L` (Definition 2.38, independent strictly Monge `ω`), with values `W`:
* `minFace W ω`: the face of `𝓟` on which `kW − χω` takes its least value in the
  lexicographic order of `ℝ^N`;
* **Transversal points**: its vertices are exactly the transversal points
  `(k_0 + ∑_{e ∈ I} α_e, 1_I)`, `I` a transversal of `L`.
* the single replacements `I_e = J − j(e) + e` are transversals, with points
  `(k_0 + α_e, 1_{I_e})` (`transPoint_replaceSet`).
-/

@[expose] public section

namespace Counting

open MvPolynomial

variable {n b : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- **The face of `𝓟` minimizing `kW − χω`** in the lexicographic order. -/
def minFace (W : Fin (numParams a a' z) → Fin b → ℚ) (ω : LowerPos n → Fin b → ℚ) :
    Set ((Fin (numParams a a' z) → ℝ) × (LowerPos n → ℝ)) :=
  {x | x ∈ minorHull a a' z ∧ ∀ y ∈ minorHull a a' z, hullVal W ω x ≤ hullVal W ω y}

/-- In the lexicographic order of `ℝ^N`, positive multiples of positive vectors are positive. -/
theorem lex_smul_pos (c : ℝ) (v : Lex (Fin b → ℝ)) (hc : 0 < c) (hv : 0 < v) : 0 < c • v := by
  obtain ⟨i, hi, hlt⟩ := hv
  refine ⟨i, fun j hj => ?_, ?_⟩
  · have := hi j hj
    change (0 : ℝ) = v j at this
    change (0 : ℝ) = c * v j
    rw [← this, mul_zero]
  · have := hlt
    change (0 : ℝ) < v i at this
    change (0 : ℝ) < c * v i
    exact mul_pos hc this

variable {a a' z} {d : ℕ}

/-- The linear functional `x ↦ ∑_{e ∈ I} x_e − ∑_{e ∉ I} x_e` on the `χ`-coordinates; on indicator
rows it is maximal exactly at `1_I`. -/
noncomputable def indicatorTest (s : Finset (LowerPos n)) :
    ((Fin d → ℝ) × (LowerPos n → ℝ)) →ₗ[ℝ] ℝ where
  toFun x := ∑ e, (if e ∈ s then (1 : ℝ) else -1) * x.2 e
  map_add' x y := by simp only [Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring

/-- The test separates `1_I` from every other indicator row. -/
theorem indicatorTest_lt (s s' : Finset (LowerPos n)) (h : s' ≠ s) (k k' : Fin d → ℤ) :
    indicatorTest s (toReal (k', indicator s')) < indicatorTest s (toReal (k, indicator s)) := by
  simp only [indicatorTest, LinearMap.coe_mk, AddHom.coe_mk, toReal]
  have hle : ∀ e ∈ Finset.univ, (if e ∈ s then (1 : ℝ) else -1) * ((indicator s' e : ℤ) : ℝ) ≤
      (if e ∈ s then (1 : ℝ) else -1) * ((indicator s e : ℤ) : ℝ) := fun e _ => by
    by_cases he : e ∈ s <;> by_cases he' : e ∈ s' <;> simp [indicator, he, he']
  obtain ⟨e, he⟩ : ∃ e, ¬ (e ∈ s' ↔ e ∈ s) := by
    by_contra hc
    exact h (Finset.ext fun e => not_not.1 (not_exists.1 hc e))
  refine Finset.sum_lt_sum hle ⟨e, Finset.mem_univ _, ?_⟩
  by_cases hs : e ∈ s <;> by_cases hs' : e ∈ s' <;> simp_all [indicator]

variable {ω : LowerPos n → Fin b → ℚ} {L : Label n (numParams a a' z)}

/-- **The single replacement** `I_e = J − j(e) + e`. -/
noncomputable def replaceSet (z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z))
    (e : LowerPos n) : Finset (LowerPos n) :=
  insert e ((Finset.univ.image (anchorRows z L)).erase (L.anchor e))

variable (hL : L.IsLabel z)
include hL

/-- The anchors are the positions of `J`. -/
theorem mem_anchors_iff {e : LowerPos n} :
    e ∈ Finset.univ.image (anchorRows z L) ↔ L.anchor e = e := by
  constructor
  · intro he
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 he
    exact anchor_anchorRows hL.card_anchor g
  · intro he
    obtain ⟨f, hf⟩ := exists_anchorRows hL.card_anchor he
    exact Finset.mem_image.2 ⟨f, Finset.mem_univ _, hf⟩

/-- A single replacement is a transversal. -/
theorem isTransversal_replaceSet (e : LowerPos n) : IsTransversal L (replaceSet z L e) := by
  intro j hj
  by_cases hje : j = L.anchor e
  · subst hje
    refine ⟨e, ⟨Finset.mem_insert_self _ _, rfl⟩, ?_⟩
    rintro e' ⟨he', hej⟩
    rcases Finset.mem_insert.1 he' with h | h
    · exact h
    · obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 h
      exact absurd (((mem_anchors_iff hL).1 hmem).symm.trans hej) hne
  · refine ⟨j, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hje,
      (mem_anchors_iff hL).2 hj⟩), hj⟩, ?_⟩
    rintro e' ⟨he', hej⟩
    rcases Finset.mem_insert.1 he' with h | h
    · subst h
      exact absurd hej.symm hje
    · rw [← hej, ((mem_anchors_iff hL).1 (Finset.mem_erase.1 h).2)]

/-- The point of the single replacement at a nonanchor `e` is
`(k_0 + α_e, 1_{I_e})`. -/
theorem transPoint_replaceSet {e : LowerPos n} (he : L.anchor e ≠ e) :
    transPoint a a' z ω L (replaceSet z L e) =
      (baseExp a a' z ω L + L.row e, indicator (replaceSet z L e)) := by
  have hnot : e ∉ (Finset.univ.image (anchorRows z L)).erase (L.anchor e) := fun h =>
    he ((mem_anchors_iff hL).1 (Finset.mem_erase.1 h).2)
  rw [transPoint, replaceSet, Finset.sum_insert hnot, Finset.sum_eq_zero fun e' he' => ?_,
    add_zero]
  exact hL.row_anchor _ ((mem_anchors_iff hL).1 (Finset.mem_erase.1 he').2)

variable (hA : IsConsistent a a' z ω L) (hω : LinearIndependent ℚ ω)
include hA hω

end Counting
