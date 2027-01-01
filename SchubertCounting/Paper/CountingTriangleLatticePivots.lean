module

public import SchubertCounting.Paper.CountingSpanChartTensor

/-! # Integral changes of generators along the three pivot paths -/

@[expose] public section

namespace Counting

variable {ι V : Type*} [AddCommGroup V]

/-- A single omission updates a pair of pivots by the two increment rules. -/
structure PivotExchange (a b : ι → V) (ξ η : V) where
  /-- First pivot position. -/
  left : ι
  /-- Second pivot position. -/
  right : ι
  /-- The positions are distinct. -/
  distinct : left ≠ right
  /-- The first pivot after the reflected update. -/
  left_xi : b left = a right - ξ
  /-- The second pivot after the reflected update. -/
  right_xi : b right = a left + ξ
  /-- The first pivot after the difference update. -/
  left_eta : b left = a left - η
  /-- The second pivot after the difference update. -/
  right_eta : b right = a right + η
  /-- All other pivot positions are unchanged. -/
  fixed : ∀ j, j ≠ left → j ≠ right → b j = a j

namespace PivotExchange

variable {a b : ι → V} {ξ η : V} {S : AddSubgroup V}

/-- The two ends exchange roles by reversing the difference increment. -/
def reverse (e : PivotExchange a b ξ η) : PivotExchange b a ξ (-η) where
  left := e.left
  right := e.right
  distinct := e.distinct
  left_xi := by rw [e.right_xi, add_sub_cancel_right]
  right_xi := by rw [e.left_xi, sub_add_cancel]
  left_eta := by rw [e.left_eta, sub_neg_eq_add, sub_add_cancel]
  right_eta := by rw [e.right_eta, ← sub_eq_add_neg, add_sub_cancel_right]
  fixed j hl hr := (e.fixed j hl hr).symm

/-- Either increment and the initial pivots recover both increments and the final pivots
inside any additive subgroup containing the given values. -/
theorem forward_mem (e : PivotExchange a b ξ η) (ha : ∀ j, a j ∈ S)
    (h : ξ ∈ S ∨ η ∈ S) : (∀ j, b j ∈ S) ∧ ξ ∈ S ∧ η ∈ S := by
  have hb (hl : b e.left ∈ S) (hr : b e.right ∈ S) (j) : b j ∈ S := by
    by_cases hleft : j = e.left
    · exact hleft ▸ hl
    by_cases hright : j = e.right
    · exact hright ▸ hr
    rw [e.fixed j hleft hright]
    exact ha j
  rcases h with hξ | hη
  · have hbl : b e.left ∈ S := e.left_xi.symm ▸ S.sub_mem (ha e.right) hξ
    have hbr : b e.right ∈ S := e.right_xi.symm ▸ S.add_mem (ha e.left) hξ
    refine ⟨hb hbl hbr, hξ, ?_⟩
    have hηeq : η = a e.left - b e.left := by rw [e.left_eta, sub_sub_cancel]
    rw [hηeq]
    exact S.sub_mem (ha e.left) hbl
  · have hbl : b e.left ∈ S := e.left_eta.symm ▸ S.sub_mem (ha e.left) hη
    have hbr : b e.right ∈ S := e.right_eta.symm ▸ S.add_mem (ha e.right) hη
    refine ⟨hb hbl hbr, ?_, hη⟩
    have hξeq : ξ = a e.right - b e.left := by rw [e.left_xi, sub_sub_cancel]
    rw [hξeq]
    exact S.sub_mem (ha e.right) hbl

/-- The membership also follows from the final pivots. -/
theorem backward_mem (e : PivotExchange a b ξ η) (hb : ∀ j, b j ∈ S)
    (h : ξ ∈ S ∨ η ∈ S) : (∀ j, a j ∈ S) ∧ ξ ∈ S ∧ η ∈ S := by
  have h' : ξ ∈ S ∨ -η ∈ S := h.imp id S.neg_mem
  obtain ⟨ha, hξ, hη⟩ := e.reverse.forward_mem hb h'
  exact ⟨ha, hξ, S.neg_mem_iff.mp hη⟩

end PivotExchange

/-- The two lists of increments along a fixed sequence of omission steps. -/
inductive PivotTrace : (ι → V) → (ι → V) → List V → List V → Prop
  | nil (a : ι → V) : PivotTrace a a [] []
  | cons {a b c : ι → V} {ξ η : V} {p q : List V} :
      PivotExchange a b ξ η → PivotTrace b c p q → PivotTrace a c (ξ :: p) (η :: q)

namespace PivotTrace

variable {a b : ι → V} {p q : List V} {S : AddSubgroup V}

private theorem head_tail_mem {ξ η : V} (h : (∀ v ∈ ξ :: p, v ∈ S) ∨
    (∀ v ∈ η :: q, v ∈ S)) :
    (ξ ∈ S ∨ η ∈ S) ∧ ((∀ v ∈ p, v ∈ S) ∨ (∀ v ∈ q, v ∈ S)) := by
  rcases h with h | h
  · exact ⟨.inl (h _ List.mem_cons_self), .inl fun v hv => h v (List.mem_cons_of_mem _ hv)⟩
  · exact ⟨.inr (h _ List.mem_cons_self), .inr fun v hv => h v (List.mem_cons_of_mem _ hv)⟩

/-- Forward propagation uses the initial pivots and either complete increment list. -/
theorem forward_mem (t : PivotTrace a b p q) (ha : ∀ j, a j ∈ S)
    (h : (∀ v ∈ p, v ∈ S) ∨ (∀ v ∈ q, v ∈ S)) :
    (∀ j, b j ∈ S) ∧ (∀ v ∈ p, v ∈ S) ∧ (∀ v ∈ q, v ∈ S) := by
  induction t with
  | nil => simpa using ha
  | cons e _ ih =>
      obtain ⟨hh, ht⟩ := head_tail_mem h
      obtain ⟨hmid, hξ, hη⟩ := e.forward_mem ha hh
      obtain ⟨hb, hp, hq⟩ := ih hmid ht
      simpa only [List.forall_mem_cons] using ⟨hb, ⟨hξ, hp⟩, hη, hq⟩

/-- Backward propagation uses the final pivots and either complete increment list. -/
theorem backward_mem (t : PivotTrace a b p q) (hb : ∀ j, b j ∈ S)
    (h : (∀ v ∈ p, v ∈ S) ∨ (∀ v ∈ q, v ∈ S)) :
    (∀ j, a j ∈ S) ∧ (∀ v ∈ p, v ∈ S) ∧ (∀ v ∈ q, v ∈ S) := by
  induction t with
  | nil => simpa using hb
  | cons e _ ih =>
      obtain ⟨hh, ht⟩ := head_tail_mem h
      obtain ⟨hmid, hp, hq⟩ := ih hb ht
      obtain ⟨ha, hξ, hη⟩ := e.backward_mem hmid hh
      simpa only [List.forall_mem_cons] using ⟨ha, ⟨hξ, hp⟩, hη, hq⟩

end PivotTrace

/-- The integral span of the three increment lists and a diagonal. -/
def triangleGenerators (p q r : List V) (v : ι → V) : AddSubgroup V :=
  chartIntegralSpan (p ++ q ++ r) ⊔ AddSubgroup.closure (Set.range v)

private theorem triangleGenerators_le {p q r : List V} {v : ι → V} {S : AddSubgroup V} :
    triangleGenerators p q r v ≤ S ↔
      (∀ x ∈ p, x ∈ S) ∧ (∀ x ∈ q, x ∈ S) ∧ (∀ x ∈ r, x ∈ S) ∧ (∀ i, v i ∈ S) := by
  rw [triangleGenerators, sup_le_iff, chartIntegralSpan, AddSubgroup.closure_le,
    AddSubgroup.closure_le, Set.range_subset_iff]
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨fun _ hx => h (List.mem_append_left _ (List.mem_append_left _ hx)),
      fun _ hx => h (List.mem_append_left _ (List.mem_append_right _ hx)),
      fun _ hx => h (List.mem_append_right _ hx), hv⟩
  · rintro ⟨hp, hq, hr, hv⟩
    refine ⟨fun x hx => ?_, hv⟩
    change x ∈ p ++ q ++ r at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hp x hx
    · exact hq x hx
    · exact hr x hx

/-- Propagation along the three flag paths identifies each tensor factor lattice with
the lattice of omission values and the permuted opposite diagonal. -/
theorem triangle_generators_eq {x y z x' y' z' : List V}
    {δ endF endG startFH oppDiag : ι → V}
    (G : PivotTrace (fun _ => 0) endG y y') (F : PivotTrace startFH endF x x')
    (H : PivotTrace startFH oppDiag z z') (hδ : ∀ i, endF i = δ i + endG i) :
    triangleGenerators x y z δ = triangleGenerators x y z oppDiag ∧
      triangleGenerators (x'.map Neg.neg) y' z' endF =
        triangleGenerators x y z oppDiag := by
  have fromOmissions {S : AddSubgroup V} (hx : ∀ v ∈ x, v ∈ S)
      (hy : ∀ v ∈ y, v ∈ S) (hz : ∀ v ∈ z, v ∈ S) (hl : ∀ i, oppDiag i ∈ S) :
      (∀ i, δ i ∈ S) ∧ (∀ i, endF i ∈ S) ∧
        (∀ v ∈ x'.map Neg.neg, v ∈ S) ∧ (∀ v ∈ y', v ∈ S) ∧ (∀ v ∈ z', v ∈ S) := by
    obtain ⟨hg, _, hy'⟩ := G.forward_mem (fun _ => S.zero_mem) (.inl hy)
    obtain ⟨hstart, _, hz'⟩ := H.backward_mem hl (.inl hz)
    obtain ⟨hf, _, hx'⟩ := F.forward_mem hstart (.inl hx)
    refine ⟨fun i => ?_, hf, ?_, hy', hz'⟩
    · have he : δ i = endF i - endG i := by rw [hδ i, add_sub_cancel_right]
      exact he.symm ▸ S.sub_mem (hf i) (hg i)
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact S.neg_mem (hx' u hu)
  constructor
  · apply le_antisymm
    · apply triangleGenerators_le.mpr
      obtain ⟨hx, hy, hz, hl⟩ := triangleGenerators_le.mp (le_refl
        (triangleGenerators x y z oppDiag))
      exact ⟨hx, hy, hz, (fromOmissions hx hy hz hl).1⟩
    · apply triangleGenerators_le.mpr
      obtain ⟨hx, hy, hz, hd⟩ := triangleGenerators_le.mp (le_refl
        (triangleGenerators x y z δ))
      obtain ⟨hg, _, _⟩ := G.forward_mem (fun _ => AddSubgroup.zero_mem _) (.inl hy)
      have hf (i) : endF i ∈ triangleGenerators x y z δ := (hδ i).symm ▸
        (triangleGenerators x y z δ).add_mem (hd i) (hg i)
      obtain ⟨hstart, _, _⟩ := F.backward_mem hf (.inl hx)
      exact ⟨hx, hy, hz, (H.forward_mem hstart (.inl hz)).1⟩
  · apply le_antisymm
    · apply triangleGenerators_le.mpr
      obtain ⟨hx, hy, hz, hl⟩ := triangleGenerators_le.mp (le_refl
        (triangleGenerators x y z oppDiag))
      obtain ⟨_, hf, hx', hy', hz'⟩ := fromOmissions hx hy hz hl
      exact ⟨hx', hy', hz', hf⟩
    · apply triangleGenerators_le.mpr
      let S := triangleGenerators (x'.map Neg.neg) y' z' endF
      obtain ⟨hx', hy', hz', hf⟩ := triangleGenerators_le.mp (le_refl S)
      have hx (v) (hv : v ∈ x') : v ∈ S :=
        S.neg_mem_iff.mp (hx' (-v) (List.mem_map_of_mem hv))
      obtain ⟨_, hy, _⟩ := G.forward_mem (fun _ => S.zero_mem) (.inr hy')
      obtain ⟨hstart, hx, _⟩ := F.backward_mem hf (.inr hx)
      obtain ⟨hl, hz, _⟩ := H.forward_mem hstart (.inr hz')
      exact ⟨hx, hy, hz, hl⟩

end Counting
