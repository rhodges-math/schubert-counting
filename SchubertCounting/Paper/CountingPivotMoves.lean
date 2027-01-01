module

public import SchubertCounting.Paper.CountingOmissionReflections

/-! # Unitriangular changes of basis along pivot operations

In the proof of Corollary 4.46 the pivot valuations are moved from zero by a sequence of
operations, each a reflection `R_x` on two entries or the addition of `x` to one entry, and each
operation records a pair of tensor factors: its first factor `x` and a second factor. For a
reflection `(t₁, t₂) ↦ (t₂ - x, t₁ + x)` the second factor is the change `x + t₁ - t₂` of the
second entry; for an addition to an entry `t` it is the new entry `t + x`. If the entries start
in a subgroup `L`, every entry is an integral combination of `L` and the first factors so far,
so each second factor minus its first factor lies in `L` plus the span of the earlier first
factors. The change of basis is unitriangular over `ℤ`, and the two lists generate the same
lattice together with `L`. Modulo a subgroup containing the parameters, a sequence of
reflections only permutes the entries.
-/

@[expose] public section

namespace Counting

open AddSubgroup (closure mem_sup_left mem_sup_right subset_closure)

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V]

/-- An operation on a vector of pivot valuations: the reflection `R_x` on two entries, or the
addition of `x` to one entry. -/
inductive PivotMove (ι : Type*) where
  /-- The reflection on the entries `l` and `r`. -/
  | reflect (l r : ι)
  /-- The addition to the entry `i`. -/
  | shift (i : ι)

namespace PivotMove

/-- The vector after the operation with first factor `x`. -/
def apply : PivotMove ι → V → (ι → V) → ι → V
  | reflect l r, x, a => reflectAt l r x a
  | shift i, x, a => Function.update a i (a i + x)

/-- The second factor of the operation: the change in the second entry of a reflection, and
the new entry of an addition. -/
def increment : PivotMove ι → V → (ι → V) → V
  | reflect l r, x, a => reflectIncrement l r x a
  | shift i, x, a => a i + x

end PivotMove

/-- The vector after a sequence of operations. -/
def moveRun : List (PivotMove ι × V) → (ι → V) → ι → V
  | [], a => a
  | p :: ps, a => moveRun ps (p.1.apply p.2 a)

/-- The second factors along a sequence of operations. -/
def moveIncrements : List (PivotMove ι × V) → (ι → V) → List V
  | [], _ => []
  | p :: ps, a => p.1.increment p.2 a :: moveIncrements ps (p.1.apply p.2 a)

/-- The second factors of two sequences run one after the other. -/
theorem moveIncrements_append (ps qs : List (PivotMove ι × V)) (a : ι → V) :
    moveIncrements (ps ++ qs) a = moveIncrements ps a ++ moveIncrements qs (moveRun ps a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append, moveIncrements, moveRun, ih]

/-- Each operation records one second factor. -/
theorem length_moveIncrements (ps : List (PivotMove ι × V)) (a : ι → V) :
    (moveIncrements ps a).length = ps.length := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp only [moveIncrements, List.length_cons, ih]

/-- A list of reflections `(l, r, x)` as operations. -/
def reflectMoves (ps : List (ι × ι × V)) : List (PivotMove ι × V) :=
  ps.map fun p => (PivotMove.reflect p.1 p.2.1, p.2.2)

/-- Reflections as operations move the vector as before. -/
theorem moveRun_reflectMoves (ps : List (ι × ι × V)) (a : ι → V) :
    moveRun (reflectMoves ps) a = reflectSeq ps a := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => exact ih _

/-- Reflections as operations record their second increments. -/
theorem moveIncrements_reflectMoves (ps : List (ι × ι × V)) (a : ι → V) :
    moveIncrements (reflectMoves ps) a = reflectIncrements ps a := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    change reflectIncrement p.1 p.2.1 p.2.2 a ::
      moveIncrements (reflectMoves ps) (reflectAt p.1 p.2.1 p.2.2 a) = _
    rw [ih]
    rfl

omit [DecidableEq ι] [AddCommGroup V] in
/-- The first factors of reflections are their parameters. -/
theorem reflectMoves_firstFactors (ps : List (ι × ι × V)) :
    (reflectMoves ps).map Prod.snd = ps.map fun p => p.2.2 := by
  rw [reflectMoves, List.map_map]
  rfl

/-- Adding `δ i` to the entry `i` for each `i` in a list, in order. -/
def shiftMoves (l : List ι) (δ : ι → V) : List (PivotMove ι × V) :=
  l.map fun i => (PivotMove.shift i, δ i)

/-- Adding along a list of distinct entries adds `δ` on the list. -/
theorem moveRun_shiftMoves {l : List ι} (hl : l.Nodup) (δ a : ι → V) :
    moveRun (shiftMoves l δ) a = fun j => if j ∈ l then a j + δ j else a j := by
  induction l generalizing a with
  | nil => funext j; simp [shiftMoves, moveRun]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    change moveRun (shiftMoves l δ) (Function.update a i (a i + δ i)) = _
    rw [ih hl.2]
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hl.1]
    · simp [hj]

/-- Adding along a list of distinct entries records the new entries. -/
theorem moveIncrements_shiftMoves {l : List ι} (hl : l.Nodup) (δ a : ι → V) :
    moveIncrements (shiftMoves l δ) a = l.map fun i => a i + δ i := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    change (a i + δ i) :: moveIncrements (shiftMoves l δ) (Function.update a i (a i + δ i)) = _
    rw [ih hl.2, List.map_cons]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [Function.update_of_ne (fun h => hl.1 (by rw [← h]; exact hj))]

omit [DecidableEq ι] [AddCommGroup V] in
/-- The first factors of additions are the added values. -/
theorem shiftMoves_firstFactors (l : List ι) (δ : ι → V) :
    (shiftMoves l δ).map Prod.snd = l.map δ := by
  rw [shiftMoves, List.map_map]
  rfl

private theorem closure_cons (a : V) (l : List V) :
    closure {v | v ∈ a :: l} = closure {a} ⊔ closure {v | v ∈ l} := by
  rw [← AddSubgroup.closure_union]
  congr 1
  ext v
  simp

private theorem sup_closure_singleton_eq {L : AddSubgroup V} {a b : V} (h : b - a ∈ L) :
    L ⊔ closure {b} = L ⊔ closure {a} := by
  have key : ∀ {a b : V}, b - a ∈ L → L ⊔ closure {b} ≤ L ⊔ closure {a} := by
    intro a b h
    refine sup_le le_sup_left ((AddSubgroup.closure_le _).mpr ?_)
    intro y hy
    have hb : b = (b - a) + a := by abel
    rw [Set.mem_singleton_iff.mp hy, hb]
    exact add_mem (mem_sup_left h) (mem_sup_right (subset_closure (Set.mem_singleton a)))
  exact le_antisymm (key h) (key (by rw [← neg_sub]; exact neg_mem h))

/-- Each second factor minus its first factor lies in `L` plus the span of the earlier first
factors, when the entries start in `L`. -/
theorem moveIncrements_sub_mem (L : AddSubgroup V) (ps : List (PivotMove ι × V)) (a : ι → V)
    (ha : ∀ i, a i ∈ L) (r : ℕ) (hr : r < ps.length) :
    (moveIncrements ps a)[r]'(by rw [length_moveIncrements]; exact hr) -
        (ps.map Prod.snd)[r]'(by rw [List.length_map]; exact hr) ∈
      L ⊔ closure {v | v ∈ (ps.map Prod.snd).take r} := by
  induction ps generalizing a L r with
  | nil => exact absurd hr (Nat.not_lt_zero _)
  | cons p ps ih =>
    obtain ⟨mv, x⟩ := p
    have hstep : ∀ j, mv.apply x a j ∈ L ⊔ closure {x} := by
      have hx : x ∈ L ⊔ closure {x} := mem_sup_right (subset_closure (Set.mem_singleton x))
      intro j
      cases mv with
      | reflect l r' =>
        simp only [PivotMove.apply, reflectAt, Function.update_apply]
        split_ifs
        · exact add_mem (mem_sup_left (ha l)) hx
        · exact sub_mem (mem_sup_left (ha r')) hx
        · exact mem_sup_left (ha j)
      | shift i =>
        simp only [PivotMove.apply, Function.update_apply]
        split_ifs
        · exact add_mem (mem_sup_left (ha i)) hx
        · exact mem_sup_left (ha j)
    cases r with
    | zero =>
      refine mem_sup_left ?_
      change mv.increment x a - x ∈ L
      cases mv with
      | reflect l r' =>
        change a l + x - a r' - x ∈ L
        rw [show a l + x - a r' - x = a l - a r' by abel]
        exact sub_mem (ha l) (ha r')
      | shift i =>
        change a i + x - x ∈ L
        rw [add_sub_cancel_right]
        exact ha i
    | succ r =>
      have h := ih (L ⊔ closure {x}) (mv.apply x a) hstep r (by simpa using hr)
      simp only [moveIncrements, List.map_cons, List.getElem_cons_succ, List.take_succ_cons]
      rw [closure_cons, ← sup_assoc]
      exact h

/-- **The unitriangular change of basis.** If each entry of `β` minus the corresponding entry
of `α` lies in `L` plus the span of the earlier entries of `α`, then `α` and `β` generate the
same lattice together with `L`. -/
theorem closure_eq_of_triangular (L : AddSubgroup V) (fs ss : List V)
    (hlen : ss.length = fs.length)
    (h : ∀ r (hr : r < ss.length), ss[r] - fs[r]'(hlen ▸ hr) ∈ L ⊔ closure {v | v ∈ fs.take r}) :
    L ⊔ closure {v | v ∈ ss} = L ⊔ closure {v | v ∈ fs} := by
  induction fs generalizing ss L with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff] at hlen
    subst hlen
    rfl
  | cons a fs ih =>
    obtain _ | ⟨b, ss⟩ := ss
    · simp at hlen
    · have h0 : b - a ∈ L := by
        have := h 0 (by simp)
        simpa using this
      have ht := ih (L ⊔ closure {a}) ss (by simpa using hlen) (fun r hr => by
        have := h (r + 1) (by simpa using hr)
        rw [List.take_succ_cons, closure_cons, ← sup_assoc] at this
        simpa only [List.getElem_cons_succ] using this)
      rw [closure_cons, closure_cons, ← sup_assoc, ← sup_assoc, sup_closure_singleton_eq h0, ht]

/-- Modulo a subgroup containing `x`, the reflection `R_x` exchanges the two entries. -/
theorem reflectAt_sub_swap_mem (P : AddSubgroup V) {l r : ι} {x : V} (hx : x ∈ P)
    (a : ι → V) (j : ι) : reflectAt l r x a j - a (Equiv.swap l r j) ∈ P := by
  by_cases hjr : j = r
  · rw [hjr, reflectAt_right, Equiv.swap_apply_right, add_sub_cancel_left]
    exact hx
  · by_cases hjl : j = l
    · rw [hjl, reflectAt_left x a (fun h => hjr (hjl.trans h)), Equiv.swap_apply_left,
        sub_sub_cancel_left]
      exact neg_mem hx
    · rw [reflectAt_other x a hjl hjr, Equiv.swap_apply_of_ne_of_ne hjl hjr, sub_self]
      exact zero_mem P

/-- Modulo a subgroup containing the parameters, a sequence of reflections permutes the
entries. -/
theorem reflectSeq_sub_perm_mem (P : AddSubgroup V) (ps : List (ι × ι × V))
    (hps : ∀ p ∈ ps, p.2.2 ∈ P) (a : ι → V) :
    ∃ σ : Equiv.Perm ι, ∀ i, reflectSeq ps a i - a (σ i) ∈ P := by
  induction ps generalizing a with
  | nil => exact ⟨1, fun i => by simp [reflectSeq]⟩
  | cons p ps ih =>
    obtain ⟨σ, hσ⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      (reflectAt p.1 p.2.1 p.2.2 a)
    refine ⟨Equiv.swap p.1 p.2.1 * σ, fun i => ?_⟩
    have h2 := reflectAt_sub_swap_mem (l := p.1) (r := p.2.1) P (hps p List.mem_cons_self) a
      (σ i)
    rw [show reflectSeq (p :: ps) a i - a ((Equiv.swap p.1 p.2.1 * σ) i) =
        (reflectSeq ps (reflectAt p.1 p.2.1 p.2.2 a) i - reflectAt p.1 p.2.1 p.2.2 a (σ i)) +
          (reflectAt p.1 p.2.1 p.2.2 a (σ i) - a (Equiv.swap p.1 p.2.1 (σ i))) by
      rw [Equiv.Perm.mul_apply]
      change reflectSeq ps (reflectAt p.1 p.2.1 p.2.2 a) i - _ = _
      abel]
    exact add_mem (hσ i) h2

end Counting
