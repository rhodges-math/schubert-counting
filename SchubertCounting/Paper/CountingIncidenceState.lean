module

public import SchubertCounting.Paper.CountingIncidenceSchedule

/-!
# States of the incidence update square

For each original source coordinate, the state of the update system is the
successive action of the coordinate changes on the corresponding unit column.
-/

@[expose] public section

namespace Counting.Incidence

variable {n : ℕ} {R : Type*} [Ring R]

/-- Add the prescribed multiple of the supplying coordinate to the changed coordinate. -/
def Change.act (x y : ℕ → R) (c : Change n) (v : LowerPos n → R) (e : LowerPos n) : R :=
  v e + if e = c.target then c.coefficient x y * v c.source else 0

/-- Apply the coordinate updates in their scheduled order. -/
def applyChanges (L : List (Change n)) (x y : ℕ → R) (v : LowerPos n → R) :
    LowerPos n → R :=
  L.foldl (fun u c => c.act x y u) v

/-- Appending an update applies it to the state after all preceding updates. -/
theorem applyChanges_append_single (L : List (Change n)) (c : Change n)
    (x y : ℕ → R) (v : LowerPos n → R) :
    applyChanges (L ++ [c]) x y v = c.act x y (applyChanges L x y v) := by
  rw [applyChanges, List.foldl_append]
  rfl

/-- When all supplying positions remain fixed, the contributions of the changes add. -/
theorem applyChanges_eq_sum (L : List (Change n)) (x y : ℕ → R)
    (v : LowerPos n → R) (e : LowerPos n)
    (hL : ∀ c ∈ L, ∀ d ∈ L, c.source ≠ d.target) :
    applyChanges L x y v e =
      v e + (L.map fun c => if e = c.target then c.coefficient x y * v c.source else 0).sum := by
  induction L generalizing v with
  | nil => simp [applyChanges]
  | cons c L ih =>
    change applyChanges L x y (c.act x y v) e = _
    have hh : ∀ b ∈ L, ∀ d ∈ L, b.source ≠ d.target := fun b hb d hd =>
      hL b (List.mem_cons_of_mem _ hb) d (List.mem_cons_of_mem _ hd)
    rw [ih _ hh]
    have ht : (L.map fun d => if e = d.target then d.coefficient x y *
        c.act x y v d.source else 0) =
        L.map fun d => if e = d.target then d.coefficient x y * v d.source else 0 := by
      apply List.map_congr_left
      intro d hd
      rw [Change.act, ite_eq_right (hL d (List.mem_cons_of_mem _ hd) c
        List.mem_cons_self), add_zero]
    rw [ht, Change.act, List.map_cons, List.sum_cons, add_assoc]

/-- The initial state associated with one allowed source coordinate. -/
noncomputable def sourceColumn (z : Equiv.Perm (Fin n))
    (j : Fin (Fintype.card (AllowedPos z))) : LowerPos n → R :=
  fun e => if (allowedNumber z j).val = e then 1 else 0

/-- The update-system state coincides with applying the first t changes to a source column. -/
theorem updateSystem_state {z : Equiv.Perm (Fin n)} (L : List (Change n))
    (obs : Fin (Fintype.card (AllowedPos z)) → LowerPos n) (x y : ℕ → R)
    (j : Fin (Fintype.card (AllowedPos z))) (t : ℕ) (ht : t ≤ L.length) (e : LowerPos n) :
    (updateSystem L obs).state (fun i => (L.get i).coefficient x y) t
      ((lowerNumber n).symm e) j = applyChanges (L.take t) x y (sourceColumn z j) e := by
  induction t generalizing e with
  | zero =>
    rw [UpdSystem.state, UpdSystem.prodTo, Matrix.one_mul, UpdSystem.placeMat]
    change (if (lowerNumber n).symm (allowedNumber z j).val = (lowerNumber n).symm e then
        1 else 0) = (if (allowedNumber z j).val = e then 1 else 0)
    by_cases he : (allowedNumber z j).val = e
    · rw [ite_eq_left (congrArg (lowerNumber n).symm he), ite_eq_left he]
    · rw [ite_eq_right ((lowerNumber n).symm.injective.ne he), ite_eq_right he]
  | succ t ih =>
    have h : t < L.length := ht
    rw [UpdSystem.state_succ _ _ h, List.take_succ_eq_append_getElem h,
      applyChanges_append_single]
    let c := L.get ⟨t, h⟩
    change (updateSystem L obs).state _ t ((lowerNumber n).symm e) j +
      (if (lowerNumber n).symm e = (lowerNumber n).symm c.target then c.coefficient x y *
        (updateSystem L obs).state _ t ((lowerNumber n).symm c.source) j else 0) = _
    rw [ih h.le e, ih h.le c.source]
    change _ = (c.act x y (applyChanges (L.take t) x y (sourceColumn z j))) e
    rw [Change.act]
    by_cases he : e = c.target
    · rw [ite_eq_left (congrArg (lowerNumber n).symm he), ite_eq_left he]
    · rw [ite_eq_right ((lowerNumber n).symm.injective.ne he), ite_eq_right he]

end Counting.Incidence
