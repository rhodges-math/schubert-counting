module

public import SchubertCounting.Paper.CountingOrderIncidenceSteps

/-!
# Enumerating rectangular blocks of update candidates

Division and remainder enumerate a rectangular list of blocks. The index of
a retained candidate is the index obtained by deleting the empty blocks.
-/

@[expose] public section

namespace Counting.OrderIncidenceCode

open PrimeChart

private theorem bstart_const (n m : ℕ) :
    bstart (fun _ => n) m = n * m := by
  induction m with
  | zero => simp [bstart]
  | succ m ih => rw [bstart_succ, ih, Nat.mul_succ]

private theorem bidx_const {n m t : ℕ} (hn : 0 < n) (ht : t < n * m) :
    bidx (fun _ => n) m t = t / n := by
  have ht' : t < bstart (fun _ => n) m := by rwa [bstart_const]
  obtain ⟨hl, hh⟩ := bidx_spec (fun _ => n) m t ht'
  let j := bidx (fun _ => n) m t
  change bstart (fun _ => n) j ≤ t at hl
  change t < bstart (fun _ => n) j + n at hh
  rw [bstart_const, Nat.mul_comm n j] at hl hh
  have h₁ : j ≤ t / n := (Nat.le_div_iff_mul_le hn).mpr hl
  have h₂ : t / n < j + 1 := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [Nat.add_mul] using hh)
  change j = t / n
  omega

/-- Enumerating equal-length blocks is equivalent to using division and remainder. -/
theorem rectangular_candidates {α : Type*} (n m : ℕ) (hn : 0 < n) (f : ℕ → ℕ → α) :
    ((List.range m).flatMap fun j => (List.range n).map (f j)) =
      (List.range (n * m)).map fun t => f (t / n) (t % n) := by
  rw [flatMap_range_map (fun _ => n) f m, bstart_const]
  apply List.map_congr_left
  intro t ht
  rw [bidx_const hn (List.mem_range.mp ht), bstart_const]
  have he := Nat.mod_add_div t n
  congr 1
  omega

private theorem filtered_eq_block_list {α : Type*} (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → α) (n : ℕ) :
    ((List.range n).filter fun j => decide (p j)).map f =
      (List.range n).flatMap fun j => (List.range (if p j then 1 else 0)).map fun _ => f j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.flatMap_append, ih]
    by_cases h : p n <;> simp [h]

/-- The list of retained candidates is the list read with the coded retained index. -/
theorem retained_candidates {α : Type*} (y : List Bool) (f : ℕ → α) :
    ((List.range (candidateCount y)).filter fun j => decide (keep y j)).map f =
      (List.range (changeCount y)).map fun i => f (changeKey y i) := by
  rw [filtered_eq_block_list]
  exact flatMap_range_map (keepOne y) (fun j (_ : ℕ) => f j) (candidateCount y)

end Counting.OrderIncidenceCode
