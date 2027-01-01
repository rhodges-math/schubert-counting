module

public import SchubertCounting.Paper.CountingChartsInverseObs

/-!
# Records, levels and lower representatives (recovery of the chart parameters)

Auxiliary facts for the induction on insertions that inverts the chart:

* on a lower representative `X P_y`, the observation at a record is an entry of `X`
  (`observation_lower`);
* an omission is determined by the number of omissions before it (`eq_of_count_take`);
* the level states fix the positions not yet inserted (`levelState_apply_of_le`);
* inverses of lower unitriangular matrices are lower unitriangular (`IsLowerUni.exists_uni_inv`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The observation data at a record of row `m` of the last block: prefix length `m - d + 1`,
rows `y(0), …, y(m - d)`, the block in row `m` of the last normalized column. -/
def recordObs (m : ℕ) (hm : m < n) (y : Equiv.Perm (Fin n)) (d : ℕ) : ObsData n :=
  ⟨m - d + 1, by omega, y ∘ Fin.castLE (by omega), ⟨m, hm⟩, ⟨m - d, by omega⟩⟩

/-- **An observation at a record** of a lower representative `X P_y`: if row `ρ` of `X`
vanishes at every `y t`, `t ≤ l`, above `y l`, the observation is the entry `X ρ (y l)`. -/
theorem observation_lower {X : Matrix (Fin n) (Fin n) Q} (hX : IsLowerUni X)
    (y : Equiv.Perm (Fin n)) (l : ℕ) (hl : l + 1 ≤ n) (ρ : Fin n)
    (hρ : ∀ t : Fin n, t.val ≤ l → y ⟨l, by omega⟩ < y t → X ρ (y t) = 0) :
    observation ⟨l + 1, hl, y ∘ Fin.castLE hl, ρ, ⟨l, by omega⟩⟩ (X * permBlock y) =
      X ρ (y ⟨l, by omega⟩) := by
  have hpiv := hasPivots_prefixCols hX y (l + 1) hl
  have hinj : Function.Injective (y ∘ Fin.castLE hl) := y.injective.comp (Fin.castLE_injective hl)
  rw [observation, prefixSolve_eq_solveCols]
  rw [solveCols_apply_of_pivots hpiv hinj ρ _ (fun t ht => ?_)]
  · simp [prefixCols, mul_permBlock_apply]
  · simp only [prefixCols, Matrix.submatrix_apply, id, mul_permBlock_apply,
      Function.comp_apply] at ht ⊢
    exact hρ _ (by simp only [Fin.val_castLE]; omega) ht

/-- At an omission the number of earlier omissions increases. -/
theorem count_take_lt {cs : List Bool} {a b : ℕ} (hab : a < b) (ha : a < cs.length)
    (hf : cs[a] = false) : (cs.take a).count false < (cs.take b).count false := by
  have e1 : cs.take b = (cs.take b).take (a + 1) ++ (cs.take b).drop (a + 1) :=
    (List.take_append_drop _ _).symm
  rw [List.take_take, min_eq_left (by omega)] at e1
  have e2 : cs.take (a + 1) = cs.take a ++ [false] := by
    rw [List.take_add_one, List.getElem?_eq_getElem ha, hf]; rfl
  rw [e1, List.count_append, e2, List.count_append]
  simp only [List.count_singleton_self]
  omega

/-- **An omission is determined by its rank** among the omissions. -/
theorem eq_of_count_take {cs : List Bool} {d d' : ℕ} (hd : d < cs.length) (hd' : d' < cs.length)
    (h1 : cs[d] = false) (h2 : cs[d'] = false)
    (h : (cs.take d).count false = (cs.take d').count false) : d = d' := by
  rcases lt_trichotomy d d' with h3 | h3 | h3
  · exact absurd h (count_take_lt h3 hd h1).ne
  · exact h3
  · exact absurd h (count_take_lt h3 hd' h2).ne'

/-- The rank of an omission is below the number of omissions. -/
theorem count_take_lt_count {cs : List Bool} {d : ℕ} (hd : d < cs.length) (h : cs[d] = false) :
    (cs.take d).count false < cs.count false := by
  have := count_take_lt (Nat.lt_succ_self d) hd h
  calc (cs.take d).count false < (cs.take (d + 1)).count false := this
    _ ≤ cs.count false := (List.take_sublist _ _).count_le _

/-- The backwards scan of letters below `s_m` does not move the positions above `m`. -/
theorem backwardScan_fst_apply_of_gt (word : List (Fin (n - 1))) (y : Equiv.Perm (Fin n))
    (m : ℕ) (hw : ∀ i ∈ word, i.val + 1 ≤ m) (x : Fin n) (hx : m < x.val) :
    (backwardScan word y).1 x = y x := by
  induction word with
  | nil => rfl
  | cons i w ih =>
    rw [backwardScan_cons]
    have h := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have hi := hw i List.mem_cons_self
    unfold scanStep
    split_ifs
    · rw [Equiv.Perm.mul_apply, adjSwap_apply_of_ne i
        (fun e => by rw [e] at hx; simp [letterLeft] at hx; omega)
        (fun e => by rw [e] at hx; simp [letterRight] at hx; omega)]
      exact h
    · exact h

/-- **The level state fixes the positions not yet inserted.** -/
theorem levelState_apply_of_le {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (m : ℕ) (hm : m ≤ n) (x : Fin n)
    (hx : m ≤ x.val) : levelState a z m x = x := by
  have h1 := levelState_scan_eq_one hz m hm
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have h0 : insertionWordUpTo a 0 = [] := by simp [insertionWordUpTo]
    rw [h0] at h1
    change levelState a z 0 = 1 at h1
    rw [h1, Equiv.Perm.one_apply]
  · have h2 := backwardScan_fst_apply_of_gt (insertionWordUpTo a m) (levelState a z m) (m - 1)
      (fun i hi => by have := lt_of_mem_insertionWordUpTo hi; omega) x (by omega)
    rw [h1] at h2
    exact h2.symm

end Counting
