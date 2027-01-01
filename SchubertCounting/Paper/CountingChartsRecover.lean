module

public import SchubertCounting.Paper.CountingChartsLevels

/-!
# Recovering the parameters from prefix solves

Helper facts for the recovery of the chart parameters: the products `λ_p` of the parameters at the
omissions (`prodOmit_take_succ`; left division recovers the parameters), the position of the `k`th
omission, the next record, and the invertibility of the squares on the pivot rows.
-/

@[expose] public section

namespace Counting

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- One more letter multiplies `λ` by the parameter at an omission. -/
theorem prodOmit_take_succ (cs : List Bool) (q : ℕ → Q) (d : ℕ) (hd : d < cs.length) :
    prodOmit (cs.take (d + 1)) q =
      prodOmit (cs.take d) q * if cs[d] then 1 else q ((cs.take d).count false) := by
  induction cs generalizing d q with
  | nil => simp at hd
  | cons b cs ih =>
    cases d with
    | zero => cases b <;> simp [prodOmit]
    | succ d =>
      have hd' : d < cs.length := by simpa using hd
      cases b
      · simp only [List.take_succ_cons, prodOmit, List.getElem_cons_succ]
        rw [ih _ d hd', mul_assoc]
        simp
      · simp only [List.take_succ_cons, prodOmit, List.getElem_cons_succ]
        rw [ih _ d hd']
        simp

/-- The `k`th omission sits at some index `d`. -/
theorem exists_index_of_count (cs : List Bool) (k : ℕ) (hk : k < cs.count false) :
    ∃ d, ∃ hd : d < cs.length, cs[d] = false ∧ (cs.take d).count false = k := by
  induction cs generalizing k with
  | nil => simp at hk
  | cons b cs ih =>
    cases b
    · cases k with
      | zero => exact ⟨0, by simp, rfl, by simp⟩
      | succ k =>
        obtain ⟨d, hd, h1, h2⟩ := ih k (by simp at hk; omega)
        exact ⟨d + 1, by simpa using hd, by simpa using h1, by simp [h2]⟩
    · obtain ⟨d, hd, h1, h2⟩ := ih k (by simpa [List.count_cons] using hk)
      exact ⟨d + 1, by simpa using hd, by simpa using h1, by simpa [List.count_cons] using h2⟩

/-- **The next record.** After an index `d` there is a first index `e` that ends the choices or
is an omission; `λ` does not change between `d + 1` and `e`. -/
theorem exists_next_record (cs : List Bool) :
    ∀ t d, cs.length - d = t + 1 → ∃ e, d < e ∧ e ≤ cs.length ∧
      (e = cs.length ∨ ∃ he : e < cs.length, cs[e] = false) ∧
      ∀ q : ℕ → Q, prodOmit (cs.take e) q = prodOmit (cs.take (d + 1)) q := by
  intro t
  induction t with
  | zero => intro d hd; exact ⟨d + 1, by omega, by omega, Or.inl (by omega), fun _ => rfl⟩
  | succ t ih =>
    intro d hd
    have hd1 : d + 1 < cs.length := by omega
    by_cases hb : cs[d + 1] = false
    · exact ⟨d + 1, by omega, by omega, Or.inr ⟨hd1, hb⟩, fun _ => rfl⟩
    · obtain ⟨e, h1, h2, h3, h4⟩ := ih (d + 1) (by omega)
      refine ⟨e, by omega, h2, h3, fun q => ?_⟩
      rw [h4, prodOmit_take_succ cs q (d + 1) hd1]
      simp at hb
      simp [hb]

/-- The squares of the product on the pivot rows are invertible. -/
theorem isUnit_prefixSquare_scan (word : List (Fin (n - 1))) (y : Equiv.Perm (Fin n))
    (hy : (backwardScan word y).1 = 1) (q : ℕ → Q) (l : ℕ) (hl : l ≤ n) :
    IsUnit (prefixSquare (factorProd word (backwardScan word y).2 q) l hl
      (y ∘ Fin.castLE hl)) := by
  obtain ⟨X, hX, hG⟩ := factorProd_scan_eq word y hy q
  rw [hG]
  exact isUnit_square_of_hasPivots (hasPivots_prefixCols hX y l hl)
    (y.injective.comp (Fin.castLE_injective hl))

/-- Reading after an insertion adds at most one column. -/
theorem liftObs_l_le (k : Fin n) (i : ℕ) (O : ObsData n) : (liftObs k i O).l ≤ O.l + 1 := by
  unfold liftObs
  split_ifs <;> simp

end Counting
