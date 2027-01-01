module

public import SchubertCounting.Paper.CountingChartsBlock
public import SchubertCounting.Paper.CountingChartsStabilizer

/-!
# The last row of an insertion block (recovery of the chart parameters)

Let `L` be the product of the factors of Construction 2.22 along the insertion block
`s_{m-1} ⋯ s_i`. Cut the block after `d` letters, at the position `p = m - d`. The block of `L` in
row `m` and column `p` is the product `λ_p` of the parameters at the omissions among the first `d`
letters, times `1` if `p = i` or the letter `s_{p-1}` is omitted, and times `0` if it is selected
(`factorProd_descBlock_row`). In the recovery of the chart parameters these are the last blocks of
the columns `U_p` at the starts of the records; `λ_j = λ_{j+1} q_j` at an omission.
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- `1` if the list is empty or starts with an omission, `0` if it starts with a selection. -/
def diagFactor : List Bool → Q
  | [] => 1
  | false :: _ => 1
  | true :: _ => 0

/-- A descending block splits after `d` letters. -/
theorem descBlock_append (m : Fin n) (c d : ℕ) (hc : c ≤ m.val) (hd : d ≤ c) :
    descBlock m c hc = descBlock m d (hd.trans hc) ++
      descBlock (⟨m.val - d, by omega⟩ : Fin n) (c - d) (by simp; omega) := by
  apply List.ext_getElem
  · simp [length_descBlock]; omega
  · intro k h1 h2
    rw [List.getElem_append]
    simp only [descBlock, List.getElem_ofFn, List.length_ofFn]
    split_ifs with h
    · rfl
    · ext; simp; omega

/-- The letters of a descending block `s_{m-1} ⋯ s_{m-c}` lie between `m - c` and `m - 1`. -/
theorem mem_descBlock {m : Fin n} {c : ℕ} {hc : c ≤ m.val} {i : Fin (n - 1)}
    (hi : i ∈ descBlock m c hc) : m.val - c ≤ i.val ∧ i.val < m.val := by
  simp only [descBlock, List.mem_ofFn] at hi
  obtain ⟨t, rfl⟩ := hi
  simp only
  omega

/-- The diagonal block at the top of an insertion block is `diagFactor` of its choices. -/
theorem factorProd_descBlock_diag (p : Fin n) (e : ℕ) (he : e ≤ p.val) (cs : List Bool)
    (hlen : cs.length = e) (q : ℕ → Q) :
    factorProd (descBlock p e he) cs q p p = diagFactor cs := by
  cases e with
  | zero =>
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    simp [descBlock, factorProd, diagFactor]
  | succ e =>
    obtain ⟨b, cs, rfl⟩ : ∃ b cs', cs = b :: cs' := by
      cases cs with
      | nil => simp at hlen
      | cons b cs' => exact ⟨b, cs', rfl⟩
    set p' : Fin n := ⟨p.val - 1, by omega⟩
    have hR : letterRight (⟨p.val - 1, by omega⟩ : Fin (n - 1)) = p := by
      ext; simp [letterRight]; omega
    have hL : letterLeft (⟨p.val - 1, by omega⟩ : Fin (n - 1)) = p' := rfl
    have hfix := fixesOutside_factorProd (Q := Q) (p.val - 1) (descBlock p' e (by simp [p']; omega))
      cs (fun i hi => by have := mem_descBlock hi; simp [p'] at this; omega)
    have hpp' : p' ≠ p := by simp [Fin.ext_iff, p']; omega
    rw [descBlock_succ p e he]
    cases b
    · simp only [factorProd, diagFactor]
      rw [hR, hL, shear, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
        Matrix.single_mul_apply_same, hfix _ _ _ (Or.inl (by omega)),
        hfix _ _ _ (Or.inr (by omega)), Matrix.one_apply_eq, Matrix.one_apply_ne hpp', mul_zero,
        add_zero]
    · simp only [factorProd, diagFactor]
      have hsw : adjSwap (⟨p.val - 1, by omega⟩ : Fin (n - 1)) = Equiv.swap p' p := by
        rw [adjSwap, hL, hR]
      rw [permBlock_mul_apply, hsw, Equiv.symm_swap, Equiv.swap_apply_right,
        hfix _ _ _ (Or.inr (by omega)), Matrix.one_apply_ne hpp']

/-- **The last row of an insertion block.** In the product of the factors of Construction 2.22 along
`s_{m-1} ⋯ s_{m-c}`, the block in row `m` and column `m - d`, `d ≤ c`, is the product of the
parameters at the omissions among the first `d` letters, times `diagFactor` of the remaining
choices. -/
theorem factorProd_descBlock_row (m : Fin n) (c d : ℕ) (hc : c ≤ m.val) (hd : d ≤ c)
    (cs : List Bool) (hlen : cs.length = c) (q : ℕ → Q) :
    factorProd (descBlock m c hc) cs q m ⟨m.val - d, by omega⟩ =
      prodOmit (cs.take d) q * diagFactor (cs.drop d) := by
  set p : Fin n := ⟨m.val - d, by omega⟩
  have hsplit := descBlock_append m c d hc hd
  have htl : (cs.take d).length = (descBlock m d (hd.trans hc)).length := by
    simp [length_descBlock, hlen]; omega
  rw [hsplit, ← List.take_append_drop d cs, factorProd_append _ _ _ _ htl, List.take_append_drop]
  set Hi := factorProd (descBlock m d (hd.trans hc)) (cs.take d) q
  set Lo := factorProd (descBlock p (c - d) (by simp [p]; omega)) (cs.drop d)
    fun j => q (j + (cs.take d).count false)
  have hHi : FixesBelow (m.val - d) Hi := fixesBelow_factorProd _ _ _
    (fun i hi => (mem_descBlock hi).1) _
  have hLo : FixesOutside (m.val - d) Lo := fixesOutside_factorProd _ _ _
    (fun i hi => by have := mem_descBlock hi; simp [p] at this; omega) _
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · have h1 : Hi m p = prodOmit (cs.take d) q :=
      factorProd_descBlock_corner d m (hd.trans hc) _ (by simp [hlen]; omega) q
    have h2 : Lo p p = diagFactor (cs.drop d) :=
      factorProd_descBlock_diag p (c - d) _ _ (by simp [hlen]) _
    rw [h1, h2]
  · intro k _ hkp
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkp) with h | h
    · rw [hHi _ _ (Or.inr h), Matrix.one_apply_ne (by intro e; subst e; simp [p] at h; omega),
        zero_mul]
    · rw [hLo _ _ (Or.inl h), Matrix.one_apply_ne (Fin.ne_of_val_ne (by simp [p] at h ⊢; omega)),
        mul_zero]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- Below the start `m - c` of an insertion block its last row vanishes. -/
theorem factorProd_descBlock_row_lt (m : Fin n) (c : ℕ) (hc : c ≤ m.val) (cs : List Bool)
    (q : ℕ → Q) (p : Fin n) (hp : p.val < m.val - c) :
    factorProd (descBlock m c hc) cs q m p = 0 := by
  rw [fixesBelow_factorProd (m.val - c) _ _ (fun i hi => (mem_descBlock hi).1) q _ _ (Or.inr hp),
    Matrix.one_apply_ne (by intro e; subst e; omega)]

/-- Right multiplication by a matrix fixing the positions above `l` keeps a row `m > l`. -/
theorem mul_apply_of_fixesOutside {G : Matrix (Fin n) (Fin n) Q} {l : ℕ} (hG : FixesOutside l G)
    (L : Matrix (Fin n) (Fin n) Q) (m c : Fin n) (hm : l < m.val) : (G * L) m c = L m c := by
  have : (G * L) m c = ((1 : Matrix (Fin n) (Fin n) Q) * L) m c := by
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hG m k (Or.inl hm)]
  rw [this, Matrix.one_mul]

end Counting
