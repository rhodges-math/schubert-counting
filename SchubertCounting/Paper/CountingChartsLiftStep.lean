module

public import SchubertCounting.Paper.CountingChartsLift

/-!
# One insertion step for observations (recovery of the chart parameters)

`liftObs k i O` is the observation data `O` for the product before the insertion of `k`, read
after that insertion, whose block starts at position `i`: unchanged if the prefix length is at
most `i`, and otherwise with one more column and the row `k` adjoined to the chosen rows
(`observation_liftObs`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The observation data `O` read after the insertion of `k` with block start `i`. -/
def liftObs (k : Fin n) (i : ℕ) (O : ObsData n) : ObsData n :=
  if h : i < O.l ∧ O.l + 1 ≤ n then ⟨O.l + 1, h.2, snocRow O.R k, O.row, O.col.castSucc⟩ else O

/-- Reading after the insertion, when the prefix reaches into the block. -/
theorem liftObs_of_lt (k : Fin n) (i : ℕ) (O : ObsData n) (h : i < O.l ∧ O.l + 1 ≤ n) :
    liftObs k i O = ⟨O.l + 1, h.2, snocRow O.R k, O.row, O.col.castSucc⟩ := by
  unfold liftObs
  split_ifs
  rfl

/-- Reading after the insertion, when the prefix stops before the block. -/
theorem liftObs_of_not_lt (k : Fin n) (i : ℕ) (O : ObsData n) (h : ¬ (i < O.l ∧ O.l + 1 ≤ n)) :
    liftObs k i O = O := by
  unfold liftObs
  split_ifs
  rfl

/-- A product keeps a column on which the right factor is the identity. -/
theorem mul_apply_of_col {M N : Matrix (Fin n) (Fin n) Q} {c : Fin n}
    (hN : ∀ k, N k c = (1 : Matrix (Fin n) (Fin n) Q) k c) (r : Fin n) : (M * N) r c = M r c := by
  have : (M * N) r c = (M * (1 : Matrix (Fin n) (Fin n) Q)) r c := by
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hN k]
  rw [this, Matrix.mul_one]

/-- The prefix of `M N`, for `N` fixing the positions above `l`, is the prefix of `M` times the
top left square of `N`. -/
theorem prefixCols_mul_fixesOutside {l : ℕ} (hl : l + 1 ≤ n) (M : Matrix (Fin n) (Fin n) Q)
    {N : Matrix (Fin n) (Fin n) Q} (hN : FixesOutside l N) :
    prefixCols (M * N) (l + 1) hl = prefixCols M (l + 1) hl * topBlock l hl N := by
  ext r c
  simp only [prefixCols, topBlock, Matrix.submatrix_apply, Matrix.mul_apply, id]
  refine (Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective hl) _ _
    (fun x hx => ?_) (fun x => rfl)).symm
  have : l < x.val := by
    by_contra h
    exact hx ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩
  rw [hN _ _ (Or.inl this), Matrix.one_apply_ne (Fin.ne_of_val_ne (by simp; omega)), mul_zero]

/-- **One insertion step.** Let `G` be the identity beyond position `m` and `L` the factors of
the insertion block of `m + 1` (with invertible parameters). Observations of `G` with prefix
length at most `m + 1` and invertible square are observations of `G L` with the data
`liftObs`, again with invertible square. -/
theorem observation_liftObs (G : Matrix (Fin n) (Fin n) Q) (m : ℕ) (hm : m + 1 < n)
    (hG : FixesOutside m G) (c : ℕ) (hc : c ≤ m + 1) (cs : List Bool) (hlen : cs.length = c)
    (q : ℕ → Q) (hq : ∀ j, IsUnit (q j)) (O : ObsData n) (hOl : O.l ≤ m + 1)
    (hsq : IsUnit (prefixSquare G O.l O.hl O.R)) :
    IsUnit (prefixSquare (G * factorProd (descBlock ⟨m + 1, hm⟩ c hc) cs q)
        (liftObs ⟨m + 1, hm⟩ (m + 1 - c) O).l (liftObs ⟨m + 1, hm⟩ (m + 1 - c) O).hl
        (liftObs ⟨m + 1, hm⟩ (m + 1 - c) O).R) ∧
      observation (liftObs ⟨m + 1, hm⟩ (m + 1 - c) O)
        (G * factorProd (descBlock ⟨m + 1, hm⟩ c hc) cs q) = observation O G := by
  obtain ⟨l, hl, R, ρ, col⟩ := O
  simp only at hOl hsq
  by_cases h : m + 1 - c < l ∧ l + 1 ≤ n
  · rw [liftObs_of_lt _ _ _ h]
    obtain ⟨hil, hln⟩ := h
    simp only at hil hln ⊢
    set d := m + 1 - l with hd_def
    have hd : d ≤ c := by omega
    have hsplit := descBlock_append (⟨m + 1, hm⟩ : Fin n) c d hc hd
    have htl : (cs.take d).length = (descBlock (⟨m + 1, hm⟩ : Fin n) d (hd.trans hc)).length := by
      simp [length_descBlock, hlen]; omega
    have hpos : (⟨(⟨m + 1, hm⟩ : Fin n).val - d, by simp; omega⟩ : Fin n) = ⟨l, by omega⟩ :=
      Fin.ext (by simp [d]; omega)
    rw [hsplit, ← List.take_append_drop d cs, factorProd_append _ _ _ _ htl, ← Matrix.mul_assoc]
    set Hi := factorProd (descBlock (⟨m + 1, hm⟩ : Fin n) d (hd.trans hc)) (cs.take d) q
    set Lo := factorProd (descBlock (⟨(⟨m + 1, hm⟩ : Fin n).val - d, by simp; omega⟩ : Fin n)
      (c - d) (by simp; omega)) (cs.drop d) fun j => q (j + (cs.take d).count false)
    have hwLo : ∀ i ∈ descBlock (⟨(⟨m + 1, hm⟩ : Fin n).val - d, by simp; omega⟩ : Fin n)
        (c - d) (by simp; omega), i.val < l := fun i hi => by
      have := mem_descBlock hi; simp at this; omega
    have hLo : FixesOutside l Lo := fixesOutside_factorProd _ _ _ hwLo _
    have hHi : FixesBelow l Hi := fixesBelow_factorProd _ _ _
      (fun i hi => by have := (mem_descBlock hi).1; simp at this; omega) _
    set U : Fin n → Q := fun r => (G * Hi) r ⟨l, by omega⟩
    set A := prefixCols G l hl
    have hpre : prefixCols (G * Hi * Lo) (l + 1) hln = snocCol A U * topBlock l hln Lo := by
      rw [prefixCols_mul_fixesOutside hln _ hLo]
      congr 1
      ext r t
      induction t using Fin.lastCases with
      | last => simp only [prefixCols, Matrix.submatrix_apply, id, snocCol_last, U]; rfl
      | cast t =>
        simp only [prefixCols, Matrix.submatrix_apply, id, snocCol_castSucc, A]
        refine mul_apply_of_col (fun k => hHi _ _ (Or.inr ?_)) r
        simp
    have hA : ∀ t, A ⟨m + 1, hm⟩ t = 0 := fun t => by
      simp only [A, prefixCols, Matrix.submatrix_apply, id]
      rw [hG _ _ (Or.inl (by simp)), Matrix.one_apply_ne (Fin.ne_of_val_ne (by simp; omega))]
    have hU : IsUnit (U ⟨m + 1, hm⟩) := by
      simp only [U]
      rw [mul_apply_of_fixesOutside hG _ _ _ (by simp)]
      have := factorProd_descBlock_corner d (⟨m + 1, hm⟩ : Fin n) (hd.trans hc) (cs.take d)
        (by simp [hlen]; omega) q
      rw [hpos] at this
      have h2 : Hi ⟨m + 1, hm⟩ ⟨l, by omega⟩ = prodOmit (cs.take d) q := this
      rw [h2]
      exact isUnit_prodOmit _ hq
    obtain ⟨hsq', hsolve⟩ := solveCols_snocCol A U R ⟨m + 1, hm⟩ hA hU hsq
    obtain ⟨u, hu⟩ := isUnit_topBlock_factorProd hln _ (cs.drop d) hwLo
      fun j => q (j + (cs.take d).count false)
    have hβ : topBlock l hln Lo * (↑u⁻¹ : Matrix (Fin (l + 1)) (Fin (l + 1)) Q) = 1 := by
      rw [← hu, Units.mul_inv]
    have hβ' : (↑u⁻¹ : Matrix (Fin (l + 1)) (Fin (l + 1)) Q) * topBlock l hln Lo = 1 := by
      rw [← hu, Units.inv_mul]
    obtain ⟨hsq'', hsolve'⟩ := solveCols_mul hβ hβ' hpre hsq'
    exact ⟨hsq'', by rw [observation, prefixSolve_eq_solveCols, hsolve', hsolve]; rfl⟩
  · rw [liftObs_of_not_lt _ _ _ h]
    have hil : l ≤ m + 1 - c := by
      by_contra h'
      exact h ⟨by omega, by omega⟩
    have hpre : prefixCols (G * factorProd (descBlock ⟨m + 1, hm⟩ c hc) cs q) l hl =
        prefixCols G l hl := by
      ext r t
      simp only [prefixCols, Matrix.submatrix_apply, id]
      refine mul_apply_of_col (fun k => fixesBelow_factorProd (m + 1 - c) _ _
        (fun i hi => (mem_descBlock hi).1) q _ _ (Or.inr ?_)) r
      simp; omega
    refine ⟨?_, ?_⟩
    · change IsUnit ((prefixCols (G * factorProd (descBlock ⟨m + 1, hm⟩ c hc) cs q) l hl).submatrix
        R id)
      rw [hpre]
      exact hsq
    · change solveCols (prefixCols (G * factorProd (descBlock ⟨m + 1, hm⟩ c hc) cs q) l hl) R ρ
        col =
        solveCols (prefixCols G l hl) R ρ col
      rw [hpre]

end Counting
