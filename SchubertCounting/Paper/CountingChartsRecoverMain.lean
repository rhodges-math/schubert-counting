module

public import SchubertCounting.Paper.CountingChartsRecover

/-!
# The parameters are quotients of observations

**Recovery of the parameters** (`chartMatrix_recover`): for `z ≤ a`, each parameter `q_j` of
the chart is `O₁⁻¹ O₂` for two observations `O₁, O₂` of prefix solves, with `O₁`
invertible. The observation data depend only on `a, z, j`, and the identity holds for every
representative `X(q) P_z b`, `b ∈ B⁺`, of the flag, with all parameters invertible, over every ring
of blocks.

The proof is an induction on the insertions (`levelProduct_recover`). The
parameters of the last insertion are read at the starts of the records
(`solveCols_level`, `exists_next_record`); those of the shorter product are read after the last
insertion with the last row adjoined (`observation_liftObs`).
-/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- **Induction on the insertions.** Every parameter of the product before `m` is `O₁⁻¹ O₂` for
observations of prefix solves of length at most `m` with invertible squares. -/
theorem levelProduct_recover {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (m : ℕ) (hm : m ≤ n) (j : ℕ)
    (hj : j < (levelChoices a z m).count false) :
    ∃ O₁ O₂ : ObsData n, O₁.l ≤ m ∧ O₂.l ≤ m ∧ ∀ q : ℕ → Q, (∀ i, IsUnit (q i)) →
      IsUnit (prefixSquare (levelProduct a z m q) O₁.l O₁.hl O₁.R) ∧
      IsUnit (prefixSquare (levelProduct a z m q) O₂.l O₂.hl O₂.R) ∧
      IsUnit (observation O₁ (levelProduct a z m q)) ∧
      q j = Ring.inverse (observation O₁ (levelProduct a z m q)) *
        observation O₂ (levelProduct a z m q) := by
  induction m generalizing j with
  | zero => simp [levelChoices, insertionWordUpTo, backwardScan] at hj
  | succ m ih =>
    have hmn : m < n := by omega
    rw [levelChoices_succ a z m hmn, List.count_append] at hj
    set y := levelState a z (m + 1)
    set c := m - insertPos a ⟨m, hmn⟩
    set csb := (backwardScan (insertionBlock a ⟨m, hmn⟩) y).2
    have hlenb : csb.length = c := by
      rw [length_backwardScan]
      exact length_descBlock _ _ _
    by_cases hj' : j < (levelChoices a z m).count false
    · -- a parameter of the shorter product
      obtain ⟨O₁, O₂, h1, h2, hO⟩ := ih (by omega) j hj'
      cases m with
      | zero => simp [levelChoices, insertionWordUpTo, backwardScan] at hj'
      | succ m' =>
        refine ⟨liftObs ⟨m' + 1, hmn⟩ (m' + 1 - c) O₁, liftObs ⟨m' + 1, hmn⟩ (m' + 1 - c) O₂,
          (liftObs_l_le _ _ _).trans (by omega), (liftObs_l_le _ _ _).trans (by omega),
          fun q hq => ?_⟩
        obtain ⟨s1, s2, u1, e⟩ := hO q hq
        have hG : FixesOutside m' (levelProduct a z (m' + 1) q) :=
          fixesOutside_factorProd _ _ _
            (fun i hi => by have := lt_of_mem_insertionWordUpTo hi; omega) q
        have hq' : ∀ i, IsUnit ((fun j => q (j + (levelChoices a z (m' + 1)).count false)) i) :=
          fun i => hq _
        obtain ⟨t1, e1⟩ := observation_liftObs (levelProduct a z (m' + 1) q) m' hmn hG c
          (Nat.sub_le _ _) csb hlenb _ hq' O₁ h1 s1
        obtain ⟨t2, e2⟩ := observation_liftObs (levelProduct a z (m' + 1) q) m' hmn hG c
          (Nat.sub_le _ _) csb hlenb _ hq' O₂ h2 s2
        have t1' : IsUnit (prefixSquare (levelProduct a z (m' + 1 + 1) q)
            (liftObs ⟨m' + 1, hmn⟩ (m' + 1 - c) O₁).l (liftObs ⟨m' + 1, hmn⟩ (m' + 1 - c) O₁).hl
            (liftObs ⟨m' + 1, hmn⟩ (m' + 1 - c) O₁).R) := by
          rw [levelProduct_succ a z (m' + 1) hmn q]; exact t1
        have t2' : IsUnit (prefixSquare (levelProduct a z (m' + 1 + 1) q)
            (liftObs ⟨m' + 1, hmn⟩ (m' + 1 - c) O₂).l (liftObs ⟨m' + 1, hmn⟩ (m' + 1 - c) O₂).hl
            (liftObs ⟨m' + 1, hmn⟩ (m' + 1 - c) O₂).R) := by
          rw [levelProduct_succ a z (m' + 1) hmn q]; exact t2
        have e1' : observation (liftObs ⟨m' + 1, hmn⟩ (m' + 1 - c) O₁)
            (levelProduct a z (m' + 1 + 1) q) = observation O₁ (levelProduct a z (m' + 1) q) := by
          rw [levelProduct_succ a z (m' + 1) hmn q]; exact e1
        have e2' : observation (liftObs ⟨m' + 1, hmn⟩ (m' + 1 - c) O₂)
            (levelProduct a z (m' + 1 + 1) q) = observation O₂ (levelProduct a z (m' + 1) q) := by
          rw [levelProduct_succ a z (m' + 1) hmn q]; exact e2
        exact ⟨t1', t2', e1' ▸ u1, by rw [e1', e2']; exact e⟩
    · -- a parameter of the last insertion
      push Not at hj'
      obtain ⟨d, hd, hdf, hdk⟩ :=
        exists_index_of_count csb (j - (levelChoices a z m).count false) (by omega)
      obtain ⟨e, hde, hec, hrec, hlam⟩ := exists_next_record (Q := Q) csb (csb.length - d - 1) d
        (by omega)
      have hdc : d < c := hlenb ▸ hd
      have hm0 : 0 < m := by have := insertPos_le a ⟨m, hmn⟩; simp at this; omega
      have hy : (backwardScan (insertionWordUpTo a m ++ insertionBlock a ⟨m, hmn⟩) y).1 = 1 := by
        rw [← insertionWordUpTo_succ a m hmn]
        exact levelState_scan_eq_one hz (m + 1) hm
      have hw : ∀ i ∈ insertionWordUpTo a m, i.val + 1 < (⟨m, hmn⟩ : Fin n).val :=
        fun i hi => lt_of_mem_insertionWordUpTo hi
      have hst : (backwardScan (descBlock ⟨m, hmn⟩ c (Nat.sub_le _ _)) y).1 = levelState a z m :=
        (levelState_eq a z m hmn).symm
      refine ⟨⟨m - d + 1, by omega, y ∘ Fin.castLE (by omega), ⟨m, hmn⟩, ⟨m - d, by omega⟩⟩,
        ⟨m - e + 1, by omega, y ∘ Fin.castLE (by omega), ⟨m, hmn⟩, ⟨m - e, by omega⟩⟩,
        by simp only; omega, by simp only; omega, fun q hq => ?_⟩
      have hLP : levelProduct a z (m + 1) q =
          factorProd (insertionWordUpTo a m ++ insertionBlock a ⟨m, hmn⟩)
            (backwardScan (insertionWordUpTo a m ++ insertionBlock a ⟨m, hmn⟩) y).2 q := by
        rw [levelProduct, levelChoices, insertionWordUpTo_succ a m hmn]
      have k1 := solveCols_level (insertionWordUpTo a m) ⟨m, hmn⟩ c (Nat.sub_le _ _) hm0 hw y
        hy q d hdc.le (Or.inr ⟨hd, hdf⟩)
      have k2 := solveCols_level (insertionWordUpTo a m) ⟨m, hmn⟩ c (Nat.sub_le _ _) hm0 hw y
        hy q e (hec.trans hlenb.le) (hrec.imp (fun h => h.trans hlenb) id)
      change _ = prodOmit (csb.take d) _ at k1
      change _ = prodOmit (csb.take e) _ at k2
      rw [hst] at k1 k2
      have o1 : observation ⟨m - d + 1, by omega, y ∘ Fin.castLE (by omega), ⟨m, hmn⟩,
          ⟨m - d, by omega⟩⟩ (levelProduct a z (m + 1) q) =
          prodOmit (csb.take d) fun j => q (j + (levelChoices a z m).count false) := by
        rw [hLP]; exact k1
      have o2 : observation ⟨m - e + 1, by omega, y ∘ Fin.castLE (by omega), ⟨m, hmn⟩,
          ⟨m - e, by omega⟩⟩ (levelProduct a z (m + 1) q) =
          prodOmit (csb.take e) fun j => q (j + (levelChoices a z m).count false) := by
        rw [hLP]; exact k2
      have hu : IsUnit (prodOmit (csb.take d) fun j => q (j + (levelChoices a z m).count false)) :=
        isUnit_prodOmit _ fun i => hq _
      refine ⟨?_, ?_, o1 ▸ hu, ?_⟩
      · rw [hLP]
        exact isUnit_prefixSquare_scan _ y hy q _ _
      · rw [hLP]
        exact isUnit_prefixSquare_scan _ y hy q _ _
      · rw [o1, o2, hlam, prodOmit_take_succ csb _ d hd, Ring.inverse_mul_cancel_left _ _ hu]
        simp only [hdf, hdk]
        congr 1
        omega

/-- **Recovery of the parameters.** For `z ≤ a`, each parameter `q_j`, `j < ℓ(a) - ℓ(z)`, of
the chart is a quotient `O₁⁻¹ O₂` of observations of prefix solves, the first invertible. The data
`O₁, O₂` depend only on `a, z, j`; the identity holds at every representative
`X(q) P_z b`, `b ∈ B⁺`, with invertible parameters, over every ring of blocks. -/
theorem chartMatrix_recover {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (j : ℕ) (hj : j < paramCount a z) :
    ∃ O₁ O₂ : ObsData n, ∀ q : ℕ → Q, (∀ i, IsUnit (q i)) →
      ∀ b : Matrix (Fin n) (Fin n) Q, InUpperBorel b →
        IsUnit (observation O₁ (chartMatrix a z q * b)) ∧
        q j = Ring.inverse (observation O₁ (chartMatrix a z q * b)) *
          observation O₂ (chartMatrix a z q * b) := by
  obtain ⟨O₁, O₂, -, -, hO⟩ := levelProduct_recover (Q := Q) hz n le_rfl j
    (by rw [levelChoices_self]; exact hj)
  refine ⟨O₁, O₂, fun q hq b hb => ?_⟩
  obtain ⟨s1, s2, u1, e⟩ := hO q hq
  rw [levelProduct_self] at s1 s2 u1 e
  have i1 : observation O₁ (chartMatrix a z q * b) = observation O₁ (chartMatrix a z q) := by
    rw [observation, observation, (prefixSolve_mul_upper hb s1).2]
  have i2 : observation O₂ (chartMatrix a z q * b) = observation O₂ (chartMatrix a z q) := by
    rw [observation, observation, (prefixSolve_mul_upper hb s2).2]
  rw [i1, i2]
  exact ⟨u1, e⟩

end Counting
