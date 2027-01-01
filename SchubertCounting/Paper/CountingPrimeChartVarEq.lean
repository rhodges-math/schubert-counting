module

public import SchubertCounting.Paper.CountingPrimeChartVar

/-!
# The numbering of the coordinates of `H` on the input of a triple

With `(a', z) = (w₀v, w₀w)`: the keys of the coordinates are the numbers with `vImg`
(`Counting.PrimeChart.vImg_of`), and the count of the coordinates of `primeVarEquiv`
(`Counting.PrimeChart.card_primeVar_of`).
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming Finset

attribute [local irreducible] nOf nPar cP csSt alPos

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool} (hy : tripOf y = tripleCode u v w)
  (hn : 0 < n)
include hy hn

/-- The number of allowed positions. -/
theorem nAl_of : nAl y = Fintype.card (AllowedPos (Fin.revPerm * w)) := by
  rw [nAl, alRk, nOf_of u v w hy hn, ← card_univ]
  refine (card_bij (fun f _ => ((posIdx n) (Subtype.val f : LowerPos n) : ℕ))
    (fun f _ => mem_filter.2 ⟨mem_range.2 ((posIdx n) _).isLt, (alw_of u v w hy hn _).2 f.2⟩)
    (fun a _ b _ h => Subtype.ext ((posIdx n).injective (Fin.ext h))) (fun e he => ?_)).symm
  obtain ⟨he1, he2⟩ := mem_filter.1 he
  have heN := mem_range.1 he1
  have hal := (alw_of u v w hy hn ((posIdx n).symm ⟨e, heN⟩)).1 (by simpa using he2)
  exact ⟨⟨_, hal⟩, mem_univ _, by simp⟩

omit hy in
/-- Division by `n` recovers both parts of `g n + i` for `i < n`. -/
theorem divmod_nat {g i : ℕ} (hi : i < n) : (g * n + i) / n = g ∧ (g * n + i) % n = i := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

/-- **The keys of the coordinates.** -/
theorem vImg_of (t : ℕ) :
    vImg y t ↔ ∃ x : PrimeVar (Fin.revPerm * v) (Fin.revPerm * w),
      primeVarKey (Fin.revPerm * v) (Fin.revPerm * w) x = t := by
  have hm := nAl_of u v w hy hn
  have hN := nOf_of u v w hy hn
  have hl := length_chartSteps_of u v w hy hn
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · rw [hm] at h
      obtain ⟨f, hf⟩ := allowedRank_surj _ h
      exact ⟨.inl ((allowedEquiv _ _).symm f), by simp [primeVarKey, hf]⟩
    · rw [hm, hN] at h2 h3
      rw [hm] at h1
      have hg : (t - Fintype.card (AllowedPos (Fin.revPerm * w))) / n <
          (chartSteps (Fin.revPerm * v) (Fin.revPerm * w)).length := by omega
      have hi := Nat.mod_lt (t - Fintype.card (AllowedPos (Fin.revPerm * w))) hn
      have hmem : (⟨_, hi⟩ : Fin n) ∈ (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).vsupp
          (.inr ⟨_, hg⟩) := by
        change _ ∈ (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).colSupp (_ + 1)
          ((chartCols (Fin.revPerm * v) (Fin.revPerm * w)).p ⟨_, hg⟩)
        rw [mem_colSupp_of u v w hy hn (by omega), chartCols_p_of u v w hy hn]
        exact h3
      refine ⟨.inr ⟨(⟨_, hg⟩, ⟨_, hi⟩), hmem⟩, ?_⟩
      simp only [primeVarKey]
      have := Nat.div_add_mod' (t - Fintype.card (AllowedPos (Fin.revPerm * w))) n
      omega
  · rintro ⟨x | ⟨⟨g, i⟩, hx⟩, rfl⟩
    · left; rw [hm]; exact allowedRank_lt _
    · right
      obtain ⟨e1, e2⟩ := divmod_nat hn (g := g.val) i.isLt
      simp only [primeVarKey]
      refine ⟨by rw [hm]; omega, ?_⟩
      unfold nvOk
      rw [hm, hN, Nat.add_sub_cancel_left, e1, e2]
      refine ⟨by omega, ?_⟩
      have hx' : i ∈ (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).colSupp (g.val + 1)
          ((chartCols (Fin.revPerm * v) (Fin.revPerm * w)).p g) := hx
      rw [mem_colSupp_of u v w hy hn (by omega), chartCols_p_of u v w hy hn] at hx'
      exact hx'

/-- On the input of a triple, the key of a coordinate is below the bound read from the input. -/
theorem primeVarKey_lt (x : PrimeVar (Fin.revPerm * v) (Fin.revPerm * w)) :
    primeVarKey (Fin.revPerm * v) (Fin.revPerm * w) x < vBound y := by
  have hm := nAl_of u v w hy hn
  have hN := nOf_of u v w hy hn
  have hl := length_chartSteps_of u v w hy hn
  rw [vBound, hm, hN, ← hl]
  rcases x with x | ⟨⟨g, i⟩, _⟩
  · have := allowedRank_lt (allowedEquiv (Fin.revPerm * v) (Fin.revPerm * w) x)
    simp only [primeVarKey]; nlinarith
  · simp only [primeVarKey]
    have := g.isLt; have := i.isLt
    nlinarith

/-- **The number of coordinates** of `H`. -/
theorem card_primeVar_of :
    Fintype.card (PrimeVar (Fin.revPerm * v) (Fin.revPerm * w)) = vNum y (vBound y) :=
  card_eq_count (primeVarKey_injective _ _) (vImg_of u v w hy hn) (primeVarKey_lt u v w hy hn)

/-! ### Rows, versions and row blocks from keys -/

end Counting.PrimeChart
