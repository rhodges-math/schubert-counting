module

public import SchubertCounting.SkewFields.CostOrder

/-! # A nonzero Magnus coefficient in low degree

The run argument with a degree bound: a word `x` whose product is not the identity has a nonzero
coefficient of its Magnus expansion at a monomial of degree between `1` and `|x|`
(`SkewFields.exists_magnus_coeff_ne_zero`). Indeed the runs `U_{i_1}^{e_1} ⋯ U_{i_r}^{e_r}` of
`[x]` number at most `|x|` (`SkewFields.exists_runs_le`), and the coefficient at
`ξ_{i_1} ⋯ ξ_{i_r}` is `∏ e_j ≠ 0` (`SkewFields.NCSeries.coeff_prod_runs`). So the Magnus
comparison of `[x]` with the identity only needs the degrees up to `|x|`.
-/

@[expose] public section

namespace SkewFields

open NCSeries

variable {ι : Type*} [LinearOrder ι]

/-- The runs of the product of a word, at most as many as its letters. -/
theorem exists_runs_le (w : List (ι × Bool)) : ∃ L : List (ι × ℤ),
    (L.map Prod.fst).IsChain (· ≠ ·) ∧ (∀ p ∈ L, p.2 ≠ 0) ∧
      FreeGroup.mk w = (L.map fun p => FreeGroup.of p.1 ^ p.2).prod ∧ L.length ≤ w.length := by
  induction w with
  | nil => exact ⟨[], List.isChain_nil, by simp, by simp [FreeGroup.one_eq_mk], le_rfl⟩
  | cons x w ih =>
    obtain ⟨L, hc, hnz, hL, hlen⟩ := ih
    obtain ⟨i, b⟩ := x
    set s : ℤ := if b then 1 else -1 with hs
    have hs0 : s ≠ 0 := by rw [hs]; split_ifs <;> simp
    have hx : FreeGroup.mk ((i, b) :: w) = FreeGroup.of i ^ s * FreeGroup.mk w := by
      rw [show (i, b) :: w = [(i, b)] ++ w from rfl, ← FreeGroup.mul_mk]
      congr 1
      cases b
      · simp [hs, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      · simp [hs, FreeGroup.of]
    rw [hx, hL, List.length_cons]
    cases L with
    | nil => exact ⟨[(i, s)], List.isChain_singleton _, by simpa using hs0, by simp, by simp⟩
    | cons p L' =>
      obtain ⟨j, e⟩ := p
      by_cases hj : j = i
      · subst hj
        by_cases he : s + e = 0
        · refine ⟨L', hc.tail, fun q hq => hnz q (List.mem_cons_of_mem _ hq), ?_, ?_⟩
          · simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← zpow_add, he, zpow_zero,
              one_mul]
          · simp only [List.length_cons] at hlen
            omega
        · refine ⟨(j, s + e) :: L', by simpa using hc, fun q hq => ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact he
            · exact hnz q (List.mem_cons_of_mem _ hq)
          · simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← zpow_add]
          · simp only [List.length_cons] at hlen ⊢
            omega
      · refine ⟨(i, s) :: (j, e) :: L', ?_, fun q hq => ?_, by simp, ?_⟩
        · simp only [List.map_cons] at hc ⊢
          exact List.isChain_cons_cons.mpr ⟨Ne.symm hj, hc⟩
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact hs0
          · exact hnz q hq
        · simp only [List.length_cons] at hlen ⊢
          omega

/-- **The run argument with a degree bound**: if `[x] ≠ 1`, the Magnus expansion of `[x]` has a
nonzero coefficient at a nonempty monomial of degree at most `|x|`. -/
theorem exists_magnus_coeff_ne_zero (x : List (ι × Bool)) (hx : FreeGroup.mk x ≠ 1) :
    ∃ μ : List ι, μ ≠ [] ∧ μ.length ≤ x.length ∧ (magnusSeries (FreeGroup.mk x)).coeff μ ≠ 0 := by
  obtain ⟨L, hc, hnz, hL, hlen⟩ := exists_runs_le x
  cases L with
  | nil => exact absurd (by simpa using hL) hx
  | cons p L' =>
    set M : List (ι × NCSeries ι ℤ) := (p :: L').map fun q =>
      (q.1, ((magnusUnit q.1 ^ q.2 : (NCSeries ι ℤ)ˣ) : NCSeries ι ℤ)) with hM
    have hprod : magnusSeries (FreeGroup.mk x) = (M.map Prod.snd).prod := by
      rw [hL, magnusSeries, MonoidHom.map_list_prod, ← Units.coeHom_apply,
        MonoidHom.map_list_prod]
      simp [hM, magnus_of, map_zpow, Function.comp_def]
    have hM1 : ∀ q ∈ M, IsSingleVar q.1 q.2 := by
      intro q hq
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
      exact (magnusUnit_zpow r.1 r.2).1
    have hfst : M.map Prod.fst = (p :: L').map Prod.fst := by simp [hM]
    have hval := coeff_prod_runs M hM1 (by rw [hfst]; exact hc)
    refine ⟨(p :: L').map Prod.fst, by simp, by simpa using hlen, ?_⟩
    rw [hprod, ← hfst, hval]
    refine List.prod_ne_zero ?_
    simp only [hM, List.map_map, List.mem_map, Function.comp_apply, not_exists, not_and]
    intro q hq h
    rw [(magnusUnit_zpow q.1 q.2).2.2] at h
    exact hnz q hq h

end SkewFields
