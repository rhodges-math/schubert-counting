module

public import SchubertCounting.Paper.CountingTriangleLatticePivots

/-! # The integral diagonal change in the three-flag logarithmic tensor -/

@[expose] public section

namespace Counting

variable {ι V : Type*} [AddCommGroup V]

/-- A pivot word permutes its starting pivots up to integer combinations of the
first increments. -/
theorem PivotTrace.exists_perm_with_increment_shift {a b : ι → V} {x y : List V}
    (t : PivotTrace a b x y) :
    ∃ ρ : Equiv.Perm ι, ∀ i, b i - a (ρ i) ∈ chartIntegralSpan x := by
  classical
  induction t with
  | nil a =>
      exact ⟨1, fun _ => by simp⟩
  | @cons a b c ξ η x y ex t ih =>
      obtain ⟨ρ, hρ⟩ := ih
      let σ := Equiv.swap ex.left ex.right
      let S := chartIntegralSpan (ξ :: x)
      have hξ : ξ ∈ S :=
        AddSubgroup.subset_closure (List.mem_cons_self ..)
      have htail : chartIntegralSpan x ≤ S :=
        AddSubgroup.closure_mono fun _ h => List.mem_cons_of_mem _ h
      have he (i) : b i - a (σ i) ∈ S := by
        by_cases hl : i = ex.left
        · rw [hl, Equiv.swap_apply_left ex.left ex.right, ex.left_xi]
          have heq : a ex.right - ξ - a ex.right = -ξ := by abel
          rw [heq]
          exact S.neg_mem hξ
        by_cases hr : i = ex.right
        · rw [hr, Equiv.swap_apply_right ex.left ex.right, ex.right_xi, add_sub_cancel_left]
          exact hξ
        rw [Equiv.swap_apply_of_ne_of_ne hl hr, ex.fixed i hl hr, sub_self]
        exact S.zero_mem
      refine ⟨σ * ρ, fun i => ?_⟩
      change c i - a (σ (ρ i)) ∈ S
      have hSum : c i - a (σ (ρ i)) = c i - b (ρ i) + (b (ρ i) - a (σ (ρ i))) := by abel
      rw [hSum]
      exact S.add_mem (htail (hρ i)) (he (ρ i))

/-- The target diagonal in the triangle tensor differs from a permutation of
the opposite diagonal only by integral combinations of chart increments. -/
theorem triangle_diagonal_perm_shift {x y z x' y' z' : List V}
    {δ endF endG startFH opp : ι → V}
    (G : PivotTrace (fun _ => 0) endG y y') (F : PivotTrace startFH endF x x')
    (H : PivotTrace startFH opp z z') (hδ : endF = δ + endG) :
    ∃ ρ : Equiv.Perm ι, ∀ i, δ i - opp (ρ i) ∈ chartIntegralSpan (x ++ y ++ z) := by
  obtain ⟨ρG, hG⟩ := G.exists_perm_with_increment_shift
  obtain ⟨ρF, hF⟩ := F.exists_perm_with_increment_shift
  obtain ⟨ρH, hH⟩ := H.exists_perm_with_increment_shift
  let S := chartIntegralSpan (x ++ y ++ z)
  have hx : chartIntegralSpan x ≤ S :=
    AddSubgroup.closure_mono fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx)
  have hy : chartIntegralSpan y ≤ S :=
    AddSubgroup.closure_mono fun _ hy => List.mem_append_left _ (List.mem_append_right _ hy)
  have hz : chartIntegralSpan z ≤ S :=
    AddSubgroup.closure_mono fun _ hz => List.mem_append_right _ hz
  refine ⟨ρH.symm * ρF, fun i => ?_⟩
  let j := ρH.symm (ρF i)
  have hh : opp j - startFH (ρF i) ∈ S := by
    have hj := hz (hH j)
    change opp j - startFH (ρH (ρH.symm (ρF i))) ∈ S at hj
    rwa [Equiv.apply_symm_apply] at hj
  have hg : endG i ∈ S := by simpa using hy (hG i)
  have hdi : endF i = δ i + endG i := congrFun hδ i
  have he : δ i - opp j = (endF i - startFH (ρF i)) -
      (opp j - startFH (ρF i)) - endG i := by
    rw [hdi]
    abel
  change δ i - opp j ∈ S
  rw [he]
  exact S.sub_mem (S.sub_mem (hx (hF i)) hh) hg

end Counting
