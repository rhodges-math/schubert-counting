module

public import SchubertCounting.Paper.CountingSpecDefs
public import SchubertCounting.Paper.CountingChartOutputRigidity

/-! # Continuous piecewise affine functions with finitely many pieces

* `PiecewiseAffineFamilyOn.exists_closed_cover`: on the closed interval between two points of
  `I`, the pieces may be taken closed (`RealValuePiece`).
* `piecewiseAffineFamilyOn_of_forall`: a finite family whose coordinates are continuous and
  piecewise affine is so with common pieces.
* `piecewiseAffineOn_inf'`: a minimum of finitely many affine functions.
* `PiecewiseAffineOn.sub`: a difference.
-/

@[expose] public section

namespace Counting.Spec

open Set

private theorem ordConnected_closure {s : Set ℝ} (hs : s.OrdConnected) :
    (closure s).OrdConnected :=
  isPreconnected_iff_ordConnected.mp hs.isPreconnected.closure

/-- On the closed interval between two points of `I`, a continuous piecewise affine family is
affine on finitely many closed pieces covering it. -/
theorem PiecewiseAffineFamilyOn.exists_closed_cover {ι : Type*} {I : Set ℝ}
    {v : ℝ → ι → ℝ} (hv : PiecewiseAffineFamilyOn I v) (hI : I.OrdConnected) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) :
    ∃ (m : ℕ) (p : Fin m → RealValuePiece ι), uIcc x y = ⋃ j, (p j).domain ∧
      ∀ j, EqOn v (p j).eval (p j).domain := by
  obtain ⟨hc, m, J, s, c, hJ, hcov, hfit⟩ := hv
  let C := uIcc x y
  have hCI : C ⊆ I := hI.uIcc_subset hx hy
  have hCc : IsClosed C := isClosed_Icc
  let p (j : Fin m) : RealValuePiece ι :=
    { domain := closure (J j ∩ C)
      closed := isClosed_closure
      interval := ordConnected_closure ((hJ j).inter ordConnected_uIcc)
      slope := s j
      intercept := c j }
  refine ⟨m, p, ?_, fun j => ?_⟩
  · apply subset_antisymm
    · intro τ hτ
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov ▸ hCI hτ)
      exact mem_iUnion.mpr ⟨j, subset_closure ⟨hj, hτ⟩⟩
    · exact iUnion_subset fun j => closure_minimal inter_subset_right hCc
  · have hsub : closure (J j ∩ C) ⊆ I :=
      (closure_minimal inter_subset_right hCc).trans hCI
    refine EqOn.of_subset_closure (s := J j ∩ C) (fun τ hτ => hfit j τ hτ.1)
      (hc.mono hsub) ?_ subset_closure subset_rfl
    exact (continuous_pi fun i => (continuous_id.const_mul (s j i)).add_const (c j i)).continuousOn

/-- A finite family whose coordinates are continuous and piecewise affine with finitely many
pieces is continuous and piecewise affine with finitely many common pieces. -/
theorem piecewiseAffineFamilyOn_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} (hI : I.OrdConnected) {v : ℝ → ι → ℝ}
    (hv : ∀ i, PiecewiseAffineOn I fun τ => v τ i) :
    PiecewiseAffineFamilyOn I v := by
  choose hc m J s c hJ hcov hfit using hv
  let e := Fintype.equivFin (∀ i, Fin (m i))
  refine ⟨continuousOn_pi.mpr hc, Fintype.card (∀ i, Fin (m i)),
    fun k => I ∩ ⋂ i, J i (e.symm k i), fun k i => s i (e.symm k i),
    fun k i => c i (e.symm k i), fun k => hI.inter (ordConnected_iInter fun i => hJ i _), ?_,
    fun k τ hτ => ?_⟩
  · apply subset_antisymm
    · intro τ hτ
      have hk (i : ι) : ∃ j, τ ∈ J i j := mem_iUnion.mp (hcov i ▸ hτ)
      choose k hk using hk
      exact mem_iUnion.mpr ⟨e k, hτ,
        mem_iInter.mpr fun i => by rw [e.symm_apply_apply]; exact hk i⟩
    · exact iUnion_subset fun k => inter_subset_left
  · funext i
    exact hfit i _ τ (mem_iInter.mp hτ.2 i)

end Counting.Spec
