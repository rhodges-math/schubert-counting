module

public import SchubertCounting.Paper.CountingFoldedBandCounts
public import SchubertCounting.Paper.CountingFoldedBasis
public import SchubertCounting.Paper.CountingFoldedRowData

/-! # The coefficient-independent rectangular fullness test -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {a b h l s t : ℕ}

private theorem foldedRank_pos (V : Matrix (Fin a) (Fin b) E) (hV : V ≠ 0) :
    0 < rightRank V := by
  classical
  by_contra! hz
  have hr : LinearMap.range (mulVecRight V) = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
  apply hV
  ext i j
  have hj : mulVecRight V (Pi.single j 1) ∈ LinearMap.range (mulVecRight V) :=
    LinearMap.mem_range_self _ _
  rw [hr, Submodule.mem_bot] at hj
  simpa [mulVecRight_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hj i

private theorem foldedPrivate_defect (γ : k) (V : Matrix (Fin a) (Fin b) E)
    (p : Fin t → Fin (b + h) → E)
    (hp : t = finrank E (Submodule.span E (Set.range p)))
    (he : Submodule.span E (Set.range p) =
      Submodule.span E (Set.range (foldedAllRows (h := h) (l := l) γ V)))
    (hγ : b + (l + 1) * h ≤ orderOf γ) (i : Fin l) :
    rightRank V ≤ foldedVanishDim γ p (b + i.succ.val * h) h := by
  let W := Submodule.span E (Set.range (foldedRows (h := h) γ V i))
  have hW : W ≤ Submodule.span E (Set.range p) := by
    rw [he]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [foldedAllRows, Equiv.symm_apply_apply]
  let x := foldedNodes γ (b + i.succ.val * h) h
  have hz : W ≤ LinearMap.ker (foldedRowEval (d := b + h) (E := E) x) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (foldedRows_private γ V i hγ j)
  rw [foldedVanishDim_eq, ← foldedRows_dim γ V i hγ]
  exact foldedEval_defect_ge x p hp W hW (fun w hw => LinearMap.mem_ker.mp (hz hw))

private theorem foldedAllRows_output_rank (γ : k) (A : Fin l → Matrix (Fin a) (Fin a) E)
    (V : Matrix (Fin a) (Fin b) E)
    (hU : ∀ U : Submodule Eᵐᵒᵖ (Fin a → E), finrank Eᵐᵒᵖ U ≤ finrank Eᵐᵒᵖ (imgSum A U))
    (hk : (foldedTensor A (foldedRectFamily (h := h) γ) *ᵥ fun r => V r.1 r.2) = 0) :
    rightRank (foldedStretch γ (foldedAllRows (h := h) (l := l) γ V) b h) ≤
      l * rightRank V - rightRank V := by
  let B (i : Fin l) := foldedOutputMat (foldedRectFamily (h := h) γ i) V
  let U := LinearMap.range (mulVecRight V)
  have hB (i : Fin l) (j : Fin h) : (B i).col j ∈ U := foldedOutputMat_col_mem _ _ _
  have hker (j : Fin h) : ∑ f, A f *ᵥ (B f).col j = 0 := by
    funext i
    rw [← foldedTensor_apply A (foldedRectFamily γ) V i j]
    exact congrFun hk (i, j)
  let T := Matrix.of fun (r : Fin l × Fin a) (j : Fin h) => B r.1 r.2 j
  have hr := foldedOutput_rank A B U (hU U) hB hker
  have he :
      foldedStretch γ (foldedAllRows (h := h) (l := l) γ V) b h =
        T.submatrix finProdFinEquiv.symm id := by
    ext i j
    let ij := (finProdFinEquiv.symm i : Fin l × Fin a)
    exact congrFun (foldedRows_output γ V ij.1 ij.2) j
  rw [he]
  exact (rightRank_submatrix_le _ _ _).trans hr

/-- The fixed rectangular substitutions are injective whenever the coefficient matrices
do not shrink any right subspace. -/
theorem foldedRect_injective (γ : k) (A : Fin l → Matrix (Fin a) (Fin a) E)
    (hl : 0 < l) (ha : a ≤ s) (hgap : h = b + 2 * l * l * s)
    (hγ : b + (l + 1) * h ≤ orderOf γ)
    (hU : ∀ U : Submodule Eᵐᵒᵖ (Fin a → E), finrank Eᵐᵒᵖ U ≤ finrank Eᵐᵒᵖ (imgSum A U)) :
    Function.Injective (mulVecRight (foldedTensor A (foldedRectFamily (b := b) (h := h) γ))) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra hv0
  let V : Matrix (Fin a) (Fin b) E := Matrix.of fun i j => v (i, j)
  have hV : V ≠ 0 := fun hz => hv0 (funext fun ⟨i, j⟩ => congrFun (congrFun hz i) j)
  let u := rightRank V
  have hu : 0 < u := foldedRank_pos V hV
  have hs : u ≤ s := by
    refine le_trans ?_ ha
    change finrank Eᵐᵒᵖ (LinearMap.range (mulVecRight V)) ≤ a
    exact (Submodule.finrank_le _).trans_eq (finrank_columns.trans (Fintype.card_fin a))
  let q := foldedAllRows (h := h) (l := l) γ V
  obtain ⟨t, p, deg, ht, hSpan, hdeg, hupper, hlead⟩ := exists_folded_degree_basis q
  have ht' : t = finrank E (Submodule.span E (Set.range p)) := by
    rw [hSpan]
    exact ht
  have hInput : rightRank (foldedStretch γ p 0 b) = u :=
    (foldedStretch_rank_congr γ p q hSpan 0 b).trans (foldedAllRows_input γ V hl hγ)
  have hut : u ≤ t := calc
    u = rightRank (foldedStretch γ p 0 b) := hInput.symm
    _ ≤ finrank E (Submodule.span E (Set.range p)) := by
      unfold foldedStretch
      rw [foldedEval_rank]
      exact Submodule.finrank_map_le _ _
    _ = t := ht'.symm
  have htu : t ≤ l * u := ht.trans_le (foldedAllRows_dim_le (h := h) (l := l) γ V)
  have hPrivate := foldedPrivate_defect γ V p ht' hSpan hγ
  have hOutput := (foldedStretch_rank_congr γ p q hSpan b h).trans_le
    (foldedAllRows_output_rank γ A V hU hv)
  exact foldedBand_contradiction γ p deg hdeg hupper hlead hl hu hs hut htu hgap hγ
    hInput hPrivate hOutput

end Counting
