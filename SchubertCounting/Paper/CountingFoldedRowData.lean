module

public import SchubertCounting.Paper.CountingFoldedPositions
public import SchubertCounting.Paper.CountingFoldedRectMath

/-! # The coefficient rows used by the rectangular polynomial test -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {a b h l : ℕ}

/-- The rectangular substitutions for all private stretches. -/
noncomputable def foldedRectFamily (γ : k) : Fin l → Matrix (Fin h) (Fin b) k :=
  fun i => foldedRect (foldedNodes γ 0 b) (foldedNodes γ (b + i.succ.val * h) h)
    (foldedNodes γ b h)

/-- The interpolation coefficients `foldedCoeffs x y` as an `E`-linear map of the
prescribed values at the nodes `x`. -/
noncomputable def foldedCoeffsMap (x : Fin b → k) (y : Fin h → k) :
    (Fin b → E) →ₗ[E] (Fin (b + h) → E) where
  toFun := foldedCoeffs x y
  map_add' u v := by
    have he : Fin.append (u + v) (fun _ : Fin h => 0) =
        Fin.append u (fun _ : Fin h => 0) + Fin.append v (fun _ : Fin h => 0) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    simp only [foldedCoeffs, he, Matrix.mulVec_add]
  map_smul' c u := by
    have he : Fin.append (c • u) (fun _ : Fin h => 0) = c •
        Fin.append u (fun _ : Fin h => 0) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    simp only [foldedCoeffs, RingHom.id_apply, he]
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, Algebra.commutes _ c, mul_assoc]

/-- The interpolation coefficient map with the input stretch as prescribed nodes and
private stretch `i` as zero nodes. -/
noncomputable def foldedRowsMap (γ : k) (i : Fin l) :
    (Fin b → E) →ₗ[E] (Fin (b + h) → E) :=
  foldedCoeffsMap (foldedNodes γ 0 b) (foldedNodes γ (b + i.succ.val * h) h)

/-- The interpolated coefficient rows for one private stretch. -/
noncomputable def foldedRows (γ : k) (V : Matrix (Fin a) (Fin b) E) (i : Fin l) :
    Fin a → Fin (b + h) → E := fun j => foldedRowsMap (h := h) γ i (V.row j)

/-- All interpolated coefficient rows in their natural product order. -/
noncomputable def foldedAllRows (γ : k) (V : Matrix (Fin a) (Fin b) E) :
    Fin (l * a) → Fin (b + h) → E :=
  fun j => foldedRows (h := h) γ V (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- Restricting each interpolated row to the input stretch gives the original row. -/
theorem foldedRows_input (γ : k) (V : Matrix (Fin a) (Fin b) E) (i : Fin l)
    (hγ : b + (l + 1) * h ≤ orderOf γ) (j : Fin a) :
    foldedRowEval (foldedNodes γ 0 b) (foldedRows (h := h) γ V i j) = V.row j := by
  funext q
  exact foldedCoeffs_on_input _ _ (foldedBandInterp_inj γ hγ i.succ) _ q

/-- Every interpolated row vanishes on its private stretch. -/
theorem foldedRows_private (γ : k) (V : Matrix (Fin a) (Fin b) E) (i : Fin l)
    (hγ : b + (l + 1) * h ≤ orderOf γ) (j : Fin a) :
    foldedRowEval (foldedNodes γ (b + i.succ.val * h) h) (foldedRows (h := h) γ V i j) = 0 := by
  funext q
  exact foldedCoeffs_on_private _ _ (foldedBandInterp_inj γ hγ i.succ) _ q

/-- The output restriction of an interpolated row is the corresponding rectangular evaluation. -/
theorem foldedRows_output (γ : k) (V : Matrix (Fin a) (Fin b) E) (i : Fin l) (j : Fin a) :
    foldedRowEval (foldedNodes γ b h) (foldedRows (h := h) γ V i j) =
      (foldedOutputMat (foldedRectFamily γ i) V).row j := by
  funext q
  rw [Matrix.row_apply, foldedOutputMat_apply]
  exact (congrFun (foldedRect_mulVec (foldedNodes γ 0 b) (foldedNodes γ (b + i.succ.val * h) h)
    (foldedNodes γ b h) (V.row j)) q).symm

private def foldedRowSpan (V : Matrix (Fin a) (Fin b) E) : Submodule E (Fin b → E) :=
  Submodule.span E (Set.range V.row)

private theorem foldedRowSpan_foldedRows (γ : k) (V : Matrix (Fin a) (Fin b) E) (i : Fin l) :
    Submodule.span E (Set.range (foldedRows (h := h) γ V i)) =
      (foldedRowSpan V).map (foldedRowsMap (h := h) γ i) := by
  rw [foldedRowSpan, Submodule.map_span, ← Set.range_comp]
  rfl

/-- The span of one list of interpolated rows has the same dimension as the input row span. -/
theorem foldedRows_dim (γ : k) (V : Matrix (Fin a) (Fin b) E) (i : Fin l)
    (hγ : b + (l + 1) * h ≤ orderOf γ) :
    finrank E (Submodule.span E (Set.range (foldedRows (h := h) γ V i))) = rightRank V := by
  apply le_antisymm
  · rw [foldedRowSpan_foldedRows, coeffRightRank_eq_rowSpan]
    exact Submodule.finrank_map_le _ _
  · have he : Matrix.of
      (fun j q => foldedEval ((foldedNodes γ 0 b) q) (foldedRows (h := h) γ V i j)) =
        V := by
      ext j q
      exact congrFun (foldedRows_input γ V i hγ j) q
    conv_lhs => rw [← he, foldedEval_rank]
    exact Submodule.finrank_map_le _ _

/-- The input restriction of the total row span recovers the rank of the input. -/
theorem foldedAllRows_input (γ : k) (V : Matrix (Fin a) (Fin b) E) (hl : 0 < l)
    (hγ : b + (l + 1) * h ≤ orderOf γ) :
    rightRank (foldedStretch γ (foldedAllRows (h := h) (l := l) γ V) 0 b) = rightRank V := by
  unfold foldedStretch
  rw [foldedEval_rank, coeffRightRank_eq_rowSpan]
  have he : (foldedRowEval (foldedNodes γ 0 b)) '' Set.range (foldedAllRows (h := h) (l := l) γ V) =
      Set.range V.row := by
    ext q
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨(finProdFinEquiv.symm j).2, (foldedRows_input γ V _ hγ _).symm⟩
    · rintro ⟨j, rfl⟩
      let i : Fin l := ⟨0, hl⟩
      let u := finProdFinEquiv (i, j)
      refine ⟨foldedAllRows (h := h) (l := l) γ V u, ⟨u, rfl⟩, ?_⟩
      simpa only [foldedAllRows, u, Equiv.symm_apply_apply] using foldedRows_input γ V i hγ j
  unfold foldedNodes at he
  rw [Submodule.map_span, he]

private noncomputable def foldedTotalMap (γ : k) (V : Matrix (Fin a) (Fin b) E) :
    (Fin l → foldedRowSpan V) →ₗ[E] (Fin (b + h) → E) :=
  ∑ i, ((foldedRowsMap (h := h) γ i).comp (foldedRowSpan V).subtype).comp (LinearMap.proj i)

private theorem foldedTotalMap_apply (γ : k) (V : Matrix (Fin a) (Fin b) E)
    (v : Fin l → foldedRowSpan V) :
    foldedTotalMap (h := h) γ V v = ∑ i, foldedRowsMap (h := h) γ i (v i : Fin b → E) := by
  simp [foldedTotalMap, LinearMap.sum_apply]

/-- The total coefficient span has dimension at most the number of lists times the input rank. -/
theorem foldedAllRows_dim_le (γ : k) (V : Matrix (Fin a) (Fin b) E) :
    finrank E (Submodule.span E (Set.range (foldedAllRows (h := h) (l := l) γ V))) ≤
      l * rightRank V := by
  classical
  let F := foldedTotalMap (h := h) (l := l) γ V
  have hr : Submodule.span E (Set.range (foldedAllRows (h := h) (l := l) γ V)) ≤
      LinearMap.range F := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    let j := finProdFinEquiv.symm p
    have hm : V.row j.2 ∈ foldedRowSpan V := Submodule.subset_span ⟨j.2, rfl⟩
    let w : Fin l → foldedRowSpan V := Pi.single j.1 ⟨V.row j.2, hm⟩
    refine ⟨w, ?_⟩
    change foldedTotalMap (h := h) γ V w = foldedRows (h := h) γ V j.1 j.2
    rw [foldedTotalMap_apply, Finset.sum_eq_single j.1]
    · simp [w, foldedRows]
    · intro i _ hi
      simp [w, Pi.single_eq_of_ne hi]
    · simp
  refine (Submodule.finrank_mono hr).trans ((LinearMap.finrank_range_le F).trans_eq ?_)
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul, coeffRightRank_eq_rowSpan]
  rfl

end Counting
