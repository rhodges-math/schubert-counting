module

public import SchubertCounting.Paper.CountingSpanChartDescent
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # The polynomial projection from the incidence source -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- The source coordinates are chart parameters and coefficients of the supported matrix. -/
abbrev SolutionSourceIndex (a a' z : Equiv.Perm (Fin n)) :=
  Fin (numParams a a' z) ⊕ AllowedPos z

/-- The polynomial lower entries of the incidence projection. -/
noncomputable def solutionTargetPolynomial (k : Type) [Field k]
    (a a' z : Equiv.Perm (Fin n)) (e : LowerPos n) :
    MvPolynomial (SolutionSourceIndex a a' z) k :=
  (paramMatrix a a' z (fun i => X (Sum.inl i)) *ᵥ fun f => X (Sum.inr f)) e

/-- Evaluating the target polynomials gives the entries of the parameter matrix times the values. -/
theorem aeval_solutionTargetPolynomial (x : SolutionSourceIndex a a' z → K) (e : LowerPos n) :
    aeval x (solutionTargetPolynomial k a a' z e) =
      (paramMatrix a a' z (x ∘ Sum.inl) *ᵥ (x ∘ Sum.inr)) e := by
  let φ := (aeval (R := k) x).toRingHom
  change φ ((paramMatrix a a' z (fun i => X (Sum.inl i)) *ᵥ fun f => X (Sum.inr f)) e) = _
  rw [φ.map_mulVec, paramMatrix_map]
  simp [φ, Function.comp_def]

/-- For equally many source and target coordinates, independent polynomial target coordinates
force the entire source tuple to be algebraically independent. -/
theorem AlgebraicIndependent.of_polynomial_image_of_card_eq {ι τ : Type}
    [Fintype ι] [Fintype τ] {x : ι → K} {g : τ → K}
    (hg : AlgebraicIndependent k g) (p : τ → MvPolynomial ι k)
    (hp : ∀ e, aeval x (p e) = g e) (hc : Fintype.card ι = Fintype.card τ) :
    AlgebraicIndependent k x := by
  let S := Algebra.adjoin k (Set.range x)
  let y (i : ι) : S := ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let t (e : τ) : S := aeval y (p e)
  have hte : S.val ∘ t = g := by
    funext e
    change S.val (aeval y (p e)) = g e
    rw [comp_aeval_apply]
    exact hp e
  have ht : AlgebraicIndependent k t := by
    apply (algebraicIndependent_iff_injective_aeval).mpr
    intro p₁ p₂ h
    apply hg
    rw [← hte]
    have he := congrArg S.val h
    rw [comp_aeval_apply t S.val p₁, comp_aeval_apply t S.val p₂] at he
    exact he
  have hy : Algebra.adjoin k (Set.range y) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, S.range_val, ← Set.range_comp]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) S := by
    constructor
    intro r
    have hr : r ∈ Algebra.adjoin k (Set.range y) := hy.symm ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨r, hr⟩ : Algebra.adjoin k (Set.range y))
  have hcard : Cardinal.mk ι = Cardinal.mk τ := by
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, hc]
  have hyAlg : AlgebraicIndependent k y :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k y
      (hcard.trans_le ht.cardinalMk_le_trdeg)).1
  exact hyAlg.map' (f := S.val) Subtype.val_injective

/-- The incidence source coordinates at any solution of an independent lower target are a full
rational coordinate tuple. -/
theorem algebraicIndependent_solutionSource
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    {T : Matrix (Fin n) (Fin n) K}
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col))
    {q : Fin (numParams a a' z) → K} {s : AllowedPos z → K}
    (hEq : ∀ e : LowerPos n, T e.row e.col = (paramMatrix a a' z q *ᵥ s) e) :
    AlgebraicIndependent k (Sum.elim q s) := by
  refine AlgebraicIndependent.of_polynomial_image_of_card_eq hAlg
    (solutionTargetPolynomial k a a' z) (fun e => ?_) ?_
  · rw [aeval_solutionTargetPolynomial]
    exact (hEq e).symm
  · simpa only [SolutionSourceIndex, Fintype.card_sum, Fintype.card_fin, Nat.add_comm,
      numLower] using hdim

end Counting
