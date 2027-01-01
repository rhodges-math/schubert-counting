module

public import SchubertCounting.Paper.CountingTensorPencilFull
public import SchubertCounting.Paper.CountingRankOptFormula
public import SchubertCounting.SkewFields.FreeExtensionCoordinates

/-! # Definedness of rational expressions at two-group tensor points

Invertibility of the affine systems for inverse nodes gives the relation
between concrete division-ring evaluation and generic tensor evaluation.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {K W : Type*} [Field K] [Fintype W] [DecidableEq W]

/-- Matrices on any finite index set satisfy the right-kernel criterion. -/
theorem kerCrit_indexMatrix : KerCrit (Matrix W W K) := by
  intro n _ _ A hA
  let rep (u : n × W → K) : n → Matrix W W K := fun p => Matrix.of fun a _ => u (p, a)
  have hrep (u : n × W → K) (p : n) (a b : W) :
      (A *ᵥ rep u) p a b = (flatMat A *ᵥ u) (p, a) := by
    simp only [Matrix.mulVec, dotProduct, rep, flatMat, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.of_apply, Fintype.sum_prod_type]
  have hinj : Function.Injective (flatMat A).mulVec := by
    intro u v huv
    have h0 : flatMat A *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    have hw := hA (rep (u - v)) (by ext p a b; rw [hrep, h0]; rfl)
    funext ⟨p, a⟩
    have := congrFun (congrFun (congrFun hw p) a) a
    simpa [rep, sub_eq_zero] using this
  have hu : IsUnit (compRingEquiv n W K A) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  simpa using hu.map (compRingEquiv n W K).symm

private theorem isUnit_tensorOrd_of_flat {k ι κ n : Type*} [Field k] [Algebra k K]
    [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n] {a b : ℕ}
    (C : Option (ι ⊕ κ) → Matrix n n k) (X : ι → Matrix (Fin a) (Fin a) K)
    (Y : κ → Matrix (Fin b) (Fin b) K)
    (hU : IsUnit (flatMat (evalPencilR C (tensorLetters X Y)))) :
    IsUnit (twoGroupTensorOrd C X Y) := by
  let e : (n × (Fin b × Fin a)) ≃ ((n × Fin b) × Fin a) := (Equiv.prodAssoc _ _ _).symm
  change IsUnit ((Matrix.reindexRingEquiv K e) (flatMat (evalPencilR C (tensorLetters X Y))))
  exact hU.map (Matrix.reindexRingEquiv K e).toRingHom

variable {k : Type} [Field k] {g r : ℕ}

/-- A full ordinary tensor point reflects fullness of the original affine square. -/
theorem isUnit_twoGroupPencil_of_tensorOrd [Algebra k K] {n : Type}
    [Fintype n] [DecidableEq n] {a b : ℕ}
    (C : Option (Fin g ⊕ Fin r) → Matrix n n k)
    (X : Fin g → Matrix (Fin a) (Fin a) K) (Y : Fin r → Matrix (Fin b) (Fin b) K)
    (ha : 0 < a) (hb : 0 < b) (hU : IsUnit (twoGroupTensorOrd C X Y)) :
    IsUnit (evalDivisionPencil TwoGroupField.const C TwoGroupField.letter) := by
  have hr := twoGroupTensorOrd_rank_le C X Y
  have hu := rightRank_add_rightNullity (twoGroupTensorOrd C X Y)
  rw [(isUnit_iff_rightNullity_eq_zero _).mp hU, Nat.add_zero, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hu
  rw [hu, Nat.mul_assoc (Fintype.card n) b a, Nat.mul_comm b a] at hr
  exact isUnit_of_rightRank_eq ((rightRank_le_card _).antisymm
    (Nat.le_of_mul_le_mul_right hr (Nat.mul_pos ha hb)))

private theorem isUnit_sysMatR_of_eval {k ι R : Type*} [Field k] [Ring R] [Algebra k R]
    [DecidableEq ι] [Fintype ι] (hK : KerCrit R) (X : ι → R)
    {e : RatExpr k ι} {x : R} (h : e.Eval (algebraMap k R) X x) :
    ∀ f ∈ invNodes e, IsUnit (sysMatR X (.inv f)) := by
  induction h with
  | const c => simp [invNodes]
  | letter i => simp [invNodes]
  | add _ _ ihf ihg =>
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    exacts [ihf f hf, ihg f hf]
  | mul _ _ ihf ihg =>
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    exacts [ihf f hf, ihg f hf]
  | @inv f x y hf hxy hyx ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (realizesR_inv hK (evalR_realizesR hK hf) hxy hyx).1
    · exact ih j hj

/-- Every element of the concrete two-group division ring is a rational expression in its
ground constants and the two sets of generators. -/
theorem twoGroup_exists_rational (x : TwoGroupField k (Fin g) (Fin r)) :
    ∃ e : RatExpr k (Fin g ⊕ Fin r), e.Eval TwoGroupField.const TwoGroupField.letter x := by
  let D := TwoGroupField k (Fin g) (Fin r)
  let S : Subfield D :=
    Subfield.closure (Set.range TwoGroupField.const ∪ Set.range TwoGroupField.letter)
  let φ : FreeExtension k (Fin g) →+* D := FreeExtension.coeffIncl
  have h₁ (y : FreeExtension k (Fin g)) : φ y ∈ S := by
    refine FreeExtension.mem_subfield_of_coeffIncl_letter (S.comap φ) ?_ ?_ y
    · intro c
      exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
    · intro i
      exact Subfield.subset_closure (Or.inr ⟨Sum.inl i, rfl⟩)
  apply (mem_closure_iff_eval TwoGroupField.const TwoGroupField.letter x).mp
  exact FreeExtension.mem_subfield_of_coeffIncl_letter S h₁
    (fun j => Subfield.subset_closure (Or.inr ⟨Sum.inr j, rfl⟩)) x

end

end Counting
