module

public import SchubertCounting.Paper.CountingFoldedStretch
public import SchubertCounting.Paper.CountingRankSecondSub

/-! # Restrictions of folded rows and the right kernel of their stacked outputs -/

@[expose] public section

namespace Counting

open Matrix Module MulOpposite SkewFields

variable {E : Type*} [DivisionRing E]

section Rows

variable {k : Type*} [Field k] [Algebra k E] {a d n : ℕ}

/-- Evaluation at a finite list of central nodes is left-linear on coefficient rows. -/
def foldedRowEval (x : Fin n → k) : (Fin d → E) →ₗ[E] (Fin n → E) where
  toFun p j := foldedEval (x j) p
  map_add' p q := by
    funext j
    simp only [foldedEval, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    funext j
    simp only [foldedEval, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Algebra.commutes (x j ^ i.val) c, mul_assoc]

/-- The rank of the evaluated rows is the dimension of the evaluated row span. -/
theorem foldedEval_rank (x : Fin n → k) (p : Fin a → Fin d → E) :
    rightRank (Matrix.of fun (i : Fin a) (j : Fin n) => foldedEval (x j) (p i)) =
      finrank E ((Submodule.span E (Set.range p)).map (foldedRowEval x)) := by
  have he : Set.range (Matrix.of fun (i : Fin a) (j : Fin n) => foldedEval (x j) (p i)).row =
      (foldedRowEval x) '' Set.range p := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨p i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  rw [coeffRightRank_eq_rowSpan, Submodule.map_span, he]

/-- Replacing the generating rows of the coefficient span preserves each stretch rank. -/
theorem foldedStretch_rank_congr {a' : ℕ} (γ : k) (p : Fin a → Fin d → E)
    (q : Fin a' → Fin d → E) (h : Submodule.span E (Set.range p) = Submodule.span E (Set.range q))
    (s n : ℕ) : rightRank (foldedStretch γ p s n) = rightRank (foldedStretch γ q s n) := by
  unfold foldedStretch
  rw [foldedEval_rank, foldedEval_rank, h]

end Rows

section Stack

variable {a l h : ℕ}

private def foldedStackMap (A : Fin l → Matrix (Fin a) (Fin a) E)
    (U : Submodule Eᵐᵒᵖ (Fin a → E)) : (Fin l → U) →ₗ[Eᵐᵒᵖ] (Fin a → E) :=
  ∑ i, ((mulVecRight (A i)).comp U.subtype).comp (LinearMap.proj i)

private theorem foldedStackMap_apply (A : Fin l → Matrix (Fin a) (Fin a) E)
    (U : Submodule Eᵐᵒᵖ (Fin a → E)) (v : Fin l → U) :
    foldedStackMap A U v = ∑ i, A i *ᵥ (v i : Fin a → E) := by
  simp [foldedStackMap, LinearMap.sum_apply, mulVecRight_apply]

private theorem foldedStackRange (A : Fin l → Matrix (Fin a) (Fin a) E)
    (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    LinearMap.range (foldedStackMap A U) = imgSum A U := by
  classical
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [foldedStackMap_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact le_iSup (fun j => U.map (mulVecRight (A j))) i ⟨v i, (v i).2, rfl⟩
  · unfold imgSum
    refine iSup_le fun i => ?_
    rintro _ ⟨v, hv, rfl⟩
    let z : Fin l → U := Pi.single i ⟨v, hv⟩
    refine ⟨z, ?_⟩
    rw [foldedStackMap_apply, Finset.sum_eq_single i]
    · simp [z, mulVecRight_apply]
    · intro j _ hj
      simp [z, Pi.single_eq_of_ne hj]
    · simp

private def foldedFlatten (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    (Fin l → U) →ₗ[Eᵐᵒᵖ] (Fin l × Fin a → E) where
  toFun v ij := (v ij.1 : Fin a → E) ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Stacked columns in the input span satisfying the kernel equation have bounded output rank. -/
theorem foldedOutput_rank (A : Fin l → Matrix (Fin a) (Fin a) E)
    (B : Fin l → Matrix (Fin a) (Fin h) E) (U : Submodule Eᵐᵒᵖ (Fin a → E))
    (hU : finrank Eᵐᵒᵖ U ≤ finrank Eᵐᵒᵖ (imgSum A U))
    (hB : ∀ i j, (B i).col j ∈ U) (hker : ∀ j, ∑ i, A i *ᵥ (B i).col j = 0) :
    rightRank (Matrix.of fun (p : Fin l × Fin a) (j : Fin h) => B p.1 p.2 j) ≤
      l * finrank Eᵐᵒᵖ U - finrank Eᵐᵒᵖ U := by
  let F := foldedStackMap A U
  let V := (LinearMap.ker F).map (foldedFlatten U)
  let M : Matrix (Fin l × Fin a) (Fin h) E := Matrix.of fun p j => B p.1 p.2 j
  have hMV : rightRank M ≤ finrank Eᵐᵒᵖ V := by
    rw [rightRank, range_mulVecRight_eq_span]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    let z (i : Fin l) : U := ⟨(B i).col j, hB i j⟩
    refine ⟨z, ?_, rfl⟩
    exact LinearMap.mem_ker.mpr ((foldedStackMap_apply A U z).trans (hker j))
  have hm := hMV.trans (Submodule.finrank_map_le (foldedFlatten U) (LinearMap.ker F))
  have Hd := LinearMap.finrank_range_add_finrank_ker F
  have hf : LinearMap.range F = imgSum A U := foldedStackRange A U
  rw [hf, Module.finrank_pi_fintype] at Hd
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at Hd
  change rightRank M ≤ _
  exact Nat.le_sub_of_add_le ((Nat.add_le_add hm hU).trans (by
    simpa only [Nat.add_comm] using Hd.le))

end Stack

end Counting
