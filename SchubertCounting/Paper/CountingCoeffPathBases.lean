module

public import SchubertCounting.Paper.CountingCoeffPathRows
public import SchubertCounting.Paper.CountingCoeffPathShort

/-!
# Basis changes from short paths

When a system is reachable and observable, its source and target basis changes can be made
from short path columns and rows. Joining a chosen row to a chosen column by any
coefficient matrix gives the corresponding entry of the changed pencil as one scalar path.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module MulOpposite

variable {E F ι : Type*} [DivisionRing E] {n : ℕ}

private theorem isUnit_basisCols (b : Basis (Fin n) Eᵐᵒᵖ (Fin n → E)) :
    IsUnit (Matrix.of fun i j => b j i) := by
  refine (isUnit_iff_mulVec_eq_zero _).2 fun x hx => ?_
  have hSum : (∑ j, op (x j) • b j) = 0 := by
    funext i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply] using congrFun hx i
  have h := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => op (x j)) hSum
  funext j
  exact op_injective (h j)

private theorem isUnit_of_isUnit_opTr {A : Matrix (Fin n) (Fin n) E} (hA : IsUnit (opTr A)) :
    IsUnit A := by
  obtain ⟨U, hU⟩ := hA
  let B : Matrix (Fin n) (Fin n) E :=
    Matrix.of fun i j => unop ((↑U⁻¹ : Matrix (Fin n) (Fin n) Eᵐᵒᵖ) j i)
  have hB : opTr B = (↑U⁻¹ : Matrix (Fin n) (Fin n) Eᵐᵒᵖ) :=
    Matrix.ext fun i j => op_unop _
  have h1 : opTr (1 : Matrix (Fin n) (Fin n) E) = 1 := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j <;> simp [Matrix.one_apply, opTr, h, Ne.symm]
  have hinj : Function.Injective (opTr : Matrix (Fin n) (Fin n) E → _) := fun _ _ h =>
    Matrix.ext fun i j => op_injective (congrFun (congrFun h j) i)
  refine ⟨⟨A, B, hinj ?_, hinj ?_⟩, rfl⟩
  · rw [opTr_mul, hB, ← hU, Units.inv_mul, h1]
  · rw [opTr_mul, hB, ← hU, Units.mul_inv, h1]

private theorem reverseJoins_involutive (es : List (F × ι × ι)) :
    reverseJoins (reverseJoins es) = es := by
  unfold reverseJoins
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  simp [Function.comp_def]

/-- Splitting a path at a join gives the product of the two subpaths and the coefficient
matrix at that join. -/
theorem affinePath_join (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (a b a' b' : ι)
    (es fs : List (F × ι × ι)) (f : F) :
    affinePath C A a (es ++ (f, b, a') :: fs) b' =
      affinePath C A a es b * C f * affinePath C A a' fs b' := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append, affinePath, ih, mul_assoc]

/-- The scalar output of an affine path. -/
def affinePathValue (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (u v : Fin n → E)
    (a : ι) (es : List (F × ι × ι)) (b : ι) : E :=
  (u ᵥ* affinePath C A a es b) ⬝ᵥ v

/-- A row path and a column path joined by a coefficient matrix give a single scalar path. -/
theorem affinePathValue_join (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (u v : Fin n → E)
    (a b a' b' : ι) (es fs : List (F × ι × ι)) (f : F) :
    affinePathValue C A u v a (es ++ (f, b, a') :: fs) b' =
      (u ᵥ* affinePath C A a es b ᵥ* C f) ⬝ᵥ (affinePath C A a' fs b' *ᵥ v) := by
  rw [affinePathValue, affinePath_join, dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul, mul_assoc]

end Counting
