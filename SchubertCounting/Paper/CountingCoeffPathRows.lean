module

public import SchubertCounting.Paper.CountingCoeffPathStable
public import SchubertCounting.Paper.CountingRankRoundBlocks

/-!
# Observable path rows

Transposition over the opposite ring turns left path rows into right path columns, reversing
the list of matrix-unit joins. A full tuple becomes a full transposed tuple. Thus the
observable row span, like the reachable column span, is independent of the full tuple.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix MulOpposite

variable {E F ι : Type*} [DivisionRing E] {n : ℕ}

/-- Appending one join to a path. -/
theorem affinePath_snoc (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (es : List (F × ι × ι)) (e : F × ι × ι) (a b : ι) :
    affinePath C A a (es ++ [e]) b =
      affinePath C A a es e.2.1 * C e.1 * copyBlock A e.2.2 b := by
  induction es generalizing a with
  | nil => rfl
  | cons d es ih => simp only [List.cons_append, affinePath, ih, mul_assoc]

omit [DivisionRing E] in
/-- Transposition in the opposite ring exchanges the two copy indices. -/
theorem opTr_copyBlock (A : Matrix (Fin n × ι) (Fin n × ι) E) (a b : ι) :
    opTr (copyBlock A a b) = copyBlock (opTr A) b a := rfl

/-- Reverse the order of the joins and exchange each matrix unit's indices. -/
def reverseJoins (es : List (F × ι × ι)) : List (F × ι × ι) :=
  es.reverse.map fun e => (e.1, e.2.2, e.2.1)

/-- The opposite transpose of a path is the path with reversed joins and swapped endpoints. -/
theorem opTr_affinePath (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (a b : ι) (es : List (F × ι × ι)) :
    opTr (affinePath C A a es b) =
      affinePath (fun f => opTr (C f)) (opTr A) b (reverseJoins es) a := by
  induction es generalizing a with
  | nil => exact opTr_copyBlock A a b
  | cons e es ih =>
    simp only [affinePath, opTr_mul, ih, reverseJoins, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, affinePath_snoc, opTr_copyBlock, mul_assoc]

/-- The opposite of a path row is the corresponding column in the opposite system. -/
theorem op_affinePath_row (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (u : Fin n → E)
    (a b : ι) (es : List (F × ι × ι)) (k : Fin n) :
    op ((u ᵥ* affinePath C A a es b) k) =
      (affinePath (fun f => opTr (C f)) (opTr A) b (reverseJoins es) a *ᵥ
        (fun i => op (u i))) k := by
  rw [← opTr_affinePath]
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.op_sum, MulOpposite.op_mul, opTr]

/-- The left span of the path rows, represented as a right span over the opposite division ring. -/
noncomputable def pathRows (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (u : Fin n → E) :
    Submodule (Eᵐᵒᵖ)ᵐᵒᵖ (Fin n → Eᵐᵒᵖ) :=
  pathColumns (fun f => opTr (C f)) (opTr A) (fun i => op (u i))

/-- The opposite of every path row belongs to the represented left span. -/
theorem pathRow_mem (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (u : Fin n → E)
    (a b : ι) (es : List (F × ι × ι)) :
    (fun i => op ((u ᵥ* affinePath C A a es b) i)) ∈ pathRows C A u := by
  simp_rw [op_affinePath_row]
  exact pathColumn_mem _ _ _ _ _ _

private theorem opTr_one {σ : Type*} [DecidableEq σ] :
    opTr (1 : Matrix σ σ E) = 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j <;> simp [opTr, Matrix.one_apply, h, Ne.symm]

/-- Opposite transposition preserves matrix invertibility. -/
def opTrUnit {σ : Type*} [Fintype σ] [DecidableEq σ] (A : (Matrix σ σ E)ˣ) :
    (Matrix σ σ Eᵐᵒᵖ)ˣ where
  val := opTr (A : Matrix σ σ E)
  inv := opTr (↑A⁻¹ : Matrix σ σ E)
  val_inv := by rw [← opTr_mul, Units.inv_mul, opTr_one]
  inv_val := by rw [← opTr_mul, Units.mul_inv, opTr_one]

variable {K : Type*} [Field K] [Algebra K E] [Fintype F]

/-- Evaluating the opposite-transposed pencil at transposed matrices transposes the evaluation
over the opposite ring. -/
theorem opTr_tensMat (C : F → Matrix (Fin n) (Fin n) E) (H : F → Matrix ι ι K) :
    opTr (tensMat C H) = tensMat (fun f => opTr (C f)) (fun f => (H f)ᵀ) := by
  refine Matrix.ext fun ⟨r, a⟩ ⟨s, b⟩ => ?_
  simp only [opTr, tensMat, Finset.op_sum, MulOpposite.op_mul, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  change op (algebraMap K E (H f b a)) * op (C f s r) =
    op (C f s r) * op (algebraMap K E (H f b a))
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, Algebra.commutes]

variable [Fintype ι] [DecidableEq ι]

end Counting
