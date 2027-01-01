module

public import SchubertCounting.Paper.CountingFixedJoinProductFactorAssembly

/-! # Assembling integral witness blocks at a passive table point -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {E γ : Type} [Field E] [Fintype γ] {β : Type*} [Fintype β] [DecidableEq β]
  {s h : ℕ}

/-- The right constraint on a single active copy retains every passive column. -/
def passiveRightBlock (Q : γ → Matrix (Fin s) (Fin h) (Laur E)) :
    Matrix (Fin s) (Fin h × γ) (Laur E) :=
  Matrix.of fun i j => Q j.2 i j.1

/-- The left constraint on a single active copy retains every passive row. -/
def passiveLeftBlock (F : γ → Matrix (Fin h) (Fin s) (Laur E)) :
    Matrix (Fin h × γ) (Fin s) (Laur E) :=
  Matrix.of fun i j => F i.2 i.1 j

/-- Integral right blocks solve the repeated right constraint simultaneously. -/
theorem passiveRightWitness_of_blocks
    (Q : γ → Matrix (Fin s) (Fin h) (Laur E))
    (Z : Matrix (Fin s × β) (β × γ) (Laur E))
    (hBlocks : ∀ a : β, ∃ R : Matrix (Fin h × γ) (β × γ) (Laur E),
      IsIntMat R ∧ passiveRightBlock Q * R = Z.submatrix (fun i => (i, a)) id) :
    ∃ R : Matrix ((Fin h × β) × γ) (β × γ) (Laur E),
      IsIntMat R ∧ passiveFactorRight Q * R = Z := by
  classical
  choose R hInt hEq using hBlocks
  let R' : Matrix ((Fin h × β) × γ) (β × γ) (Laur E) :=
    Matrix.of fun i j => R i.1.2 (i.1.1, i.2) j
  refine ⟨R', fun i j => hInt i.1.2 (i.1.1, i.2) j, Matrix.ext fun ⟨i, a⟩ j => ?_⟩
  have he := congrArg (fun M : Matrix (Fin s) (β × γ) (Laur E) => M i j) (hEq a)
  change (passiveFactorRight Q * R' : Matrix (Fin s × β) (β × γ) (Laur E)) (i, a) j = Z (i, a) j
  rw [show Z (i, a) j =
      (passiveRightBlock Q * R a : Matrix (Fin s) (β × γ) (Laur E)) i j from he.symm]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passiveFactorRight, passiveRightBlock,
    R', copyDiag, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- Integral left blocks give a single repeated left factor. -/
theorem passiveLeftWitness_of_blocks
    (F : γ → Matrix (Fin h) (Fin s) (Laur E))
    (Z : Matrix (β × γ) (Fin s × β) (Laur E))
    (hBlocks : ∀ a : β, ∃ L : Matrix (β × γ) (Fin h × γ) (Laur E),
      IsIntMat L ∧ L * passiveLeftBlock F = Z.submatrix id (fun j => (j, a))) :
    ∃ L : Matrix (β × γ) ((Fin h × β) × γ) (Laur E),
      IsIntMat L ∧ L * passiveFactorLeft F = Z := by
  classical
  choose L hInt hEq using hBlocks
  let L' : Matrix (β × γ) ((Fin h × β) × γ) (Laur E) :=
    Matrix.of fun i j => L j.1.2 i (j.1.1, j.2)
  refine ⟨L', fun i j => hInt j.1.2 i (j.1.1, j.2), Matrix.ext fun i ⟨j, a⟩ => ?_⟩
  have he := congrArg (fun M : Matrix (β × γ) (Fin s) (Laur E) => M i j) (hEq a)
  change (L' * passiveFactorLeft F : Matrix (β × γ) (Fin s × β) (Laur E)) i (j, a) = Z i (j, a)
  rw [show Z i (j, a) =
      (L a * passiveLeftBlock F : Matrix (β × γ) (Fin s) (Laur E)) i j from he.symm]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passiveFactorLeft, passiveLeftBlock,
    L', copyDiag, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp [mul_ite]

end Counting.FixedJoin
