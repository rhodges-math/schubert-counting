import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Matrix.Mul

/-! # Ranks of matrices over a division ring

Over a division ring `E` a matrix `A` acts on columns from the left, and the scalars act on columns
from the right. So `f ↦ A f` is linear for the right action, i.e. for `Eᵐᵒᵖ`
(`SkewFields.mulVecRight`). Its kernel is the right kernel of `A`; `SkewFields.rightNullity A`
is its dimension and `SkewFields.rightRank A` the dimension of the span of the columns, with
`rightRank A + rightNullity A = n` (`SkewFields.rightRank_add_rightNullity`).

Ranks do not change when the entries are viewed in a larger division ring
(`SkewFields.rightNullity_map_subtype`): right-independent columns over a division subring `S`
stay independent over `E`, by expanding the coefficients in a basis of `E` as a left `S`-vector
space (`SkewFields.linearIndependent_map_of_smul_eq`). In particular,
elimination over `𝔻` gives the same rank over `𝒩`.
-/

namespace SkewFields

open Module MulOpposite

section Rank

variable {E : Type*} [DivisionRing E]

/-- A division ring is a one-dimensional right vector space over itself. -/
def opEquivSelf : E ≃ₗ[Eᵐᵒᵖ] Eᵐᵒᵖ where
  toFun := op
  invFun := unop
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- A division ring is finite dimensional over its opposite ring. -/
instance : Module.Finite Eᵐᵒᵖ E := Module.Finite.equiv (opEquivSelf (E := E)).symm

/-- A division ring has dimension one over its opposite ring. -/
theorem finrank_op_self : finrank Eᵐᵒᵖ E = 1 := by
  rw [(opEquivSelf (E := E)).finrank_eq, Module.finrank_self]

variable {m n : Type*} [Fintype n]

/-- Left multiplication of columns by a matrix, linear for the right scalar action. -/
def mulVecRight (A : Matrix m n E) : (n → E) →ₗ[Eᵐᵒᵖ] (m → E) where
  toFun f := A.mulVec f
  map_add' f g := Matrix.mulVec_add A f g
  map_smul' c f := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul_unop, RingHom.id_apply,
      Finset.sum_mul, mul_assoc]

/-- `mulVecRight A` is multiplication of columns by `A`. -/
theorem mulVecRight_apply (A : Matrix m n E) (f : n → E) : mulVecRight A f = A.mulVec f := rfl

/-- The right kernel of a matrix. -/
def rightKer (A : Matrix m n E) : Submodule Eᵐᵒᵖ (n → E) := LinearMap.ker (mulVecRight A)

/-- A column lies in the right kernel exactly when `A f = 0`. -/
theorem mem_rightKer {A : Matrix m n E} {f : n → E} : f ∈ rightKer A ↔ A.mulVec f = 0 :=
  Iff.rfl

/-- The dimension of the right kernel. -/
noncomputable def rightNullity (A : Matrix m n E) : ℕ := finrank Eᵐᵒᵖ (rightKer A)

/-- The rank: the dimension of the right span of the columns. -/
noncomputable def rightRank (A : Matrix m n E) : ℕ :=
  finrank Eᵐᵒᵖ (LinearMap.range (mulVecRight A))

/-- The columns `n → E` have dimension `|n|` over `Eᵐᵒᵖ`. -/
theorem finrank_columns : finrank Eᵐᵒᵖ (n → E) = Fintype.card n := by
  rw [Module.finrank_pi_fintype]
  simp [finrank_op_self]

/-- Rank and nullity add up to the number of columns. -/
theorem rightRank_add_rightNullity (A : Matrix m n E) :
    rightRank A + rightNullity A = Fintype.card n := by
  rw [rightRank, rightNullity, rightKer, LinearMap.finrank_range_add_finrank_ker, finrank_columns]

end Rank

section Transfer

variable {K E : Type*} [DivisionRing K] [DivisionRing E] [Module K E] (φ : K →+* E)
  (hφ : ∀ (s : K) (e : E), s • e = φ s * e)
include hφ

/-- Right-independent columns over `K` stay right independent over `E`, when `E` is a left
`K`-vector space through `φ`. -/
theorem linearIndependent_map_of_smul_eq {m ι : Type*} [Fintype ι] {v : ι → m → K}
    (hv : LinearIndependent Kᵐᵒᵖ v) :
    LinearIndependent Eᵐᵒᵖ (fun j x => φ (v j x) : ι → m → E) := by
  classical
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg j
  set b := Module.Basis.ofVectorSpace K E
  have hrow : ∀ x, ∑ i, φ (v i x) * unop (g i) = 0 := fun x => by
    have := congrFun hg x
    simpa [smul_eq_mul_unop] using this
  have hcoef : ∀ β, ∑ i, op (b.repr (unop (g i)) β) • v i = 0 := by
    intro β
    ext x
    have h0 := congrArg (fun e => b.repr e β) (hrow x)
    simp only [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h0
    rw [Finset.sum_apply, Pi.zero_apply, ← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul_unop, unop_op, ← hφ, map_smul, Finsupp.smul_apply,
      smul_eq_mul]
  have hzero : ∀ β, b.repr (unop (g j)) β = 0 := fun β => by
    have := hv _ (hcoef β) j
    simpa using this
  have : unop (g j) = 0 := by
    rw [← b.repr.injective.eq_iff, map_zero]
    ext β
    exact hzero β
  simpa using congrArg op this

end Transfer

section Subfield

variable {E : Type*} [DivisionRing E] (S : Subfield E) {m n : Type*} [Fintype n]

/-- Ranks of matrices over a division subring do not change in the larger division ring. -/
theorem rightNullity_map_subtype (A : Matrix m n S) :
    rightNullity (A.map ((↑) : S → E)) = rightNullity A := by
  set A' := A.map ((↑) : S → E) with hA'
  have hφ : ∀ (s : S) (e : E), s • e = (S.subtype s) * e := fun _ _ => rfl
  have hmap : ∀ f : n → S, A'.mulVec (fun x => (f x : E)) = fun x => ((A.mulVec f) x : E) := by
    intro f; ext x
    simp [A', Matrix.mulVec, dotProduct]
  -- the nullity can only grow
  have h1 : rightNullity A ≤ rightNullity A' := by
    let bK := Module.finBasis Sᵐᵒᵖ (rightKer A)
    have hli := linearIndependent_map_of_smul_eq S.subtype hφ
      (bK.linearIndependent.map' (rightKer A).subtype (Submodule.ker_subtype _))
    have hmem : ∀ j, (fun x => S.subtype (((rightKer A).subtype (bK j)) x)) ∈ rightKer A' := by
      intro j
      have h := (bK j).2
      rw [mem_rightKer] at h ⊢
      change A'.mulVec (fun x => ((bK j : n → S) x : E)) = 0
      rw [hmap, h]
      rfl
    let w : Fin (finrank Sᵐᵒᵖ (rightKer A)) → rightKer A' := fun j => ⟨_, hmem j⟩
    have hw : LinearIndependent Eᵐᵒᵖ w := LinearIndependent.of_comp (rightKer A').subtype hli
    have := hw.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    exact this
  -- the rank can only grow
  have h2 : rightRank A ≤ rightRank A' := by
    let bR := Module.finBasis Sᵐᵒᵖ (LinearMap.range (mulVecRight A))
    have hli := linearIndependent_map_of_smul_eq S.subtype hφ
      (bR.linearIndependent.map' (LinearMap.range (mulVecRight A)).subtype
        (Submodule.ker_subtype _))
    have hmem : ∀ j, (fun x => S.subtype (((LinearMap.range (mulVecRight A)).subtype (bR j)) x))
        ∈ LinearMap.range (mulVecRight A') := by
      intro j
      obtain ⟨f, hf⟩ := (bR j).2
      refine ⟨fun x => (f x : E), ?_⟩
      rw [mulVecRight_apply, hmap, ← mulVecRight_apply, hf]
      rfl
    let w : Fin (finrank Sᵐᵒᵖ (LinearMap.range (mulVecRight A))) →
        LinearMap.range (mulVecRight A') := fun j => ⟨_, hmem j⟩
    have hw : LinearIndependent Eᵐᵒᵖ w :=
      LinearIndependent.of_comp (LinearMap.range (mulVecRight A')).subtype hli
    have := hw.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    exact this
  have e1 := rightRank_add_rightNullity A
  have e2 := rightRank_add_rightNullity A'
  omega

end Subfield

end SkewFields
