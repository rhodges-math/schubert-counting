module

public import SchubertCounting.Paper.CountingRankEvalDomainGeneric
public import Mathlib.Algebra.Module.Projective

/-!
# Rank certificates over a division ring (for the common domain)

A matrix `M` of rank `ρ` over a division ring `E` factors as `M = A B` with `A` of `ρ`
independent columns and `B` onto, and there are `P`, `Q` with `P A = I_ρ` and `B Q = I_ρ`
(`exists_rank_factor`). At any evaluation where these identities persist, the rank is at most
and at least `ρ` times the size; this realizes the choice of a full square of that order by
elimination, with its inversion, for the lower bound, and the rank bound for the upper.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module MulOpposite

variable {E : Type*} [DivisionRing E]

/-- The matrix of a right-linear map `g : Eⁿ → Eᵐ`: its columns are the images of the unit
columns. -/
def linMat {m n : Type*} [DecidableEq n] (g : (n → E) →ₗ[Eᵐᵒᵖ] (m → E)) : Matrix m n E :=
  fun i j => g (Pi.single j 1) i

/-- The matrix of a right-linear map acts on columns as the map. -/
theorem linMat_mulVec {m n : Type*} [Fintype n] [DecidableEq n]
    (g : (n → E) →ₗ[Eᵐᵒᵖ] (m → E)) (v : n → E) : linMat g *ᵥ v = g v := by
  have hv : v = ∑ j, op (v j) • (Pi.single j 1 : n → E) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  ext i
  simp [linMat, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply]

/-- Right scalars pass through matrix products. -/
theorem mulVec_opSmul {m n : Type*} [Fintype n] (N : Matrix m n E) (a : E) (w : n → E) :
    N *ᵥ (op a • w) = op a • (N *ᵥ w) :=
  (mulVecRight N).map_smul _ _

/-- Two matrices with the same products with all columns are equal. -/
theorem matrix_eq_of_mulVec {m n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix m n E}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

/-- **Rank certificates.** A matrix of rank `ρ` over a division ring is `A B` with `P A = I` and
`B Q = I`. -/
theorem exists_rank_factor {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m n E) :
    ∃ (A : Matrix m (Fin (rightRank M)) E) (B : Matrix (Fin (rightRank M)) n E)
      (P : Matrix (Fin (rightRank M)) m E) (Q : Matrix n (Fin (rightRank M)) E),
      M = A * B ∧ P * A = 1 ∧ B * Q = 1 := by
  set V := LinearMap.range (mulVecRight M)
  set b := Module.finBasis Eᵐᵒᵖ V
  set A : Matrix m (Fin (rightRank M)) E := fun i c => (b c : m → E) i
  have hcol : ∀ j, M *ᵥ Pi.single j 1 ∈ V := fun j => ⟨_, rfl⟩
  set B : Matrix (Fin (rightRank M)) n E := fun c j => unop (b.repr ⟨_, hcol j⟩ c)
  have hAv : ∀ u, A *ᵥ u = ((∑ c, op (u c) • b c : V) : m → E) := fun u => by
    ext i
    simp [A, Matrix.mulVec, dotProduct, Finset.sum_apply]
  have hMAB : M = A * B := by
    refine matrix_eq_of_mulVec fun v => ?_
    rw [← Matrix.mulVec_mulVec]
    have hv : v = ∑ j, op (v j) • (Pi.single j 1 : n → E) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_opSmul, mulVec_opSmul, mulVec_opSmul]
    congr 1
    have hB : B *ᵥ Pi.single j 1 = fun c => unop (b.repr ⟨_, hcol j⟩ c) := by
      ext c; simp [B, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hAv, hB]
    simp only [op_unop]
    exact (congrArg Subtype.val (b.sum_repr ⟨_, hcol j⟩)).symm
  -- `A` is injective
  have hAinj : LinearMap.ker (mulVecRight A) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    rw [mulVecRight_apply, hAv] at hu
    have h0 : (∑ c, op (u c) • b c : V) = 0 := Subtype.ext hu
    have := Fintype.linearIndependent_iff.mp b.linearIndependent (fun c => op (u c)) h0
    funext c
    exact op_injective (this c)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hAinj
  -- `B` is onto
  have hBsurj : LinearMap.range (mulVecRight B) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro u
    have hu : A *ᵥ u ∈ V := by
      rw [hAv]; exact (∑ c, op (u c) • b c : V).2
    obtain ⟨v, hv⟩ := hu
    refine ⟨v, ?_⟩
    have := congrArg g (show mulVecRight A (mulVecRight B v) = mulVecRight A u by
      rw [mulVecRight_apply, mulVecRight_apply, Matrix.mulVec_mulVec, ← hMAB]
      exact hv)
    have h1 : ∀ w, g (mulVecRight A w) = w := fun w => by
      rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
    rw [h1, h1] at this
    exact this
  obtain ⟨g', hg'⟩ := LinearMap.exists_rightInverse_of_surjective _ hBsurj
  refine ⟨A, B, linMat g, linMat g', hMAB, ?_, ?_⟩
  · refine matrix_eq_of_mulVec fun u => ?_
    rw [← Matrix.mulVec_mulVec, linMat_mulVec, Matrix.one_mulVec]
    exact congrArg (· u) hg
  · refine matrix_eq_of_mulVec fun u => ?_
    rw [← Matrix.mulVec_mulVec, linMat_mulVec, Matrix.one_mulVec]
    exact congrArg (· u) hg'

end Counting
