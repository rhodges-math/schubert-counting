module

public import SchubertCounting.Paper.CountingRankOptAdapt

/-!
# The rank upper bound of the maximum normalized rank

For a right subspace `L` of `𝔻^r` put `C(L) = ∑_i C_i L`. Since `M(Y)` takes `L^{⊕h}` into
`C(L)^{⊕h}`, its rank divided by `h` is at most `r - dim L + dim C(L)`.

* `rightRank_add_le_mul`: Sylvester's inequality `rank M + rank B ≤ rank MB + N`;
* `rankKronR A = A ⊗ I_h` for rectangular `A`; `rightNullity_kronR` (`A ⊗ I_h` is injective
  with `A`);
* `rank_secondMat_le`: **`rank M(Y) ≤ (n - dim L + dim C(L)) h` for every `L`.**
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Sylvester

variable {E : Type*} [DivisionRing E]

/-- The rank is at most the number of columns. -/
theorem rightRank_le_card {m n : Type*} [Fintype n] (A : Matrix m n E) :
    rightRank A ≤ Fintype.card n := by
  have := rightRank_add_rightNullity A
  omega

/-- `rank AZ ≤ rank A`. -/
theorem rightRank_mul_le {m n p : Type*} [Fintype n] [Fintype p] (A : Matrix m n E)
    (Z : Matrix n p E) : rightRank (A * Z) ≤ rightRank A := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨Z *ᵥ v, by simp [mulVecRight_apply, Matrix.mulVec_mulVec]⟩

/-- **Sylvester's inequality** `rank M + rank B ≤ rank MB + N`. -/
theorem rightRank_add_le_mul {N P : Type*} [Fintype N] [Fintype P] (M : Matrix N N E)
    (B : Matrix N P E) : rightRank M + rightRank B ≤ rightRank (M * B) + Fintype.card N := by
  let W := LinearMap.range (mulVecRight B)
  let f := (mulVecRight M).domRestrict W
  have hrange : LinearMap.range f = LinearMap.range (mulVecRight (M * B)) := by
    rw [LinearMap.range_domRestrict]
    have : mulVecRight (M * B) = (mulVecRight M).comp (mulVecRight B) :=
      LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, mulVecRight_apply, Matrix.mulVec_mulVec]
    rw [this, LinearMap.range_comp]
  have hker : finrank Eᵐᵒᵖ (LinearMap.ker f) ≤ rightNullity M := by
    rw [LinearMap.ker_domRestrict]
    have e := (Submodule.equivMapOfInjective W.subtype W.injective_subtype
      ((rightKer M).comap W.subtype)).finrank_eq
    change finrank Eᵐᵒᵖ ((rightKer M).comap W.subtype) ≤ _
    rw [e]
    exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange] at hrn
  have h2 := rightRank_add_rightNullity M
  change finrank Eᵐᵒᵖ (LinearMap.range (mulVecRight (M * B))) + _ = finrank Eᵐᵒᵖ W at hrn
  change rightRank M + finrank Eᵐᵒᵖ W ≤ rightRank (M * B) + _
  unfold rightRank at h2 ⊢
  omega

end Sylvester

section Kron

variable {α : Type*} {h : ℕ}

/-- `A ⊗ I_h` for a rectangular `A`; rows `(i, a)`, columns `(j, b)`. -/
def rankKronR [Zero α] {m n : Type*} (A : Matrix m n α) : Matrix (m × Fin h) (n × Fin h) α :=
  fun p q => if p.2 = q.2 then A p.1 q.1 else 0

variable {E : Type*} [DivisionRing E]

/-- `A ⊗ I_h` has trivial kernel when `A` does. -/
theorem rightNullity_kronR {m n : Type*} [Fintype n] {A : Matrix m n E}
    (hA : rightNullity A = 0) : rightNullity (rankKronR (h := h) A) = 0 := by
  have hA' : rightKer A = ⊥ := Submodule.finrank_eq_zero.mp hA
  refine Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr fun v hv => ?_)
  rw [Submodule.mem_bot]
  funext q
  have hb : A *ᵥ (fun j => v (j, q.2)) = 0 := by
    funext i
    have := congrFun (mem_rightKer.mp hv) (i, q.2)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, rankKronR, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply] at this ⊢
    rw [← this]
  have : (fun j => v (j, q.2)) ∈ rightKer A := mem_rightKer.mpr hb
  rw [hA', Submodule.mem_bot] at this
  exact congrFun this q.1

end Kron

end Counting
