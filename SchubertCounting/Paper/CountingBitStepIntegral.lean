module

public import SchubertCounting.Paper.CountingBitStepRowReduce
public import SchubertCounting.Paper.CountingJoinMinorSpace
public import SchubertCounting.Paper.CountingFPNormRank
public import SchubertCounting.Paper.CountingRankRoundMain
public import SchubertCounting.Paper.CountingRankSecondBound

/-! # Integral solutions of linear systems over `D((π))`

The column assertion of Lemma 8.19: an equation `R x = z` has an integral solution if and only if
the order test (8.20) holds, and then the solution can be read from an invertible submatrix
`R_{I,J}` of size the rank of `R` as `x_J = R_{I,J}⁻¹ z_I`, zero off `J`. The proof is the row
reduction of `Counting.BitStep.PivotState`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields

variable {D : Type*} [DivisionRing D]

section Order

/-- The order of a series is `⊤` exactly for the zero series. -/
theorem ordL_eq_top {x : Laur D} : ordL x = ⊤ ↔ x = 0 := by
  unfold ordL
  split_ifs with h <;> simp [h]

/-- Vanishing coefficients below `c` bound the order from below. -/
theorem le_ordL_of_coeff {x : Laur D} {c : ℤ} (h : ∀ j < c, coeffL x j = 0) :
    (c : WithTop ℤ) ≤ ordL x := by
  by_cases hx : x = 0
  · rw [(ordL_eq_top).mpr hx]
    exact le_top
  · rw [ordL_of_ne hx, WithTop.coe_le_coe]
    by_contra hlt
    exact coeffL_ordZ hx (h _ (not_le.mp hlt))

/-- A lower bound for the order kills the coefficients below it. -/
theorem coeff_of_le_ordL {x : Laur D} {c : ℤ} (h : (c : WithTop ℤ) ≤ ordL x) :
    ∀ j < c, coeffL x j = 0 := by
  intro j hj
  by_cases hx : x = 0
  · rw [hx]
    rfl
  · rw [ordL_of_ne hx, WithTop.coe_le_coe] at h
    exact coeffL_lt_ordZ (by omega)

/-- An integral combination of series has order at least the least order of the series. -/
theorem inf_le_ordL_dotProduct {k : Type*} [Fintype k] (a x : k → Laur D)
    (hx : ∀ j, IsIntL (x j)) : Finset.univ.inf (fun j => ordL (a j)) ≤ ordL (a ⬝ᵥ x) := by
  by_cases htop : Finset.univ.inf (fun j => ordL (a j)) = ⊤
  · have ha : ∀ j, a j = 0 := fun j =>
      (ordL_eq_top).mp ((Finset.inf_eq_top_iff _ _).mp htop j (Finset.mem_univ _))
    have h0 : a ⬝ᵥ x = 0 := by simp [dotProduct, ha]
    rw [h0, (ordL_eq_top).mpr rfl]
    exact le_top
  · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hc]
    have ha : ∀ j, ∀ i < c, coeffL (a j) i = 0 := fun j =>
      coeff_of_le_ordL (by rw [hc]; exact Finset.inf_le (Finset.mem_univ j))
    apply le_ordL_of_coeff
    intro i hi
    rw [dotProduct, coeffL_sum]
    exact Finset.sum_eq_zero fun j _ => (coeffL_mul_low (ha j) (hx j)).1 i (by omega)

end Order

section Columns

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The order test (8.20) for the columns of `R` and the column `z`: for every row `θ`, the
order of `θ z` is at least the least order of an entry of `θ R`. -/
def ColumnOrderTest (R : Matrix m n (Laur D)) (z : m → Laur D) : Prop :=
  ∀ θ : m → Laur D, Finset.univ.inf (fun j => ordL ((θ ᵥ* R) j)) ≤ ordL (θ ⬝ᵥ z)

variable {R : Matrix m n (Laur D)}

/-- The solution read from a complete reduction: the pivot variables are the transformed right
side at the pivot rows and the other variables are zero. -/
noncomputable def PivotState.sol (S : PivotState R) (z : m → Laur D) : n → Laur D :=
  ∑ q ∈ S.piv, Pi.single q.2 ((S.W *ᵥ z) q.1)

/-- After a complete reduction the order test makes the transformed right side integral, and
zero outside the pivot rows; the pivot solution is an integral solution. -/
theorem PivotState.sol_spec (S : PivotState R) (hS : S.Complete) (z : m → Laur D)
    (hz : ColumnOrderTest R z) : (∀ j, IsIntL (S.sol z j)) ∧ R *ᵥ S.sol z = z := by
  set z' := S.W *ᵥ z with hz'
  have hrow (i : m) : Finset.univ.inf (fun j => ordL ((S.W * R) i j)) ≤ ordL (z' i) := hz (S.W i)
  have hint (q : m × n) (hq : q ∈ S.piv) : IsIntL (z' q.1) := by
    apply isIntL_iff_ordL.mpr
    refine le_trans ?_ (hrow q.1)
    exact Finset.le_inf fun j _ => isIntL_iff_ordL.mp (S.row_int q hq j)
  have hzero (i : m) (hi : i ∉ S.rows) : z' i = 0 := by
    have htop : Finset.univ.inf (fun j => ordL ((S.W * R) i j)) = ⊤ :=
      (Finset.inf_eq_top_iff _ _).mpr fun j _ => (ordL_eq_top).mpr (hS i hi j)
    have h := hrow i
    rw [htop, top_le_iff] at h
    exact (ordL_eq_top).mp h
  have happ (j : n) : S.sol z j = ∑ q ∈ S.piv, if j = q.2 then z' q.1 else 0 := by
    simp only [PivotState.sol, Finset.sum_apply, Pi.single_apply, hz']
  refine ⟨fun j => ?_, ?_⟩
  · rw [happ]
    exact isIntL_sum _ fun q hq => by
      split_ifs
      · exact hint q hq
      · exact isIntL_zero
  · have hM : (S.W * R) *ᵥ S.sol z = z' := by
      funext i
      change ∑ j, (S.W * R) i j * S.sol z j = z' i
      simp only [happ, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      have hterm (q : m × n) (hq : q ∈ S.piv) :
          (∑ j, if j = q.2 then (S.W * R) i j * z' q.1 else 0) = if i = q.1 then z' q.1 else 0 := by
        rw [Finset.sum_ite_eq' Finset.univ q.2, ite_eq_left (Finset.mem_univ _), S.col_unit q hq i]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hi : i ∈ S.rows
      · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hi
        rw [Finset.sum_eq_single q₀ (fun q hq hne => ?_) (fun h => absurd hq₀ h), ite_eq_left rfl]
        rw [ite_eq_right]
        exact fun h => hne (S.row_inj q hq q₀ hq₀ h.symm)
      · rw [hzero i hi]
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [ite_eq_right]
        rintro rfl
        exact hi (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    calc R *ᵥ S.sol z = (S.W' * (S.W * R)) *ᵥ S.sol z := by
          rw [← Matrix.mul_assoc, S.inv_mul, Matrix.one_mul]
      _ = z := by
          rw [← Matrix.mulVec_mulVec, hM, hz', Matrix.mulVec_mulVec, S.inv_mul, Matrix.one_mulVec]

/-- **Lemma 8.19**, first assertion (columns): `R x = z` has an integral solution if and only if
the order test (8.20) holds. -/
theorem integral_columns_iff (R : Matrix m n (Laur D)) (z : m → Laur D) :
    (∃ x : n → Laur D, (∀ j, IsIntL (x j)) ∧ R *ᵥ x = z) ↔ ColumnOrderTest R z := by
  constructor
  · rintro ⟨x, hx, rfl⟩ θ
    rw [Matrix.dotProduct_mulVec]
    exact inf_le_ordL_dotProduct _ x hx
  · intro hz
    obtain ⟨S, hS⟩ := PivotState.exists_complete R
    exact ⟨S.sol z, S.sol_spec hS z hz⟩

end Columns

end Counting.BitStep
