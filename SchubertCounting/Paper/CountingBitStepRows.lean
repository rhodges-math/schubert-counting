module

public import SchubertCounting.Paper.CountingBitStepPivots
public import SchubertCounting.Paper.CountingJoinMinorOpposite

/-! # Integral row solutions (Lemma 8.19, row assertion)

The row assertion of Lemma 8.19 for `y C = z`. Column reduction of `C` by right multiples is row
reduction of the opposite transpose `reverseLaur C` over `D((π))ᵒᵖ`, so the row statements are
the column statements of `Counting.BitStep.integral_columns_iff` and
`Counting.BitStep.integral_columns_pivots` for `reverseLaur C`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields MulOpposite FixedJoin

variable {D : Type*} [DivisionRing D]

section Opposite

variable {k m n : Type*}

/-- The opposite coefficients of a vector over `D((π))`. -/
noncomputable def oppVec (v : k → Laur D) : k → Laur Dᵐᵒᵖ := fun i => laurOpp D (op (v i))

/-- Taking opposite coefficients is injective. -/
theorem oppVec_injective : Function.Injective (oppVec (D := D) (k := k)) := by
  intro v w h
  funext i
  exact op_injective ((laurOpp D).injective (congrFun h i))

/-- Every vector over the opposite series has opposite coefficients of a vector. -/
theorem oppVec_surjective (v : k → Laur Dᵐᵒᵖ) : ∃ w : k → Laur D, oppVec w = v :=
  ⟨fun i => unop ((laurOpp D).symm (v i)), funext fun i => by
    change laurOpp D (op (unop ((laurOpp D).symm (v i)))) = v i
    rw [op_unop, RingEquiv.apply_symm_apply]⟩

/-- Opposite coefficients as an additive map. -/
noncomputable def laurOppAdd : Laur D →+ Laur Dᵐᵒᵖ :=
  (laurOpp D).toAddMonoidHom.comp (opAddEquiv : Laur D ≃+ (Laur D)ᵐᵒᵖ).toAddMonoidHom

/-- Opposite coefficients commute with finite sums. -/
theorem laurOpp_sum {ι : Type*} (s : Finset ι) (f : ι → Laur D) :
    laurOpp D (op (∑ i ∈ s, f i)) = ∑ i ∈ s, laurOpp D (op (f i)) :=
  map_sum laurOppAdd f s

/-- Opposite coefficients preserve integrality. -/
theorem isIntL_laurOpp (x : Laur D) : IsIntL (laurOpp D (op x)) ↔ IsIntL x := by
  rw [isIntL_iff_ordL, isIntL_iff_ordL, ordL_laurOpp]

variable [Fintype m] [Fintype n]

omit [Fintype m] in
/-- Opposite transposition turns `y C` into a matrix-vector product. -/
theorem reverseLaur_mulVec (C : Matrix n m (Laur D)) (y : n → Laur D) :
    reverseLaur C *ᵥ oppVec y = oppVec (y ᵥ* C) := by
  funext j
  change ∑ i, laurOpp D (op (C i j)) * laurOpp D (op (y i)) =
    laurOpp D (op (∑ i, y i * C i j))
  rw [laurOpp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← map_mul, ← op_mul]

omit [Fintype n] in
/-- Opposite transposition turns `C θ` into a vector-matrix product. -/
theorem oppVec_vecMul (C : Matrix n m (Laur D)) (θ : m → Laur D) :
    oppVec θ ᵥ* reverseLaur C = oppVec (C *ᵥ θ) := by
  funext i
  change ∑ j, laurOpp D (op (θ j)) * laurOpp D (op (C i j)) =
    laurOpp D (op (∑ j, C i j * θ j))
  rw [laurOpp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← map_mul, ← op_mul]

omit [Fintype n] in
/-- Opposite coefficients reverse a dot product. -/
theorem oppVec_dotProduct (θ z : m → Laur D) :
    oppVec θ ⬝ᵥ oppVec z = laurOpp D (op (z ⬝ᵥ θ)) := by
  change ∑ j, laurOpp D (op (θ j)) * laurOpp D (op (z j)) = laurOpp D (op (∑ j, z j * θ j))
  rw [laurOpp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← map_mul, ← op_mul]

end Opposite

section Rows

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The order test of Lemma 8.19 for the rows of `C` and the row `z`: for every column `θ`, the
order of `z θ` is at least the least order of an entry of `C θ`. -/
def RowOrderTest (C : Matrix n m (Laur D)) (z : m → Laur D) : Prop :=
  ∀ θ : m → Laur D, Finset.univ.inf (fun i => ordL ((C *ᵥ θ) i)) ≤ ordL (z ⬝ᵥ θ)

omit [DecidableEq m] [DecidableEq n] in
/-- The row test for `C` is the column test for its opposite transpose. -/
theorem rowOrderTest_iff (C : Matrix n m (Laur D)) (z : m → Laur D) :
    RowOrderTest C z ↔ ColumnOrderTest (reverseLaur C) (oppVec z) := by
  constructor
  · intro h θ'
    obtain ⟨θ, rfl⟩ := oppVec_surjective θ'
    rw [oppVec_vecMul, oppVec_dotProduct, ordL_laurOpp]
    simpa only [oppVec, ordL_laurOpp] using h θ
  · intro h θ
    have h' := h (oppVec θ)
    rw [oppVec_vecMul, oppVec_dotProduct, ordL_laurOpp] at h'
    simpa only [oppVec, ordL_laurOpp] using h'

/-- **Lemma 8.19**, row assertion: `y C = z` has an integral row solution if and only if
`ord(z θ) ≥ min_i ord((C θ)_i)` for every column `θ`. -/
theorem integral_rows_iff (C : Matrix n m (Laur D)) (z : m → Laur D) :
    (∃ y : n → Laur D, (∀ i, IsIntL (y i)) ∧ y ᵥ* C = z) ↔ RowOrderTest C z := by
  rw [rowOrderTest_iff, ← integral_columns_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨oppVec y, fun i => (isIntL_laurOpp _).mpr (hy i), reverseLaur_mulVec C y⟩
  · rintro ⟨y', hy', h⟩
    obtain ⟨y, rfl⟩ := oppVec_surjective y'
    refine ⟨y, fun i => (isIntL_laurOpp _).mp (hy' i), oppVec_injective ?_⟩
    rw [← reverseLaur_mulVec, h]

end Rows

section RowPivots

variable {a n : ℕ}

/-- **Lemma 8.19**, row assertion: if `C` has rank `r`, there is an invertible `r × r` submatrix
`C_{I,J}` such that, whenever the row test holds, the row with `y_I = z_J C_{I,J}⁻¹` and all other
coordinates zero is an integral solution of `y C = z`. -/
theorem integral_rows_pivots (C : Matrix (Fin n) (Fin a) (Laur D)) (r : ℕ)
    (hr : rightRank C = r) :
    ∃ (I : Fin r → Fin n) (J : Fin r → Fin a) (P : (Matrix (Fin r) (Fin r) (Laur D))ˣ),
      P.val = C.submatrix I J ∧ Function.Injective I ∧
      ∀ z, RowOrderTest C z → ∀ y : Fin n → Laur D,
        (∀ k, y (I k) = ((fun k => z (J k)) ᵥ* (P⁻¹).val) k) → (∀ i ∉ Set.range I, y i = 0) →
        (∀ i, IsIntL (y i)) ∧ y ᵥ* C = z := by
  obtain ⟨r', I', J', P', hP', hJ', ⟨N, hN⟩, hrank', hclaim⟩ := exists_pivot_minor (reverseLaur C)
  have hsub : reverseLaur (C.submatrix J' I') = P'.val := by
    rw [hP']
    rfl
  have hunit : IsUnit (C.submatrix J' I') := (reverseLaur_isUnit _).mp (hsub ▸ P'.isUnit)
  have hCN : C = unreverseLaur N * C.submatrix J' id := by
    apply reverseLaur_injective
    rw [reverseLaur_mul, reverseLaur_unreverseLaur]
    exact hN
  have hrC : rightRank C = r' := by
    refine le_antisymm ?_ ?_
    · rw [hCN]
      refine (rightRank_mul_le _ _).trans ?_
      simpa using rightRank_le_card (unreverseLaur N)
    · rw [← (FPNormRank.rightRank_eq_iff_isUnit _).mpr hunit]
      exact rightRank_submatrix_le C J' I'
  obtain rfl : r' = r := hrC.symm.trans hr
  obtain ⟨P, hP⟩ := hunit
  refine ⟨J', I', P, hP, hJ', fun z hz y hyI hy0 => ?_⟩
  have hinv : reverseLaur (P⁻¹).val = (P'⁻¹).val := by
    symm
    apply Units.inv_eq_of_mul_eq_one_left
    rw [← hsub, ← hP, ← reverseLaur_mul, P.mul_inv, reverseLaur_one]
  have hcl := hclaim (oppVec z) ((rowOrderTest_iff C z).mp hz) (oppVec y) (fun k => ?_)
    (fun j hj => ?_)
  · refine ⟨fun i => (isIntL_laurOpp _).mp (hcl.1 i), oppVec_injective ?_⟩
    rw [← reverseLaur_mulVec, hcl.2]
  · change laurOpp D (op (y (J' k))) = _
    rw [hyI k, ← hinv]
    have h := congrFun (reverseLaur_mulVec (P⁻¹).val (fun k => z (I' k))) k
    exact h.symm
  · change laurOpp D (op (y j)) = 0
    rw [hy0 j hj, op_zero, map_zero]

end RowPivots

end Counting.BitStep
