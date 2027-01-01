module

public import SchubertCounting.Paper.CountingDivisionRingDetIntegral
public import SchubertCounting.Paper.CountingDivisionRingPivotPrefix

/-! # Determinant orders (Lemma 7.25)

Let `D` be a division ring with a valuation `μ : D → Γ ∪ {+∞}` into a totally ordered abelian
group `Γ`. The determinant order `orddet_μ M` (`divisionRingDetOrder`) of an invertible square
`M` is the sum of the values of its Gaussian pivots; for a singular `M` it is `+∞`
(`divisionRingDetOrder_eq_top_iff`).

* `detOrder_eq_pivots` is (7.24): for a Bruhat normal form `M = L P_ρ B` (lower unitriangular
  `L`, invertible upper triangular `B`), `orddet_μ M = ∑_i μ(B_ii)`, the sum of the values of
  the pivots; `divisionRingDetOrder_eq_pivotSum` gives the same sum in any row order.
* `det_order` is **Lemma 7.25**: `orddet_μ (M₁ M₂) = orddet_μ M₁ + orddet_μ M₂`, and an integral
  `M₁` has `orddet_μ M₁ ≥ 0`, with equality exactly when its reduction over the residue division
  ring is invertible. The second assertion is `divisionRingDetOrder_integral`, proved by choosing
  a nonzero pivot of minimum value, clearing its row and column by elementary operations that
  preserve the determinant order and invertibility after reduction, and recursing.
* `detOrder_map_eq`: a ring endomorphism `ψ` with `μ ∘ ψ = μ` preserves determinant orders,
  since it maps a Bruhat normal form of `M` to one of `ψ(M)` with pivots `ψ(B_ii)`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {D Γ : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- **(7.24).** For a Bruhat normal form `M = L P_ρ B` of an invertible square, the determinant
order is the sum of the values of the pivots `B_ii`. -/
theorem detOrder_eq_pivots (ν : AddValuation D (WithTop Γ)) {m : ℕ}
    {M : (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ} (F : LowerBruhatForm M) :
    divisionRingDetOrder ν M.val = ↑(∑ i, val0 ν (F.upper.val i i)) := by
  have hM : M.val = F.lower.val * permBlock F.perm * F.upper.val := by
    have h := congrArg Units.val F.factor_eq
    rw [Units.val_mul, Units.val_mul] at h
    exact h
  rw [hM, divisionRingDetOrder_mul,
    divisionRingDetOrder_mul, divisionRingDetOrder_lowerUni ν F.lowerUni,
    divisionRingDetOrder_upper_diag ν F.upperBorel]
  rw [divisionRingDetOrder_perm, zero_add, zero_add]

/-- **Lemma 7.25.** Determinant order is additive, `orddet_μ (M₁ M₂) = orddet_μ M₁ + orddet_μ M₂`
(with `+∞` for singular squares). If `M₁ = A` is integral, then `orddet_μ M₁ ≥ 0`, with equality
if and only if the reduction `Ā` over the residue division ring is invertible. -/
theorem det_order (ν : AddValuation D (WithTop Γ)) {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) D) :
    divisionRingDetOrder ν (M₁ * M₂) = divisionRingDetOrder ν M₁ + divisionRingDetOrder ν M₂ ∧
      ∀ A : Matrix (Fin n) (Fin n) ν.toValuation.integer,
        M₁ = A.map ν.toValuation.integer.subtype →
          0 ≤ divisionRingDetOrder ν M₁ ∧
            (divisionRingDetOrder ν M₁ = 0 ↔ IsUnit (A.map (divisionRingReduce ν))) := by
  refine ⟨divisionRingDetOrder_mul ν M₁ M₂, fun A hA => ?_⟩
  subst hA
  exact divisionRingDetOrder_integral ν A

private theorem detOrder_map_singular (ψ : D →+* D) {n : ℕ} {A : Matrix (Fin n) (Fin n) D}
    (hA : ¬ IsUnit A) : ¬ IsUnit (A.map ψ) := by
  obtain ⟨v, hv, hAv⟩ := exists_ker_of_not_isUnit hA
  rw [SkewFields.isUnit_iff_mulVec_eq_zero]
  intro h
  apply hv
  have hz := h (ψ ∘ v) (by
    funext i
    rw [← RingHom.map_mulVec, hAv]
    simp)
  funext i
  have hi := congrFun hz i
  rw [Function.comp_apply, Pi.zero_apply, map_eq_zero_iff ψ ψ.injective] at hi
  exact hi

private theorem detOrder_map_unit (ν : AddValuation D (WithTop Γ)) (ψ : D →+* D)
    (hψ : ∀ x, ν (ψ x) = ν x) {m : ℕ} (M : (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ) :
    divisionRingDetOrder ν (M.val.map ψ) = divisionRingDetOrder ν M.val := by
  obtain ⟨F, _⟩ := exists_lowerBruhatForm_gaussian M
  have hM : M.val.map ψ = F.lower.val.map ψ * permBlock F.perm * F.upper.val.map ψ := by
    have h := congrArg (fun X : (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ => X.val.map ψ)
      F.factor_eq
    simp only [Units.val_mul, Matrix.map_mul] at h
    rw [h]
    change _ * (permBlock F.perm).map ψ * _ = _
    rw [permBlock_map_hom]
  have hL : IsLowerUni (F.lower.val.map ψ) :=
    ⟨fun r c h => by rw [Matrix.map_apply, F.lowerUni.1 r c h, map_zero],
      fun k => by rw [Matrix.map_apply, F.lowerUni.2 k, map_one]⟩
  have hU : InUpperBorel (F.upper.val.map ψ) :=
    ⟨fun r c h => by rw [Matrix.map_apply, F.upperBorel.1 r c h, map_zero],
      fun k => by rw [Matrix.map_apply]; exact (F.upperBorel.2 k).map ψ⟩
  rw [hM, divisionRingDetOrder_mul, divisionRingDetOrder_mul, divisionRingDetOrder_lowerUni ν hL,
    divisionRingDetOrder_perm, divisionRingDetOrder_upper_diag ν hU, zero_add, zero_add,
    detOrder_eq_pivots ν F]
  congr 2
  funext i
  simp only [Matrix.map_apply, val0, hψ]

/-- A ring endomorphism `ψ` of `D` with `μ ∘ ψ = μ` preserves determinant orders:
`orddet_μ ψ(M) = orddet_μ M`. -/
theorem detOrder_map_eq (ν : AddValuation D (WithTop Γ)) (ψ : D →+* D)
    (hψ : ∀ x, ν (ψ x) = ν x) {n : ℕ} (A : Matrix (Fin n) (Fin n) D) :
    divisionRingDetOrder ν (A.map ψ) = divisionRingDetOrder ν A := by
  cases n with
  | zero => rw [divisionRingDetOrder_empty, divisionRingDetOrder_empty]
  | succ m =>
    by_cases hA : IsUnit A
    · obtain ⟨M, rfl⟩ := hA
      exact detOrder_map_unit ν ψ hψ M
    · rw [(divisionRingDetOrder_eq_top_iff ν A).mpr hA,
        (divisionRingDetOrder_eq_top_iff ν _).mpr (detOrder_map_singular ψ hA)]

/-- A scalar square `x Id_n` has determinant order `n μ(x)`, for `x ≠ 0`. -/
theorem detOrder_scalar (ν : AddValuation D (WithTop Γ)) {n : ℕ} {x : D} (hx : x ≠ 0) :
    divisionRingDetOrder ν (diagonal fun _ : Fin n => x) = ↑(n • val0 ν x) := by
  have hU : InUpperBorel (diagonal fun _ : Fin n => x) :=
    ⟨fun r c h => diagonal_apply_ne _ (ne_of_gt h), fun k => by
      rw [diagonal_apply_eq]; exact hx.isUnit⟩
  rw [divisionRingDetOrder_upper_diag ν hU]
  simp only [diagonal_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

end Counting
