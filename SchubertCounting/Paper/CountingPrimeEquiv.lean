module

public import SchubertCounting.Paper.CountingPrimeScalar

/-!
# Consistency as a property of `Δ` and `Ĝ` at the costs

The cost comparisons show that consistency is equivalent to `Δ ≠ 0`, integrality of `Ĝ` and the
prescribed support of its reduction. For a label at the weights (6.18) and the integer costs:
* `isLowOrd_scalarDelta`: the order of `Δ` is the cost of the monomial of least value of `Δ₀`;
* `isLowOrd_scaledNum`: the order of `𝒩_{ef}` is the cost of the monomial of least value of
  `D_{ef}`, shifted by the costs of `t_j / μ_e`;
* `hatVal_eq_zero_iff`, `hatVal_pos_iff`: the value of `Ĝ_{ej}` is zero (positive) exactly when
  `ord 𝒩_{ef} = ord Δ` (`>`), since the difference compared has small digits in the cost radix;
* `isConsistent_iff_costConsistent`: **the equivalence**.
-/

@[expose] public section

namespace Counting

open MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)}
  (hL : L.IsLabel z) (hn : 0 < n)
include hL hn

/-- **The order of `Δ`** is the cost of the monomial `k₀` of least value of `Δ₀`, with
coefficient `Δ₀[k₀]`. -/
theorem isLowOrd_scalarDelta (hD : anchorDet a a' z L ≠ 0) :
    IsLowOrd (scalarDelta a a' z L (qCost (sqSize a' z) L))
      (monoWt a a' z (qCost (sqSize a' z) L) (lowExp (L.values stdWeight) (anchorDet a a' z L))) ∧
    scalarDelta a a' z L (qCost (sqSize a' z) L)
      (monoWt a a' z (qCost (sqSize a' z) L) (lowExp (L.values stdWeight) (anchorDet a a' z L))) =
      (anchorDetZ a a' z L).coeff (lowExp (L.values stdWeight) (anchorDet a a' z L)) := by
  have hS : anchorDetZ a a' z L ∈ insert (anchorDetZ a a' z L) (Set.range
      fun p : LowerPos n × AllowedPos z => cramerNumZ a a' z L p.1 p.2) := Set.mem_insert _ _
  have hlow : lowExp (L.values stdWeight) (anchorDet a a' z L) ∈ (anchorDetZ a a' z L).support := by
    rw [support_anchorDetZ]; exact lowExp_mem _ hD
  have h := costPoly_low (qCost (sqSize a' z) L) 0 hlow fun m hm hne => by
    have := qCost_lowExp_lt hL hn hS hm (by rwa [anchorDetZ_map])
    rw [anchorDetZ_map, monoWt_eq_sum, monoWt_eq_sum] at this
    exact this
  rw [scalarDelta, monoWt_eq_sum]
  rw [add_zero] at h
  exact ⟨h.2, h.1⟩

/-- **The order of `𝒩_{ef}`** is the cost of the monomial `k₁` of least value of `D_{ef}` plus
the costs of `t_j / μ_e`, which is `τ_j - τ_e` since `ν μ_e = ω_e`. -/
theorem isLowOrd_scaledNum (e : LowerPos n) (f : AllowedPos z) (hD : cramerNum a a' z L e f ≠ 0) :
    IsLowOrd (scaledNum a a' z L (qCost (sqSize a' z) L) (tCost (sqSize a' z) L) e f)
      (monoWt a a' z (qCost (sqSize a' z) L)
        (lowExp (L.values stdWeight) (cramerNum a a' z L e f)) +
        (tCost (sqSize a' z) L (anchorRows z L f) - tCost (sqSize a' z) L e)) := by
  have hS : cramerNumZ a a' z L e f ∈ insert (anchorDetZ a a' z L) (Set.range
      fun p : LowerPos n × AllowedPos z => cramerNumZ a a' z L p.1 p.2) :=
    Set.mem_insert_of_mem _ ⟨(e, f), rfl⟩
  have hlow : lowExp (L.values stdWeight) (cramerNum a a' z L e f) ∈
      (cramerNumZ a a' z L e f).support := by
    rw [support_cramerNumZ]; exact lowExp_mem _ hD
  have h := costPoly_low (qCost (sqSize a' z) L)
    (tCost (sqSize a' z) L (anchorRows z L f) - tCost (sqSize a' z) L e) hlow fun m hm hne => by
      have := qCost_lowExp_lt hL hn hS hm (by rwa [cramerNumZ_map])
      rw [cramerNumZ_map, monoWt_eq_sum, monoWt_eq_sum] at this
      exact this
  rw [scaledNum, muWt_qCost _ hL hn, monoWt_eq_sum]
  exact h.2

omit hn in
/-- The value of `Ĝ_{ej}` at a nonzero numerator, as one vector. -/
theorem hatVal_eq_coe (e : LowerPos n) (f : AllowedPos z) (hD : cramerNum a a' z L e f ≠ 0)
    (hA0 : anchorDet a a' z L ≠ 0) :
    hatVal a a' z stdWeight L e f =
      ((toLex (expVal (L.values stdWeight) (lowExp (L.values stdWeight) (cramerNum a a' z L e f)) +
        stdWeight (anchorRows z L f) - stdWeight e -
        expVal (L.values stdWeight) (lowExp (L.values stdWeight) (anchorDet a a' z L))) :
          Lex (Fin (numLower n) → ℚ)) : WithTop (Lex (Fin (numLower n) → ℚ))) := by
  simp only [hatVal, hD, ↓reduceIte, monoVal_eq hL, expVal_lowExp _ hD, expVal_lowExp _ hA0]
  congr 2
  abel

/-- The cost of the compared difference. -/
theorem cost_compare (e : LowerPos n) (f : AllowedPos z) (hD : cramerNum a a' z L e f ≠ 0)
    (hA0 : anchorDet a a' z L ≠ 0) :
    IntDigits (L.weight : ℤ) (costDiff a a' z L)
      ((expVal (L.values stdWeight) (lowExp (L.values stdWeight) (cramerNum a a' z L e f)) +
        stdWeight (anchorRows z L f) - stdWeight e) -
        expVal (L.values stdWeight) (lowExp (L.values stdWeight) (anchorDet a a' z L))) ∧
    (L.weight : ℚ) * radixRead (costRadix (sqSize a' z) L)
      (expVal (L.values stdWeight) (lowExp (L.values stdWeight) (anchorDet a a' z L))) =
      ((monoWt a a' z (qCost (sqSize a' z) L)
        (lowExp (L.values stdWeight) (anchorDet a a' z L)) : ℤ) : ℚ) ∧
    (L.weight : ℚ) * radixRead (costRadix (sqSize a' z) L)
      (expVal (L.values stdWeight) (lowExp (L.values stdWeight) (cramerNum a a' z L e f)) +
        stdWeight (anchorRows z L f) - stdWeight e) =
      ((monoWt a a' z (qCost (sqSize a' z) L)
        (lowExp (L.values stdWeight) (cramerNum a a' z L e f)) +
        (tCost (sqSize a' z) L (anchorRows z L f) - tCost (sqSize a' z) L e) : ℤ) : ℚ) := by
  have hk0 : ∀ i, lowExp (L.values stdWeight) (anchorDet a a' z L) i ≤
      Fintype.card (AllowedPos z) := by
    refine exp_le_of_mem a a' z (L := L) (f := anchorDetZ a a' z L) (Set.mem_insert _ _) ?_
    rw [support_anchorDetZ]; exact lowExp_mem _ hA0
  have hk1 : ∀ i, lowExp (L.values stdWeight) (cramerNum a a' z L e f) i ≤
      Fintype.card (AllowedPos z) := by
    refine exp_le_of_mem a a' z (L := L) (f := cramerNumZ a a' z L e f)
      (Set.mem_insert_of_mem _ ⟨(e, f), rfl⟩) ?_
    rw [support_cramerNumZ]; exact lowExp_mem _ hD
  refine ⟨intDigits_costDiff hL hn hk0 hk1 _ _, (monoWt_qCost _ hL hn _).symm, ?_⟩
  rw [map_sub, map_add]
  push_cast
  rw [monoWt_qCost _ hL hn, tCost_cast, tCost_cast]
  ring

/-- **The value of `Ĝ_{ej}` is zero exactly when the orders agree.** -/
theorem hatVal_eq_zero_iff (e : LowerPos n) (f : AllowedPos z) (hD : cramerNum a a' z L e f ≠ 0)
    (hA0 : anchorDet a a' z L ≠ 0) :
    hatVal a a' z stdWeight L e f = 0 ↔
      monoWt a a' z (qCost (sqSize a' z) L) (lowExp (L.values stdWeight) (anchorDet a a' z L)) =
        monoWt a a' z (qCost (sqSize a' z) L)
          (lowExp (L.values stdWeight) (cramerNum a a' z L e f)) +
          (tCost (sqSize a' z) L (anchorRows z L f) - tCost (sqSize a' z) L e) := by
  obtain ⟨hdig, hu, hv⟩ := cost_compare hL hn e f hD hA0
  have h := costDiff_eq_iff (sqSize a' z) hL hn hdig
  rw [hu, hv, Int.cast_inj] at h
  rw [h, hatVal_eq_coe hL e f hD hA0, ← WithTop.coe_zero, WithTop.coe_inj, eq_comm,
    ← toLex_zero, toLex_inj, eq_comm, sub_eq_zero, eq_comm]

/-- **The value of `Ĝ_{ej}` is positive exactly when `ord 𝒩_{ef} > ord Δ`.** -/
theorem hatVal_pos_iff (e : LowerPos n) (f : AllowedPos z) (hD : cramerNum a a' z L e f ≠ 0)
    (hA0 : anchorDet a a' z L ≠ 0) :
    0 < hatVal a a' z stdWeight L e f ↔
      monoWt a a' z (qCost (sqSize a' z) L) (lowExp (L.values stdWeight) (anchorDet a a' z L)) <
        monoWt a a' z (qCost (sqSize a' z) L)
          (lowExp (L.values stdWeight) (cramerNum a a' z L e f)) +
          (tCost (sqSize a' z) L (anchorRows z L f) - tCost (sqSize a' z) L e) := by
  obtain ⟨hdig, hu, hv⟩ := cost_compare hL hn e f hD hA0
  have h := costDiff_lt_iff (sqSize a' z) hL hn hdig
  rw [hu, hv, Int.cast_lt] at h
  rw [h, hatVal_eq_coe hL e f hD hA0, ← WithTop.coe_zero, WithTop.coe_lt_coe, toLex_sub,
    sub_pos]
  rfl

omit hL hn in
/-- A polynomial over `ℤ[q]` vanishes exactly when its image over `ℂ[q]` does. -/
theorem map_int_eq_zero_iff (f : MvPolynomial (Fin (numParams a a' z)) ℤ) :
    MvPolynomial.map (Int.castRingHom ℂ) f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hs := support_map_of_injective f int_cast_injective (σ := Fin (numParams a a' z))
    rw [h, support_zero] at hs
    exact support_eq_empty.1 hs.symm
  · rintro rfl; simp

/-- **Consistency is a property of `Δ` and `Ĝ` at the costs**: a label is consistent
for the weights (6.18) exactly when `Δ ≠ 0`, `Ĝ` is integral, and its reduction is nonzero
exactly in the columns of the anchors, at the integer costs. -/
theorem isConsistent_iff_costConsistent :
    IsConsistent a a' z stdWeight L ↔
      CostConsistent a a' z L (qCost (sqSize a' z) L) (tCost (sqSize a' z) L) := by
  set κ := qCost (sqSize a' z) L
  set τ := tCost (sqSize a' z) L
  have hnum0 : ∀ e f, cramerNum a a' z L e f = 0 → scaledNum a a' z L κ τ e f = 0 :=
    fun e f h => by
      rw [← cramerNumZ_map, map_int_eq_zero_iff] at h
      rw [scaledNum, h, costPoly_zero]
  constructor
  · intro hA
    obtain ⟨hlo, -⟩ := isLowOrd_scalarDelta hL hn hA.1
    refine ⟨_, hlo, fun e f => ?_⟩
    by_cases hD : cramerNum a a' z L e f = 0
    · rw [hnum0 e f hD]
      refine ⟨fun _ _ => rfl, ?_⟩
      simp only [FunLike.coe_zero, Pi.zero_apply, ne_eq, not_true_eq_false, false_iff]
      intro heq
      have h0 := (hA.2 e f).1 heq
      simp only [hatVal, hD, ↓reduceIte] at h0
      exact WithTop.top_ne_zero h0
    · have hN := isLowOrd_scaledNum hL hn e f hD
      by_cases heq : anchorRows z L f = L.anchor e
      · have h0 := (hatVal_eq_zero_iff hL hn e f hD hA.1).1 ((hA.2 e f).1 heq)
        rw [← h0] at hN
        exact ⟨hN.2, iff_of_true hN.1 heq⟩
      · have h0 := (hatVal_pos_iff hL hn e f hD hA.1).1 ((hA.2 e f).2 heq)
        refine ⟨fun k hk => hN.2 k (hk.trans h0), iff_of_false (fun h => h (hN.2 _ h0)) heq⟩
  · rintro ⟨δ, hlo, hnum⟩
    have hA0 : anchorDet a a' z L ≠ 0 := by
      intro h
      rw [← anchorDetZ_map, map_int_eq_zero_iff] at h
      apply hlo.1
      rw [scalarDelta, h, costPoly_zero]
      rfl
    obtain ⟨hlo', -⟩ := isLowOrd_scalarDelta hL hn hA0
    have hδ := hlo.unique hlo'
    subst hδ
    refine ⟨hA0, fun e f => ?_⟩
    by_cases hD : cramerNum a a' z L e f = 0
    · have hne : anchorRows z L f ≠ L.anchor e := by
        intro heq
        apply (hnum e f).2.2 heq
        rw [hnum0 e f hD]
        rfl
      refine ⟨fun h => absurd h hne, fun _ => ?_⟩
      simp only [hatVal, hD, ↓reduceIte]
      exact WithTop.coe_lt_top _
    · have hN := isLowOrd_scaledNum hL hn e f hD
      have hge : monoWt a a' z κ (lowExp (L.values stdWeight) (anchorDet a a' z L)) ≤
          monoWt a a' z κ (lowExp (L.values stdWeight) (cramerNum a a' z L e f)) +
            (τ (anchorRows z L f) - τ e) := by
        by_contra hlt
        exact hN.1 ((hnum e f).1 _ (not_le.1 hlt))
      refine ⟨fun heq => (hatVal_eq_zero_iff hL hn e f hD hA0).2 ?_,
        fun hne => (hatVal_pos_iff hL hn e f hD hA0).2 ?_⟩
      · by_contra hne'
        exact ((hnum e f).2.2 heq) (hN.2 _ (lt_of_le_of_ne hge hne'))
      · refine lt_of_le_of_ne hge fun heq => hne ((hnum e f).2.1 ?_)
        rw [heq]
        exact hN.1

end Counting
