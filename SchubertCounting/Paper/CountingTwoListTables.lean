module

public import SchubertCounting.Paper.CountingTwoListMiddleTables
public import SchubertCounting.Paper.CountingOrderMinCorrect
public import SchubertCounting.Paper.CountingFixedJoinScalarOrdinary
public import SchubertCounting.Paper.CountingOrderSignedMinimum
public import SchubertCounting.Paper.CountingFixedJoinDetGeneric
public import SchubertCounting.Paper.CountingFixedJoinDetSwap
public import SchubertCounting.Paper.CountingFixedJoinComputedModel

/-!
# Lemma 8.29 at the tables `A_α(S_X, S_Y)`, `S_X ∈ 𝒯_X`, `S_Y ∈ 𝒯_Y`

For the computed tuples `T_X`, `T_Y` (given by their codes, anchors `0`) and a pencil of size
`1 ≤ t ≤ N`:
* an invertible evaluation at any pair of table points forces the evaluation at `(T_X, T_Y)` to
  be invertible (with `scalarBlocks_tables`, the table evaluations are all singular or all
  invertible);
* if `A_α(T_X, T_Y)` is invertible, the block selected by rows `u`, `v` vanishes at every pair
  when the intrinsic order `productScalarIntrinsicOrder C cost u v` is `+∞`, and otherwise every
  table block is integral after multiplication by `π^{-d}` and the coefficient of `π^d` is nonzero
  at `(T_X, T_Y)` (Lemma 8.29 (i)).

The proof follows Lemma 8.29: with `S_X` fixed, the table pencil is a pencil in the second list over
`K(π)` (`passiveXCoeffs`), evaluated at `S_Y`; the preservation of determinant orders for the second
list with bound `4 h_X s + 1` and the passive model of the generic second list give the
invertibility, and Proposition 7.48 the orders.

* `tableOrders_of_model`: **Lemma 8.29** at the tables of a specialization model.
-/

@[expose] public section

namespace Counting.OrderMin

open Complexity FPLinearAlgebra LinearProgramming FixedJoin ScalarBlocks Matrix SkewFields

noncomputable section

attribute [local irreducible] cycS

/-- The cyclic coefficient ring with adjoined central rational variables is a division ring. -/
local instance twoListTablesCyclicFractionDivisionRing (k ι : Type*) [Field k] [Fintype ι]
    (m : ℕ) : DivisionRing (CentralMultivar.Frac (RationalCyclicDivision k m) ι) :=
  foldedFractionDivisionRing (RationalCyclicDivision k m) ι

private local instance splitLaurField (k : Type*) [Field k] (m : ℕ) :
    Field (Laur (RationalVarField k (Fin (m + 1)))) :=
  Laurent.instField (RationalVarField k (Fin (m + 1)))

private local instance splitVarField (k ι : Type*) [Field k] (m : ℕ) :
    Field (RationalVarField (Laur (RationalVarField k (Fin (m + 1)))) ι) :=
  inferInstanceAs
    (Field (FractionRing (MvPolynomial ι (Laur (RationalVarField k (Fin (m + 1)))))))

/-- A join point index has the size of the join point. -/
theorem card_joinIndex {ι : Type*} (h : ℕ) (p : JoinPoint ι) :
    Fintype.card (p.Index h) = p.size h := by
  rw [← Fintype.card_fin (p.size h)]
  exact Fintype.card_congr (p.finIndex h).symm

/-- A join point has size at most `2h`. -/
theorem joinPoint_size_le {ι : Type*} (h : ℕ) (p : JoinPoint ι) : p.size h ≤ 2 * h := by
  cases p <;> simp only [JoinPoint.size] <;> omega

section Model

variable {E D S : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D]
  {g r t hX hY h : ℕ}

/-- **Lemma 8.29 at the tables, for a specialization model.** If the first tuple of a model
`M` also preserves fullness over the free extension (bound `t + 1`), then:
* an invertible evaluation at any pair of table points forces `A_α(T_X, T_Y)` to be invertible;
* if `A_α(T_X, T_Y)` is invertible, the block selected by rows `u`, `v` vanishes at every pair
  when `productScalarIntrinsicOrder C a u v = ⊤`, and has least order `d` over all pairs,
  attained at `(T_X, T_Y)`, when it is `d`. -/
theorem tableOrders_of_model [Finite E] (M : ProductScalarModel E D S (Fin g) (Fin r) t hX hY h)
    (hRational : PreservesFullness (RingHom.id (FreeExtension E (Fin r)))
      (fun l => (optLetter M.TX l).map FreeExtension.coeffIncl) (t + 1))
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) E) (a : Fin g ⊕ Fin r → ℤ) :
    let W := OrderPrice.valuedCoefficients C a
    (∀ p, IsUnit (productLaurPencil W M.TX M.TY M.eX M.eY p) →
      IsUnit (productLaurPencil W M.TX M.TY M.eX M.eY (.base, .base))) ∧
    (IsUnit (productLaurPencil W M.TX M.TY M.eX M.eY (.base, .base)) → ∀ u v : Fin t → E,
      (productScalarIntrinsicOrder C a u v = ⊤ →
        ∀ p, productLaurOutput W M.TX M.TY M.eX M.eY (MNSeries.C ∘ u) (MNSeries.C ∘ v) p =
          0) ∧
      ∀ d : ℤ, productScalarIntrinsicOrder C a u v = d →
        ProductHasOrder (productLaurOutput W M.TX M.TY M.eX M.eY (MNSeries.C ∘ u)
          (MNSeries.C ∘ v)) d) := by
  intro W
  have hx : 0 < hX := Nat.zero_lt_of_lt M.eX.isLt
  have hy : 0 < hY := Nat.zero_lt_of_lt M.eY.isLt
  have ht : 0 < t := M.states_pos
  have hCmp {t' : ℕ} (ht' : t' ≤ t + 1)
      (P : Option (Fin g ⊕ Fin r) → Matrix (Fin t') (Fin t') (Laur E)) :
      detOrder (letterPencilLaur (activeXCoeffs P M.Y)) = detOrder (twoGroupPencilLaur P) :=
    (detOrder_activeXCoeffs_eq_twoGroup_swap M.split M.constMap M.split_const M.Y M.split_pos hx
      M.passive (by nlinarith) P M.TX M.active ht' hRational ht').trans
      (detOrder_twoGroupPencilLaur_swap P)
  refine ⟨fun p hp => ?_, fun hU u v => ?_⟩
  · obtain ⟨px, py⟩ := p
    let C₀ := passiveXCoeffs W (joinPointTuple M.TX M.eX px)
    let e := (Equiv.prodCongr (Equiv.refl (Fin t × px.Index hX)) (py.finIndex hY)).trans
      (Equiv.prodAssoc (Fin t) (px.Index hX) (py.Index hY))
    have hEval := letterTensorLaur_passiveXCoeffs W M.TX M.TY M.eX M.eY px py
    have h₁ := hp.map (Matrix.reindexRingEquiv (Laur E) e.symm)
    change IsUnit ((productLaurPencil W M.TX M.TY M.eX M.eY (px, py)).submatrix e e) at h₁
    rw [hEval] at h₁
    have hg := letterPencilLaur_isUnit_of_tensor (RingHom.id E) _ (joinPoint_size_pos hy py)
      (fun _ _ _ _ => mul_comm _ _) C₀ h₁
    have hcard : Fintype.card (Fin t × px.Index hX) ≤ 7 * hX * t + 1 := by
      rw [Fintype.card_prod, Fintype.card_fin, card_joinIndex]
      have := Nat.mul_le_mul_left t (joinPoint_size_le hX px)
      nlinarith
    have h₂ := (passiveSplit_evaluation_isUnit_iff M.split (algebraMap E D) M.constMap
      M.split_const M.Y M.split_pos M.passive (fun _ _ _ _ => mul_comm _ _) hcard C₀).mpr hg
    rw [evalDivisionPencil_passiveXCoeffs W (joinPointTuple M.TX M.eX px)
      (joinPointTuple_none _ _ _) M.Y] at h₂
    have hsq : IsUnit (M.square W) := by
      by_contra hn
      let f := px.finIndex hX
      have hs := letterTensorLaur_singular (RingHom.id D) (activeXCoeffs W M.Y) hn
        (fun l => ((joinPointTuple M.TX M.eX px l).submatrix f f).map (algebraMap E D))
        (joinPoint_size_pos hx px)
        (fun l i j y => Algebra.commutes (joinPointTuple M.TX M.eX px l (f i) (f j)) y)
      rw [letterTensorLaur_eq_tensMat_reindex] at hs
      exact hs (h₂.map (Matrix.reindexRingEquiv (Laur D)
        (Equiv.prodCongr (Equiv.refl (Fin t)) f).symm))
    exact (M.base_unit W (Nat.le_succ t)).mpr hsq
  · have hsq : IsUnit (M.square W) := (M.base_unit W (Nat.le_succ t)).mp hU
    let J := hsq.unit
    have hBase : detOrder J.val = detOrder (twoGroupCostedPencil C a) :=
      (hCmp (Nat.le_succ t) W).trans
        (congrArg detOrder (OrderPrice.twoGroupPencilLaur_valued C a))
    have hBorder := (hCmp le_rfl
      (OrderPrice.valuedCoefficients (productOrderBorder C u v) a)).trans
        (congrArg detOrder (OrderPrice.twoGroupPencilLaur_valued (productOrderBorder C u v) a))
    have hδ := scalarActiveOrder_eq_deltas C a M.Y u v J rfl hBase hBorder
    refine ⟨fun htop p => ?_, fun d hd => ?_⟩
    · have hz : genericScalarOutput J (mapL (algebraMap E D) ∘ MNSeries.C ∘ u)
          (mapL (algebraMap E D) ∘ MNSeries.C ∘ v) = 0 := by
        by_contra hne
        rw [ordL_of_ne hne] at hδ
        exact WithTop.coe_ne_top (hδ.trans htop)
      exact productLaurOutput_eq_zero_of_generic M.split M.constMap M.split_const
        M.Y M.split_pos M.passive (by nlinarith) W M.TX M.TY M.eX M.eY _ _ M.active le_rfl
        M.fixed (by nlinarith) J rfl hz p
    · have hne : genericScalarOutput J (mapL (algebraMap E D) ∘ MNSeries.C ∘ u)
          (mapL (algebraMap E D) ∘ MNSeries.C ∘ v) ≠ 0 := by
        intro hz
        rw [hz] at hδ
        have h0 : ordL (0 : Laur (MNSeries (CostGroup (Fin g) 0) D)) = ⊤ := by
          unfold ordL
          exact ite_eq_left rfl
        exact WithTop.top_ne_coe (h0.symm.trans (hδ.trans hd))
      have hO := M.hasOrder W (MNSeries.C ∘ u) (MNSeries.C ∘ v) J rfl hne
      rw [ordL_of_ne hne] at hδ
      have hd' := WithTop.coe_eq_coe.mp (hδ.trans hd)
      rwa [hd'] at hO

end Model

end

end Counting.OrderMin
