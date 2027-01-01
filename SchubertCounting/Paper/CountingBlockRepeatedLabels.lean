module

public import SchubertCounting.Paper.CountingBlockStdLabelProduct
public import SchubertCounting.Paper.CountingMembershipCode
public import Mathlib.Algebra.BigOperators.Fin

/-! # Repeated direct sums of consistent labels -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA SchubertIntersections SeriesFields

private theorem exists_stdChartLabels_zero (u v w : Equiv.Perm (Fin 0)) :
    ∃ j₀ : StdChartLabels u v w, ∀ j, j = j₀ ∧ j.val.weight = 1 := by
  have hc : schubertCoefficient u v w ≠ 0 := by rw [schubertCoefficient_rank_zero]; decide
  obtain ⟨hb, hu, hv⟩ := chart_conditions_of_coeff_ne_zero u v w hc
  let a : Equiv.Perm (Fin 0) := Fin.revPerm * u
  let a' : Equiv.Perm (Fin 0) := Fin.revPerm * v
  let z : Equiv.Perm (Fin 0) := Fin.revPerm * w
  let b := numLower 0
  let T := valuedTarget (stdWeight (n := 0))
  have hd : numParams a a' z = 0 := by
    change numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) = 0
    rw [numParams_eq_length u v w hb hu hv, Subsingleton.elim w 1, CoxeterSystem.length_one]
  let q (i : Fin (numParams a a' z)) : IterPuiseux b := Fin.elim0 ((finCongr hd) i)
  have hT := isValuedTarget_valuedTarget (stdWeight (n := 0))
  have hq : ChartSolution a a' z T q := (chartSolution_iff_inverseShear_upper
    (bruhatLE_rev_mul_iff.mpr hu) (bruhatLE_rev_mul_iff.mpr hv)
    hT.1 (fun i => Fin.elim0 i) q).mpr
      ⟨fun i => Fin.elim0 ((finCongr hd) i), fun i => Fin.elim0 i⟩
  let X := {p // ChartSolution a a' z T p}
  let x₀ : X := ⟨q, hq⟩
  let _ : Subsingleton X := ⟨fun x y => Subtype.ext (funext fun i => Fin.elim0 ((finCongr hd) i))⟩
  obtain ⟨lab, hs, -, hcF⟩ := exists_chartLabelMap_of_lex u v w hb hu hv _
    linearIndependent_stdWeight isStrictMonge_stdWeight
  refine ⟨lab x₀, fun j => ?_⟩
  obtain ⟨x, hx⟩ := hs j
  have hj : j = lab x₀ := hx.symm.trans (congrArg lab (Subsingleton.elim x x₀))
  have hNonempty : Nonempty {x // lab x = j} := ⟨⟨x, hx⟩⟩
  let _ : Nonempty {x // lab x = j} := hNonempty
  let _ : Subsingleton {x // lab x = j} := ⟨fun r s => Subtype.ext (Subsingleton.elim r.val s.val)⟩
  exact ⟨hj, (hcF j).symm.trans Nat.card_unique⟩

private def stdChartLabels_finCongr {m n : ℕ} (h : m = n) (u v w : Equiv.Perm (Fin m)) :
    StdChartLabels ((finCongr h).permCongr u) ((finCongr h).permCongr v)
        ((finCongr h).permCongr w) ≃
      StdChartLabels u v w := by
  subst n
  exact Equiv.refl _

private theorem stdChartLabels_finCongr_weight {m n : ℕ} (h : m = n)
    (u v w : Equiv.Perm (Fin m)) (j) :
    (stdChartLabels_finCongr h u v w j).val.weight = j.val.weight := by
  subst n
  rfl

private def consFunEquiv (k : ℕ) (J : Type*) : J × (Fin k → J) ≃ (Fin (k + 1) → J) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := Prod.ext (Fin.cons_zero (α := fun _ : Fin (k + 1) => J) p.1 p.2)
    (Fin.tail_cons (α := fun _ : Fin (k + 1) => J) p.1 p.2)
  right_inv f := Fin.cons_self_tail f

/-- Consistent labels of the repeated triple are tuples of the component
labels. The exponent weight is the product of the component weights. -/
theorem exists_stdChartLabels_repeatPerm_equiv {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) (hc : schubertCoefficient u v w ≠ 0) (k : ℕ) :
    ∃ e : StdChartLabels (repeatBlockPerm u k) (repeatBlockPerm v k) (repeatBlockPerm w k) ≃
        (Fin k → StdChartLabels u v w), ∀ j, j.val.weight = ∏ i, (e j i).val.weight := by
  induction k with
  | zero =>
    let E := StdChartLabels (repeatBlockPerm u 0) (repeatBlockPerm v 0) (repeatBlockPerm w 0)
    have h : 0 * n = 0 := Nat.zero_mul n
    let u₀ := (finCongr h).permCongr (repeatBlockPerm u 0)
    let v₀ := (finCongr h).permCongr (repeatBlockPerm v 0)
    let w₀ := (finCongr h).permCongr (repeatBlockPerm w 0)
    let e₀ : StdChartLabels u₀ v₀ w₀ ≃ E :=
      stdChartLabels_finCongr h (repeatBlockPerm u 0) (repeatBlockPerm v 0) (repeatBlockPerm w 0)
    obtain ⟨j₀, hj⟩ := exists_stdChartLabels_zero u₀ v₀ w₀
    let eZero : E ≃ (Fin 0 → StdChartLabels u v w) :=
      { toFun := fun _ i => Fin.elim0 i,
        invFun := fun _ => e₀ j₀,
        left_inv := fun j => (congrArg e₀ (hj (e₀.symm j)).1.symm).trans (e₀.apply_symm_apply j),
        right_inv := fun _ => funext fun i => Fin.elim0 i }
    refine ⟨eZero, fun j => ?_⟩
    rw [Fin.prod_univ_zero]
    have hw : (e₀ (e₀.symm j)).val.weight = (e₀.symm j).val.weight :=
      stdChartLabels_finCongr_weight _ _ _ _ _
    exact ((congrArg (fun j : E => j.val.weight) (e₀.apply_symm_apply j).symm).trans hw).trans
      (hj (e₀.symm j)).2
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    let uk := repeatBlockPerm u k
    let vk := repeatBlockPerm v k
    let wk := repeatBlockPerm w k
    have hbal := (chart_conditions_of_coeff_ne_zero u v w hc).1
    have hbal' : FinitaryPerm.finiteLength w =
        FinitaryPerm.finiteLength u + FinitaryPerm.finiteLength v := by
      simpa only [coxeterLength_eq_finLength] using hbal
    have hck : schubertCoefficient uk vk wk ≠ 0 := by
      change schubertCoefficient (repeatBlockPerm u k) (repeatBlockPerm v k)
        (repeatBlockPerm w k) ≠ 0
      rw [schubertCoefficient_repeatBlockPerm u v w hbal' k]
      exact pow_ne_zero k hc
    obtain ⟨eS, hS⟩ := exists_stdChartLabels_blockSum_equiv uk vk wk u v w hck hc
    let eC := stdChartLabels_finCongr (Nat.succ_mul k n).symm
      (blockSumPerm uk u) (blockSumPerm vk v) (blockSumPerm wk w)
    refine ⟨eC.trans (eS.trans ((Equiv.prodCongr (Equiv.refl _) e).trans (consFunEquiv k _))),
      fun j => ?_⟩
    have hC : (eC j).val.weight = j.val.weight := stdChartLabels_finCongr_weight _ _ _ _ j
    change j.val.weight =
      ∏ i, (Fin.cons (α := fun _ : Fin (k + 1) => StdChartLabels u v w)
        (eS (eC j)).1 (e (eS (eC j)).2) i).val.weight
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← hC, hS, he]

end Counting
