module

public import SchubertCounting.Paper.CountingGenericCountGraphEval
public import SchubertCounting.Paper.CountingCharTwoScalarMinReduced

/-! # Comparing chart values with the scalar rational function test -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial Matrix GaussSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem aeval_eq_trivial_weightedGauss {ι : Type} [Fintype ι]
    (ν : AddValuation K (WithTop ℝ)) (x : ι → K) (hx : ∀ i, x i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hInd : LinearIndependent ℚ (fun i => val0 ν (x i))) (P : MvPolynomial ι k) :
    ν (aeval x P) = weightedGauss zeroConstantValuation (gaussCosts (fun i => val0 ν (x i))) P := by
  classical
  let U (i : ι) := val0 ν (x i)
  let w := gaussCosts U
  have hw (m : ι →₀ ℕ) : w m = ∑ i, m i • U i := by
    change gaussCosts U m = _
    rw [gaussCosts, Finsupp.liftAddHom_apply, Finsupp.sum_fintype]
    · rfl
    · exact fun i => zero_nsmul (U i)
  by_cases hp : P = 0
  · rw [hp, map_zero, ν.map_zero, weightedGauss_zero]
  obtain ⟨m, hm, hn, hv, hmin⟩ :=
    exists_aeval_monomial_value ν (AddMonoidHom.id ℝ) hConst hx hInd hp
  have ht {e : ι →₀ ℕ} (he : e ∈ P.support) :
      weightedTerm zeroConstantValuation w P e = ↑(w e) := by
    rw [weightedTerm, zeroConstantValuation_of_ne (mem_support_iff.mp he), zero_add]
  change ν (aeval x P) = P.support.inf (weightedTerm zeroConstantValuation w P)
  rw [← coe_val0 ν hn, hv, ← hw]
  refine le_antisymm (Finset.le_inf fun e he => ?_) ((Finset.inf_le hm).trans_eq (ht hm))
  rw [ht he, WithTop.coe_le_coe]
  by_cases h : e = m
  · rw [h]
  · rw [hw, hw]
    exact (hmin e he h).le

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
local notation "Q" => Fin (numParams a a' z)
local notation "V" => ScalarGraphVar a a' z
local notation "Lab" => Label n (numParams a a' z)

/-- For independent target values, label consistency agrees with the
scalar incidence test over the Gauss-valued rational function field in the
parameters and the anchor coordinates. -/
theorem labelConsistentAt_iff_scalarMinGraphTest
    (ν : AddValuation K (WithTop ℝ)) (L : Lab) (hL : L.IsLabel z)
    (T : Matrix (Fin n) (Fin n) K) (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (r : Q → K) (hr : ∀ i, r i ≠ 0) (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hCarry : LabelCarriesValues L (fun e => val0 ν (T e.row e.col)) (fun i => val0 ν (r i))) :
    let ω (e : LowerPos n) := val0 ν (T e.row e.col)
    let W (i : Q) := val0 ν (r i)
    let A := ω ∘ anchorRows z L
    let v := weightedGaussFrac (zeroConstantValuation (K := k)) (gaussCosts (Sum.elim W A))
    LabelConsistentAt (k := k) ν L hL T r ↔
      ScalarMinGraphTest v ((scalarGraphInc a a' z).map (scalarIntegralGraphMap a a' z))
        (anchorRows z L) A ω := by
  let J := anchorRows z L
  let g (e : LowerPos n) := T e.row e.col
  let ω (e : LowerPos n) := val0 ν (g e)
  let W (i : Q) := val0 ν (r i)
  let A := ω ∘ J
  let x : V → K := Sum.elim r (g ∘ J)
  let U : V → ℝ := Sum.elim W A
  let v := weightedGaussFrac (zeroConstantValuation (K := k)) (gaussCosts U)
  let P := MvPolynomial V k
  let F := FractionRing P
  have hx (i : V) : x i ≠ 0 := by
    cases i with
    | inl i => exact hr i
    | inr j => exact hTn (J j)
  have hU : (fun i : V => val0 ν (x i)) = U := by
    funext i
    cases i <;> rfl
  have hi₀ : LinearIndependent ℚ (Sum.elim A W) :=
    Label.anchorParamValues_independent hL ω W hω hCarry
  have hswap : U = Sum.elim A W ∘ (Equiv.sumComm Q (AllowedPos z)) := by
    funext i
    cases i <;> rfl
  have hi : LinearIndependent ℚ (fun i : V => val0 ν (x i)) := by
    rw [hU, hswap]
    exact hi₀.comp _ (Equiv.sumComm Q (AllowedPos z)).injective
  have hAlg : AlgebraicIndependent k x :=
      algebraicIndependent_of_indep_values ν x hx hConst hi
  let ψ : P →+* K := (aeval x).toRingHom
  let f : F →+* K := IsFractionRing.lift (g := ψ) hAlg
  have hf (q : P) : f (algebraMap P F q) = aeval x q := IsFractionRing.lift_algebraMap hAlg q
  have hv₀ (q : P) : ν (f (algebraMap P F q)) = v (algebraMap P F q) := by
    rw [hf, show v (algebraMap P F q) =
      weightedGauss zeroConstantValuation (gaussCosts U) q from weightedGaussFrac_algebraMap _ _ _]
    rw [← hU]
    exact aeval_eq_trivial_weightedGauss ν x hx hConst hi q
  have hv (y : F) : ν (f y) = v y := by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective P y
    rw [map_div₀, ν.map_div, v.map_div, hv₀, hv₀]
  let φ := scalarIntegralGraphMap (F := k) a a' z
  let ev := evalLabelGraph (k := k) L T r
  have he (q : MvPolynomial V ℤ) : f (φ q) = ev q := hf _
  let D := scalarGraphDen a a' z L
  let N := scalarGraphNum a a' z L
  change LabelConsistentAt (k := k) ν L hL T r ↔
    ScalarMinGraphTest v ((scalarGraphInc a a' z).map φ) J A ω
  refine (labelConsistentAt_iff_scalarGraph_values ν L hL T hTn r hr hConst hω hCarry).trans ?_
  refine Iff.trans ?_ (scalarMinGraphTest_iff_cramer a a' z L zeroConstantValuation W A ω).symm
  change (ev D ≠ 0 ∧ ∀ e, ν (ev (N e) / ev D) = ν (g e)) ↔
    (φ D ≠ 0 ∧ ∀ e, v (φ (N e) / φ D) = ↑(ω e))
  have hden : ev D ≠ 0 ↔ φ D ≠ 0 := by rw [← he D]; exact map_ne_zero f
  have hrow (e : LowerPos n) : ν (ev (N e) / ev D) = ν (g e) ↔
      v (φ (N e) / φ D) = ↑(ω e) := by
    rw [← he (N e), ← he D, ← map_div₀, hv, ← coe_val0 ν (hTn e)]
  exact and_congr hden (forall_congr' hrow)

end Counting

