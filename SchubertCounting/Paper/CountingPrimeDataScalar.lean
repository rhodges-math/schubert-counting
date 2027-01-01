module

public import SchubertCounting.Paper.CountingPrimeData
public import SchubertCounting.Paper.CountingPrimeThetaZero
public import SchubertCounting.Paper.CountingLatticeNatural
public import SchubertCounting.Paper.CountingRecoverRankHom

/-!
# The scalar square of the data at one prime

Setting `U_i = 1` recovers the scalar system with integer costs: for the data `primeData`
at one prime, the scalar square `H_sc = ∑_f π^{b_f} B_f((π^{a_i})_i)` is the square `H` of the
square system at `q_i ↦ π^{κ_i}` (`primeData_scalarSq`): the marked incidence of step `g` carries
`π^{κ_g}`, the value of `y_g` (`sq_cost_one`). Likewise the scalar observations are
`diag(π^{-cost μ_e}) E` at `q_i ↦ π^{κ_i}` (`primeData_scalarObs`), and `Σ` is `diag(π^{g_j})`
(`primeData_scalarSigma`).
-/

@[expose] public section

namespace Counting

open Matrix HahnSeries

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))
  {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]

/-- `y_g` at `q_i ↦ π^{κ_i}` is `π^{κ_g}`. -/
theorem chartY_single (κ : Fin (numParams a a' z) → ℤ) (g : Fin (hullG a' z)) :
    chartY a a' z (fun i => single (κ i) (1 : K)) g = single (yCostOf a a' z κ g) 1 := by
  simp only [chartY, yPart, yCostOf]
  by_cases h : yParIdx a a' z g < numParams a a' z
  · rw [dite_eq_left h, dite_eq_left (show paramCount a z + ((chartSteps a' z).get g).2.2 <
      numParams a a' z from h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ paramCount a z + ((chartSteps a' z).get g).2.2 <
      numParams a a' z from h)]
    simp

/-- **The marked incidences carry the parameters `y_g`**: multiplying the entry of `H` at `y = 1`
by `π` to the cost of its incidence gives the entry at `y_g = π^{κ_g}`. -/
theorem sq_cost_one (κ : Fin (numParams a a' z) → ℤ)
    (X : Matrix (Fin n) (Fin n) (LaurentSeries K)) (jr jc : (chartCols a' z).InitIdx → Fin n)
    (u v : PrimeVar a' z) :
    single (primeIncCost a a' z κ ((chartCols a' z).rowBlk u, (chartCols a' z).verOf v)) 1 *
        (chartCols a' z).sq X (fun _ => 1) jr jc u v =
      (chartCols a' z).sq X (chartY a a' z fun i => single (κ i) (1 : K)) jr jc u v := by
  rcases u with w | x
  · simp [primeIncCost, ColSystem.rowBlk, ColSystem.sq]
  · simp only [ColSystem.rowBlk, primeIncCost, ColSystem.sq, chartY_single]
    by_cases hv : (chartCols a' z).verOf v =
        (chartCols a' z).hold x.1.1 ((chartCols a' z).c x.1.1)
    · have h1 : (chartCols a' z).hold x.1.1 ((chartCols a' z).c x.1.1) ≠ .inr x.1.1 :=
        (chartCols a' z).hold_ne_inr _ le_rfl
      have h2 : (chartCols a' z).hold x.1.1 ((chartCols a' z).c x.1.1) ≠
          (chartCols a' z).hold x.1.1 ((chartCols a' z).p x.1.1) :=
        fun h => (chartCols a' z).p_ne x.1.1 ((chartCols a' z).hold_injective _ h).symm
      simp only [hv, ↓reduceIte, h1, h2]
      split_ifs <;> simp_all
    · simp only [hv, ↓reduceIte, HahnSeries.single_zero_one, one_mul]

variable (κ : Fin (numParams a a' z) → ℤ)

/-- The evaluation at the scalar letters `π^{κ_i}`, as a ring homomorphism. -/
noncomputable abbrev scalarEvalHom :
    NCPoly k (paramCount a z) →+* LaurentSeries K :=
  ncEvalHom (HahnSeries.C.comp (algebraMap k K))
    (fun i => single (κ ⟨i, by unfold numParams; omega⟩) 1) fun _ _ => Commute.all _ _

/-- The letters `x_i ↦ U_i` at the scalar letters are the parameters `π^{κ_i}`. -/
theorem scalarEval_xLetter :
    (scalarEvalHom (k := k) (K := K) κ) ∘ xLetter a z k =
      xPart (paramCount a z) fun i => single (κ i) (1 : K) := by
  funext j
  simp only [Function.comp_apply, xLetter, xPart]
  split_ifs with h1 h2 h2
  · rw [ncEvalHom_single]; simp
  · exact absurd ⟨by unfold numParams; omega, h1⟩ h2
  · exact absurd h2.2 h1
  · exact map_one _

private theorem hom_shearX :
    (shearX a z (xLetter a z k)).map (scalarEvalHom (k := k) (K := K) κ) =
      shearX a z (xPart (paramCount a z) fun i => single (κ i) (1 : K)) := by
  rw [shearX, shearList_map, scalarEval_xLetter]
  rfl

private theorem hom_sq (u v : PrimeVar a' z) :
    scalarEvalHom (k := k) (K := K) κ (primeSqPoly a a' z L k u v) =
      (chartCols a' z).sq (shearX a z (xPart (paramCount a z) fun i => single (κ i) (1 : K)))
        (fun _ => 1) (fun w => (anchorRows z L (allowedEquiv a' z w)).row)
        (fun w => (anchorRows z L (allowedEquiv a' z w)).col) u v := by
  have h := congrFun (congrFun (ColSystem.sq_map (chartCols a' z)
    (scalarEvalHom (k := k) (K := K) κ) (shearX a z (xLetter a z k)) (fun _ => 1)
    (fun w => (anchorRows z L (allowedEquiv a' z w)).row)
    (fun w => (anchorRows z L (allowedEquiv a' z w)).col)) u) v
  rw [Matrix.map_apply, hom_shearX, map_one] at h
  exact h

private theorem hom_obs (e : LowerPos n) (v : PrimeVar a' z) :
    scalarEvalHom (k := k) (K := K) κ (primeObsPoly a a' z k e v) =
      labelObs a a' z (fun i => single (κ i) (1 : K)) e v := by
  simp only [primeObsPoly, labelObs, ColSystem.obs, ← hom_shearX (k := k) κ]
  split_ifs <;> simp [Matrix.map_apply]

variable {s m t : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m)
  (eO : LowerPos n ≃ Fin t) (τ : LowerPos n → ℤ) (gs : ℤ)

private theorem ncEval_primeData (x : NCPoly k (paramCount a z)) :
    ncEval (OptData.scalarConst K) ((primeData L k eS eF κ τ gs).scalarLetter K) x =
      scalarEvalHom (k := k) (K := K) κ x :=
  (ncEvalHom_apply _ _ _ x).symm

/-- **The scalar square of the data at one prime is `H` at `q_i ↦ π^{κ_i}`.** -/
theorem primeData_scalarSq :
    (primeData L k eS eF κ τ gs).scalarSq K =
      (labelSq a a' z L fun i => single (κ i) (1 : K)).submatrix eS.symm eS.symm := by
  refine Matrix.ext fun i j => ?_
  simp only [OptData.scalarSq, submatrix_apply, ncEval_primeData]
  rw [Finset.sum_eq_single (eF ((chartCols a' z).rowBlk (eS.symm i),
    (chartCols a' z).verOf (eS.symm j)))]
  · simp only [primeData, Matrix.of_apply, Equiv.symm_apply_apply, ColSystem.incBlock, and_self,
      ↓reduceIte]
    rw [hom_sq, sq_cost_one]
    rfl
  · intro f _ hf
    have h0 : (primeData L k eS eF κ τ gs).B f i j = 0 := by
      simp only [primeData, Matrix.of_apply, ColSystem.incBlock]
      rw [ite_eq_right_iff]
      intro h
      exact absurd (by rw [h.1, h.2, Prod.mk.eta, Equiv.apply_symm_apply]) hf
    rw [h0, map_zero, mul_zero]
  · simp

/-- **The scalar observations of the data at one prime**: `diag(π^{-cost μ_e}) E` at
`q_i ↦ π^{κ_i}`. -/
theorem primeData_scalarObs :
    (primeData L k eS eF κ τ gs).scalarObs K (primeObs k eS eO)
        (fun i => primeObsExp a a' z L κ τ (eO.symm i)) =
      Matrix.of fun i j => single (primeObsExp a a' z L κ τ (eO.symm i)) (1 : K) *
        labelObs a a' z (fun i => single (κ i) (1 : K)) (eO.symm i) (eS.symm j) := by
  refine Matrix.ext fun i j => ?_
  simp only [OptData.scalarObs, primeObs, Matrix.of_apply, ncEval_primeData]
  rw [hom_obs]

omit [Algebra k K] in
/-- **`Σ` of the data at one prime.** -/
theorem primeData_scalarSigma :
    (primeData L k eS eF κ τ gs).scalarSigma K =
      (diagonal fun v => single (primeSigma a a' z L τ gs v) (1 : K)).submatrix eS.symm
        eS.symm := by
  refine Matrix.ext fun i j => ?_
  simp [OptData.scalarSigma, primeData, diagonal_apply]

end Counting
