module

public import SchubertCounting.Paper.CountingPrimeGenSq

/-!
# The generic values of `E_0` and `Σ`

For the data `primeData` at one prime and the rows `primeObs`, the generic value of a row of `E_0`
(`π^{-cost μ_e} E(π^{κ_i} X_i)`) is the corresponding block of the observation matrix `E_{0,ℓ}` of
the product bounds at `U_i = X_i` (`Counting.obsBlock_primeData`), and on an anchor column the
generic value of `Σ` is the corresponding block of `I_J diag(t_j)` (`Counting.sigmaBlock_anchor`).
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

/-- The observation matrix commutes with ring maps. -/
theorem ColSystem.obs_map {n G : ℕ} (C : ColSystem n G) {Q Q' : Type*} [Ring Q] [Ring Q']
    (F : Q →+* Q') {ι : Type*} (X : Matrix (Fin n) (Fin n) Q) (er ec : ι → Fin n) :
    (C.obs X er ec).map F = C.obs (X.map F) er ec := by
  ext e v
  simp only [Matrix.map_apply, ColSystem.obs]
  split_ifs <;> simp

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))
  {K : Type} [Field K] {ℓ : ℕ} {k : Type} [Field k] [Algebra k K]
  (κ : Fin (numParams a a' z) → ℤ)

/-- `E` at `x = U` evaluated at `π^{κ_i} X_i` is the observation matrix at the parameters
`x_i ↦ π^{a_i} U_i`. -/
theorem genEval_primeObsPoly :
    (primeObsPoly a a' z k).map (genEvalHom (K := K) (ℓ := ℓ) κ) =
      (chartCols a' z).obs (shearX a z (xCost a a' z κ (genUc (K := K)))) LowerPos.row
        LowerPos.col := by
  rw [primeObsPoly, ColSystem.obs_map, shearX, shearList_map, primeGen_xLetter]
  rfl

variable {s m t : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m)
  (eO : LowerPos n ≃ Fin t) (τ : LowerPos n → ℤ) (gs : ℤ)

/-- **The rows of `E_0`**: `π^{-cost μ_e} E(π^{κ_i} X_i)` is the block of `E_{0,ℓ}`. -/
theorem obsBlock_primeData (i : Fin t) (j : Fin s) :
    (diagonal fun _ => HahnSeries.single (primeObsExp a a' z L κ τ (eO.symm i)) 1) *
      ncEval (genConst (K := K) (ℓ := ℓ) (a := a) (z := z))
        (fun i => genLetter (k := K) ℓ (primeData L k eS eF κ τ gs).a (some i))
        (primeObs k eS eO i j) =
      Matrix.of fun α β => obsAt a a' z L κ τ (genUc (K := K) (ℓ := ℓ)) (eO.symm i, α)
        (eS.symm j, β) := by
  have hev : ∀ x, ncEval (genConst (K := K) (ℓ := ℓ) (a := a) (z := z))
      (fun i => genLetter (k := K) ℓ (primeData L k eS eF κ τ gs).a (some i)) x =
      genEvalHom (k := k) (K := K) (ℓ := ℓ) κ x := fun x => (ncEvalHom_apply _ _ _ x).symm
  have e1 := congrFun (congrFun (genEval_primeObsPoly (k := k) (K := K) (ℓ := ℓ) κ)
    (eO.symm i)) (eS.symm j)
  rw [Matrix.map_apply] at e1
  rw [hev, show primeObs k eS eO i j = primeObsPoly a a' z k (eO.symm i) (eS.symm j) from rfl, e1]
  ext α β
  rw [diagonal_mul, Matrix.of_apply, obsAt, primeObsExp]

omit [Algebra k K] in
/-- **`Σ` on an anchor column**: `π^{g_j}` on the diagonal is the block of `I_J diag(t_j)`. -/
theorem sigmaBlock_anchor (i : Fin s) (w : (chartCols a' z).InitIdx) :
    (if i = eS (.inl w) then
      (diagonal fun _ => HahnSeries.single ((primeData L k eS eF κ τ gs).g i)
        (1 : GenField K (paramCount a z) ℓ)) else 0) =
      Matrix.of fun α β => inclAt a a' z L τ (A := GenField K (paramCount a z) ℓ) (ℓ := ℓ)
        (eS.symm i, α) (w, β) := by
  ext α β
  simp only [inclAt, Matrix.of_apply]
  by_cases h : i = eS (.inl w)
  · subst h
    simp only [↓reduceIte, Equiv.symm_apply_apply, true_and, diagonal_apply]
    simp only [primeData, primeSigma, Equiv.symm_apply_apply]
  · have h' : eS.symm i ≠ .inl w := fun h'' => h (by rw [← h'', Equiv.apply_symm_apply])
    simp [h, h']

end Counting
