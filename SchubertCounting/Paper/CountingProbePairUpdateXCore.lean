module

public import SchubertCounting.Paper.CountingProbePairUpdateX

/-! # The congruence for the update of the first list (Proposition 8.35, case `𝖷`)

With `R = rowFull`, `C = colFull` (the matrices of (8.13) for the pencil `𝓜 = M(·, S_Y)`,
tensored with `Id_q`), suppose that the two equations (8.22) have integral solutions at `S`:
`(R ⊗ Id_p) x_0 = π^b 𝓜_ε(S)⁻¹ ((e_c ⊗ Id_q) ⊗ Id_p)` and
`y (C ⊗ Id_p) = π^b ((e_r^T ⊗ Id_q) ⊗ Id_p) 𝓜_ε(S)⁻¹`. As in the proof of Proposition 8.23,

* `x_0` solves the congruence (8.24) exactly (`x_exact`), and
* multiplying (8.24) on the left by `y` gives (8.25) for every integral solution (`x_answer`).

`x_core` translates this into the coefficient system of `xStepWith`, formed from the table by
the readback of Lemma 8.16 with `Π ⊗ Id_q`: the system is consistent and every solution gives
the coefficients of `π^{2b} A_{α'}`-block below `k`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve

noncomputable section

variable {K : Type} [Field K] {m n a q : ℕ}
  {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}
  {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K)}

/-- The products `C 𝓜_l R` as matrices: entry `((j, u), (l', v))` is read from block `(u, v)`. -/
private theorem prod_eq (hT : IsUnit (tensMat A (optLetter T))) (ρ γ : Fin q → Fin a)
    (l : Option (Fin m)) :
    colFull A T ρ e * A l * rowFull A T γ e = Matrix.of fun x y =>
      probeRead e (tupOut A (probeTuple T e) (Pi.single (ρ x.2) 1) (Pi.single (γ y.2) 1)) l
        x.1 y.1 :=
  Matrix.ext fun x y => colFull_mul_rowFull hT ρ γ l x y

/-- The column part of (8.24) as a matrix read from the blocks `(0, 0)`. -/
private theorem rhs_eq (hT : IsUnit (tensMat A (optLetter T))) (ρ γ : Fin q → Fin a) :
    (copyDiag (colFull A T ρ e) * selCol γ :
      Matrix ((Fin n × Fin q) × Fin ((m + 2) * n)) (Fin q × Fin ((m + 2) * n)) (Laur K)) =
      Matrix.of fun x y => if x.2 = y.2 then probeBlk (tupOut A (probeTuple T e)
        (Pi.single (ρ x.1.2) 1) (Pi.single (γ y.1) 1)) 0 0 x.1.1 e else 0 := by
  refine Matrix.ext fun x y => ?_
  rw [copyDiag_mul_selCol, colFull_apply_col hT]
  rfl

/-- The row part of (8.25) as a matrix read from the blocks `(0, 0)`. -/
private theorem rdo_eq (hT : IsUnit (tensMat A (optLetter T))) (ρ γ : Fin q → Fin a) :
    (selRow ρ * copyDiag (rowFull A T γ e) :
      Matrix (Fin q × Fin ((m + 2) * n)) ((Fin n × Fin q) × Fin ((m + 2) * n)) (Laur K)) =
      Matrix.of fun x y => if x.2 = y.2 then probeBlk (tupOut A (probeTuple T e)
        (Pi.single (ρ x.1) 1) (Pi.single (γ y.1.2) 1)) 0 0 e y.1.1 else 0 := by
  refine Matrix.ext fun x y => ?_
  rw [selRow_mul_copyDiag, rowFull_apply_row hT]
  rfl

/-- **Proposition 8.35, case `𝖷`, the computation.** Let `𝓜(T)` and `𝓜_ε(S)` be invertible,
`S = S_T` the probe tuple, and suppose that `xArray (𝓜(S)⁻¹)` is integral, that the two
equations (8.22) for the full `R`, `C` have integral solutions, and that the table `T_b` holds the
coefficients of `xArray (𝓜(S)⁻¹)` below `k`, its length. Then the coefficient system of the
update is consistent, and every solution gives, through `xAnswer`, the coefficients of
`π^{2b} xArray (𝓜_ε(S)⁻¹)` below `k`. -/
theorem x_core (hT : IsUnit (tensMat A (optLetter T))) (ε : Option (Fin m) → Bool)
    (hU : IsUnit (tensMat (bitPencil ε A) (optLetter (probeTuple T e)))) (ρ γ : Fin q → Fin a)
    (hint : IsIntMat (xArray (Ring.inverse (tensMat A (optLetter (probeTuple T e)))) ρ γ))
    (b : ℕ)
    (hx : ∃ x : Matrix ((Fin n × Fin q) × Fin ((m + 2) * n)) (Fin q × Fin ((m + 2) * n))
        (Laur K), IsIntMat x ∧ copyDiag (rowFull A T γ e) * x = piScale (b : ℤ)
          (Ring.inverse (tensMat (bitPencil ε A) (optLetter (probeTuple T e))) * selCol γ))
    (hy : ∃ y : Matrix (Fin q × Fin ((m + 2) * n)) ((Fin n × Fin q) × Fin ((m + 2) * n))
        (Laur K), IsIntMat y ∧ y * copyDiag (colFull A T ρ e) = piScale (b : ℤ)
          (selRow ρ * Ring.inverse (tensMat (bitPencil ε A) (optLetter (probeTuple T e)))))
    (Tb : PTable K (Fin ((m + 2) * n) × Fin q))
    (hTb : ∀ t < Tb.coeffs.length, Tb.coeff t =
      laurCoeffMat (xArray (Ring.inverse (tensMat A (optLetter (probeTuple T e)))) ρ γ) t) :
    (∃ sol, XSolves (probeTuple T e) e b ε Tb sol) ∧
    ∀ sol, XSolves (probeTuple T e) e b ε Tb sol → ∀ t < Tb.coeffs.length,
      xAnswer b e Tb sol t = laurCoeffMat (piScale (2 * (b : ℤ))
        (xArray (Ring.inverse (tensMat (bitPencil ε A) (optLetter (probeTuple T e)))) ρ γ)) t := by
  set S := probeTuple T e
  set k := Tb.coeffs.length
  set Mε := tensMat (bitPencil ε A) (optLetter S)
  set Rf := rowFull A T γ e
  set Cf := colFull A T ρ e
  set f : Fin q → Fin q → Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) (Laur K) :=
    fun u v => tupOut A S (Pi.single (ρ u) 1) (Pi.single (γ v) 1) with hf_def
  have hfS : ∀ u v, IsIntMat (f u v) := fun u v x y => by
    rw [hf_def]
    simp only
    rw [tupOut_single_xArray]
    exact hint (x, u) (y, v)
  have hfT : ∀ u v, ∀ t < k, xBlock Tb u v t = laurCoeffMat (f u v) t := fun u v t ht => by
    rw [hf_def]
    simp only
    rw [tupOut_single_xArray]
    refine Matrix.ext fun x y => ?_
    simp only [xBlock, Matrix.of_apply, hTb t ht]
    rfl
  have hprod : ∀ l, IsIntMat (Cf * A l * Rf) := fun l x y => by
    rw [prod_eq hT ρ γ l]
    exact isIntMat_probeRead (hfS _ _) e l _ _
  have hSys : copyDiag Cf * Mε * copyDiag Rf =
      rectTensor (fun l => piScale ((ε l).toNat : ℤ) (Cf * A l * Rf)) (optLetter S) :=
    copyDiag_bit_contract ε Cf A Rf (optLetter S)
  have hSI : IsIntMat (copyDiag Cf * Mε * copyDiag Rf) := by
    rw [hSys]
    exact rectTensor_bit_integral ε _ _ hprod fun _ _ _ => isIntL_C _
  have hR0 : IsIntMat (copyDiag Cf * selCol γ :
      Matrix ((Fin n × Fin q) × Fin ((m + 2) * n)) (Fin q × Fin ((m + 2) * n)) (Laur K)) := by
    rw [rhs_eq hT ρ γ]
    intro x y
    simp only [Matrix.of_apply]
    split_ifs
    · exact hfS _ _ _ _
    · exact isIntL_zero
  have hD0 : IsIntMat (selRow ρ * copyDiag Rf :
      Matrix (Fin q × Fin ((m + 2) * n)) ((Fin n × Fin q) × Fin ((m + 2) * n)) (Laur K)) := by
    rw [rdo_eq hT ρ γ]
    intro x y
    simp only [Matrix.of_apply]
    split_ifs
    · exact hfS _ _ _ _
    · exact isIntL_zero
  obtain ⟨x₀, hx₀, hX⟩ := hx
  obtain ⟨y, hyI, hY⟩ := hy
  have hyS : y * (copyDiag Cf * Mε * copyDiag Rf) = piScale (b : ℤ) (selRow ρ * copyDiag Rf) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, piScale_mulL, piScale_mulL,
      Matrix.mul_assoc (selRow ρ), Ring.inverse_mul_cancel _ hU, Matrix.mul_one]
  have hyR : y * piScale (b : ℤ) (copyDiag Cf * selCol γ) =
      piScale (2 * (b : ℤ)) (selRow ρ * Ring.inverse Mε * selCol γ) := by
    rw [mul_piScaleR, ← Matrix.mul_assoc, hY, piScale_mulL, piScale_piScale_add, two_mul]
  have key := trunc_update (k := k) hSI (isIntMat_piScale_nat b hR0) (isIntMat_piScale_nat b hD0)
    (Ans := piScale (2 * (b : ℤ)) (selRow ρ * Ring.inverse Mε * selCol γ))
    ⟨x₀, hx₀, ModPi.of_eq (by
      rw [Matrix.mul_assoc, hX, mul_piScaleR, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ _ (Ring.inverse _), Ring.mul_inverse_cancel _ hU, Matrix.mul_one])⟩
    (fun x _ hc => by
      rw [← hyS, Matrix.mul_assoc, ← hyR]
      exact ModPi.mul_left hyI hc)
    (sC := xSys S e ε Tb) (rC := xRhs b e Tb) (dC := xRdo b e Tb) ?_ ?_ ?_
  · refine ⟨key.1, fun sol hsol t ht => Matrix.ext fun x z => ?_⟩
    have h := congrFun (congrFun (key.2 sol hsol t ht) (x.2, x.1)) (z.2, z.1)
    simp only [xAnswer, Matrix.of_apply]
    rw [h]
    change coeffL (piPow _ * (selRow ρ * Ring.inverse Mε * selCol γ :
      Matrix (Fin q × Fin ((m + 2) * n)) (Fin q × Fin ((m + 2) * n)) (Laur K)) _ _) _ = _
    rw [selRow_mul_mul_selCol]
    rfl
  · intro t ht
    rw [hSys, laurCoeffMat_rectTensor_bit ε _ hprod]
    unfold xSys
    congr 1
    funext l
    unfold bitShift
    split_ifs with hl
    · refine Matrix.ext fun x z => ?_
      rw [prod_eq hT ρ γ l]
      change probeReadK e (xBlock Tb x.2 z.2 (t - (ε l).toNat)) l x.1 z.1 =
        coeffL (probeRead e (f x.2 z.2) l x.1 z.1) _
      rw [hfT _ _ _ (by omega), ← laurCoeffMat_probeRead]
      rfl
    · rfl
  · intro t ht
    rw [laurCoeffMat_piScale_nat b hR0, rhs_eq hT ρ γ, xRhs]
    split_ifs with hl
    · refine Matrix.ext fun x z => ?_
      simp only [Matrix.of_apply, laurCoeffMat, Matrix.map_apply]
      rw [hfT x.1.2 z.1 _ (by omega)]
      split_ifs
      · rfl
      · rfl
    · rfl
  · intro t ht
    rw [laurCoeffMat_piScale_nat b hD0, rdo_eq hT ρ γ, xRdo]
    split_ifs with hl
    · refine Matrix.ext fun x z => ?_
      simp only [Matrix.of_apply, laurCoeffMat, Matrix.map_apply]
      rw [hfT x.1 z.1.2 _ (by omega)]
      split_ifs
      · rfl
      · rfl
    · rfl

end

end Counting.ProbePair
