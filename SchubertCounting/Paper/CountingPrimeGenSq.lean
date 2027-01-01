module

public import SchubertCounting.Paper.CountingPrimeGenEval
public import SchubertCounting.Paper.CountingPrimeDataScalar
public import SchubertCounting.Paper.CountingLatticeProduct

/-!
# The generic value of `H(Y)` is the incidence square of the product bounds

For the data `primeData` at one prime, second matrices `Y_f` over a field `K` and the generic
first matrices `X_i` of size `ℓ` over `K` (with the costs: `U_i ↦ π^{κ_i} X_i`), the generic value
of `H(Y)` (`primeGenVal`) is, after reordering rows and columns, the incidence square
`H_ℓ(Y) = ∑_f A_{f,ℓ} ⊗ Y_f` of the product bounds at `U_i = X_i`
(`Counting.incSquare_eq_primeGenVal`): a marked incidence carries `π` to the cost of `y_g`
(`Counting.sq_cost_ring`). Hence its determinant is the image of the determinant of `H_ℓ(Y)` with
polynomial entries under the specialization of its variables
(`Counting.det_primeGenVal`).
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))

/-- **The marked incidences carry `y_g`**, in any ring: if `ρ 0 = 1`, the entry of `H` at
`y_g = ρ(cost y_g)` is `ρ` of the cost of its incidence times the entry at `y = 1`. -/
theorem sq_cost_ring {Q : Type*} [Ring Q] (κ : Fin (numParams a a' z) → ℤ) (ρ : ℤ → Q)
    (hρ : ρ 0 = 1) (X : Matrix (Fin n) (Fin n) Q) (jr jc : (chartCols a' z).InitIdx → Fin n)
    (u v : PrimeVar a' z) :
    (chartCols a' z).sq X (fun g => ρ (yCostOf a a' z κ g)) jr jc u v =
      ρ (primeIncCost a a' z κ ((chartCols a' z).rowBlk u, (chartCols a' z).verOf v)) *
        (chartCols a' z).sq X (fun _ => 1) jr jc u v := by
  rcases u with w | x
  · simp [primeIncCost, ColSystem.rowBlk, ColSystem.sq, hρ]
  · simp only [ColSystem.rowBlk, primeIncCost, ColSystem.sq]
    by_cases hv : (chartCols a' z).verOf v =
        (chartCols a' z).hold x.1.1 ((chartCols a' z).c x.1.1)
    · have h1 : (chartCols a' z).hold x.1.1 ((chartCols a' z).c x.1.1) ≠ .inr x.1.1 :=
        (chartCols a' z).hold_ne_inr _ le_rfl
      have h2 : (chartCols a' z).hold x.1.1 ((chartCols a' z).c x.1.1) ≠
          (chartCols a' z).hold x.1.1 ((chartCols a' z).p x.1.1) :=
        fun h => (chartCols a' z).p_ne x.1.1 ((chartCols a' z).hold_injective _ h).symm
      simp only [hv, ↓reduceIte, h1, h2]
      split_ifs <;> simp_all
    · simp only [hv, ↓reduceIte, hρ, one_mul]

variable {K : Type} [Field K] {ℓ : ℕ}

/-- The generic matrices `X_i` of size `ℓ` over `F_ℓ((π))`. -/
noncomputable def genUc (i : Fin (paramCount a z)) :
    Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField K (paramCount a z) ℓ)) :=
  Matrix.of fun α β => HahnSeries.C
    (algebraMap (MvPolynomial (Fin (paramCount a z) × Fin ℓ × Fin ℓ) K) _ (X (i, α, β)))

variable {k : Type} [Field k] [Algebra k K] (κ : Fin (numParams a a' z) → ℤ)

/-- The constants of `Mat_ℓ(F_ℓ((π)))`. -/
noncomputable abbrev genConst : k →+* Matrix (Fin ℓ) (Fin ℓ)
    (LaurentSeries (GenField K (paramCount a z) ℓ)) :=
  (algebraMap K _).comp (algebraMap k K)

/-- The letters at costs `κ`: `U_i ↦ π^{κ_i} X_i`. -/
noncomputable def genXκ (i : Fin (paramCount a z)) :
    Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField K (paramCount a z) ℓ)) :=
  genLetter (k := K) ℓ (fun j : Fin (paramCount a z) => κ ⟨j, by unfold numParams; omega⟩)
    (some i)

omit [Algebra k K] in
/-- The constants are central. -/
theorem genConst_commute [Algebra k K] (x : k)
    (y : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField K (paramCount a z) ℓ))) :
    Commute (genConst (a := a) (z := z) (K := K) (ℓ := ℓ) x) y := by
  rw [RingHom.comp_apply]
  exact Algebra.commute_algebraMap_left _ _

/-- Evaluation of noncommutative polynomials at `π^{κ_i} X_i`, as a ring homomorphism. -/
noncomputable def genEvalHom : NCPoly k (paramCount a z) →+*
    Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField K (paramCount a z) ℓ)) :=
  ncEvalHom (genConst (a := a) (z := z)) (genXκ (K := K) κ) genConst_commute

/-- The letters `x_i ↦ U_i` evaluate to the parameters `π^{κ_i} X_i`. -/
theorem primeGen_xLetter :
    (genEvalHom (k := k) (K := K) (ℓ := ℓ) κ) ∘ xLetter a z k =
      xCost a a' z κ (genUc (K := K)) := by
  funext j
  simp only [Function.comp_apply, xLetter, xCost]
  split_ifs with h
  · rw [genEvalHom, ncEvalHom_single]
    simp only [map_one, one_mul, FreeMonoid.toList_of, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ext α β
    simp only [genXκ, genLetter, genUc, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
  · exact map_one _

/-- `H` at `x = U`, `y = 1` evaluated at `π^{κ_i} X_i` is the square at the parameters `π^{κ_i} X_i`
with `y = 1`. -/
theorem genEval_primeSqPoly :
    (primeSqPoly a a' z L k).map (genEvalHom (K := K) (ℓ := ℓ) κ) =
      (chartCols a' z).sq (shearX a z (xCost a a' z κ (genUc (K := K)))) (fun _ => 1)
        (fun w => (anchorRows z L (allowedEquiv a' z w)).row)
        (fun w => (anchorRows z L (allowedEquiv a' z w)).col) := by
  rw [primeSqPoly, ColSystem.sq_map, shearX, shearList_map, primeGen_xLetter, map_one]
  rfl

/-- The parameters `y_g ↦ π^{κ_g} I_ℓ` are `π` to the cost of `y_g`. -/
theorem yCost_eq_single (g : Fin (hullG a' z)) :
    yCost a a' z κ (A := GenField K (paramCount a z) ℓ) (ℓ := ℓ) g =
      Matrix.scalar (Fin ℓ) (HahnSeries.single (yCostOf a a' z κ g) 1) := by
  rw [yCost, chartY_single]

variable {s m : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m)
  (τ : LowerPos n → ℤ) (gs : ℤ)

/-- **The blocks**: `π^{b_f} B_f(π^{κ_i} X_i)` is the block of the incidence `f` of `H_ℓ`. -/
theorem block_primeData (f : Fin m) (i j : Fin s) :
    (diagonal fun _ => HahnSeries.single ((primeData L k eS eF κ τ gs).b f) 1) *
      ncEval (genConst (K := K) (ℓ := ℓ) (a := a) (z := z))
        (fun i => genLetter (k := K) ℓ (primeData L k eS eF κ τ gs).a (some i))
        ((primeData L k eS eF κ τ gs).B f i j) =
      (chartCols a' z).incBlock (sqAt a a' z L κ (genUc (K := K) (ℓ := ℓ))) (eF.symm f)
        (eS.symm i) (eS.symm j) := by
  have hev : ∀ x, ncEval (genConst (K := K) (ℓ := ℓ) (a := a) (z := z))
      (fun i => genLetter (k := K) ℓ (primeData L k eS eF κ τ gs).a (some i)) x =
      genEvalHom (k := k) (K := K) (ℓ := ℓ) κ x := fun x => (ncEvalHom_apply _ _ _ x).symm
  have hB : (primeData L k eS eF κ τ gs).B f i j =
      (chartCols a' z).incBlock (primeSqPoly a a' z L k) (eF.symm f) (eS.symm i) (eS.symm j) :=
    rfl
  have hb : (primeData L k eS eF κ τ gs).b f = primeIncCost a a' z κ (eF.symm f) := rfl
  rw [hB, hb, hev]
  simp only [ColSystem.incBlock]
  split_ifs with hc
  · have hf : eF.symm f = ((chartCols a' z).rowBlk (eS.symm i),
        (chartCols a' z).verOf (eS.symm j)) := Prod.ext hc.1.symm hc.2.symm
    rw [hf]
    have e1 := congrFun (congrFun (genEval_primeSqPoly L (k := k) (K := K) (ℓ := ℓ) κ)
      (eS.symm i)) (eS.symm j)
    rw [Matrix.map_apply] at e1
    rw [e1, sqAt, show yCost a a' z κ (A := GenField K (paramCount a z) ℓ) (ℓ := ℓ) =
      fun g => Matrix.scalar (Fin ℓ) (HahnSeries.single (yCostOf a a' z κ g) 1) from
      funext (yCost_eq_single κ)]
    rw [sq_cost_ring κ (fun t => Matrix.scalar (Fin ℓ)
      (HahnSeries.single t (1 : GenField K (paramCount a z) ℓ))) (by simp)]
    rfl
  · rw [map_zero, mul_zero]

/-- `y ∈ K` in `F_ℓ((π))`. -/
theorem algebraMap_laurent_gen (y : K) :
    algebraMap K (LaurentSeries (GenField K (paramCount a z) ℓ)) y =
      HahnSeries.C (algebraMap K (GenField K (paramCount a z) ℓ) y) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

/-- The reordering `(v, α, γ) ↦ ((v, γ), α)` of rows and columns. -/
def primeGenIdx {h : ℕ} : PrimeVar a' z × Fin ℓ × Fin h ≃ (Fin s × Fin h) × Fin ℓ :=
  (eS.prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm

/-- **The generic value of `H(Y)` is the incidence square `H_ℓ(Y)`** at `U_i = X_i`, reordered.
-/
theorem incSquare_eq_primeGenVal {h : ℕ} (Y : Fin m → Matrix (Fin h) (Fin h) K) :
    (chartCols a' z).incSquare (sqAt a a' z L κ (genUc (K := K) (ℓ := ℓ)))
        (fun f => (Y (eF f)).map fun y => HahnSeries.C (algebraMap K _ y)) =
      (flatMat (primeGenVal (primeData L k eS eF κ τ gs) Y ℓ)).submatrix (primeGenIdx eS)
        (primeGenIdx eS) := by
  refine Matrix.ext fun p q => ?_
  obtain ⟨u, α, γ⟩ := p
  obtain ⟨v, β, δ⟩ := q
  simp only [ColSystem.incSquare, submatrix_apply, flatMat, primeGenVal, primeGenIdx,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodComm_apply, Prod.swap,
    Equiv.prodAssoc_symm_apply, Matrix.sum_apply]
  rw [← Equiv.sum_comp eF]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.algebraMap_eq_diagonal, Matrix.mul_diagonal, Pi.algebraMap_apply,
    algebraMap_laurent_gen, block_primeData, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rfl

end Counting
