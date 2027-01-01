module

public import SchubertCounting.Paper.CountingPrimeAnchorGen
public import SchubertCounting.Paper.CountingPrimeFlat
public import SchubertCounting.Paper.CountingPrimeGenObs
public import Mathlib.Algebra.Field.ZMod

/-!
# `E_0` is integral on the anchor generators

Consider a generator `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j` starting at an anchor column. If an
entry of its image under `E_0` had negative order, evaluation at generic matrices for the `U_i`
would preserve that order, contradicting the integrality of the observed words at generic
matrices.

For the data `primeData` over `𝔽_p` and the rows `primeObs`, the generic values of
`A_f`, `H`, `E_0` and of `Σ` on an anchor column are the blocks of the product bounds at
`U_i = X_i` (`Counting.genRaw_primeData`, `Counting.sum_genRaw_primeData`,
`Counting.genObs_primeData`, `Counting.genSigma_anchor`). Flattening identifies the generic value of
an entry of `E_0 (H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j` with an entry of an observed word
`E_{0,ℓ} 𝒰_{w,ℓ} a_{j,ℓ}` at generic matrices, which has no negative terms. Hence `E_0` is
integral on every such generator starting at an anchor column (`Counting.obs_anchorGen_int`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))
  (κ : Fin (numParams a a' z) → ℤ) {s m t : ℕ} (eS : PrimeVar a' z ≃ Fin s)
  (eF : PrimeInc a' z ≃ Fin m) (eO : LowerPos n ≃ Fin t) (τ : LowerPos n → ℤ) (gs : ℤ)
  {K : Type} [Field K] {ℓ : ℕ}

/-- Over `𝕜` itself the constants are the algebra map. -/
theorem genConst_self :
    genConst (a := a) (z := z) (k := K) (K := K) (ℓ := ℓ) = algebraMap K _ := by
  show (algebraMap K _).comp (algebraMap K K) = _
  rw [Algebra.algebraMap_self, RingHom.comp_id]

/-- The generic value of `A_f` is the block of the incidence `f` of `H_ℓ`. -/
theorem genRaw_primeData (f : Fin m) :
    genRaw (primeData L K eS eF κ τ gs) ℓ f = Matrix.of fun i j =>
      (chartCols a' z).incBlock (sqAt a a' z L κ (genUc (K := K) (ℓ := ℓ))) (eF.symm f)
        (eS.symm i) (eS.symm j) := by
  refine Matrix.ext fun i j => ?_
  have h := block_primeData L (k := K) (K := K) (ℓ := ℓ) κ eS eF τ gs f i j
  rw [genConst_self] at h
  exact h

/-- The generic value of `H` is `H_ℓ`, reindexed. -/
theorem sum_genRaw_primeData :
    ∑ f, genRaw (primeData L K eS eF κ τ gs) ℓ f = Matrix.of fun i j =>
      sqAt a a' z L κ (genUc (K := K) (ℓ := ℓ)) (eS.symm i) (eS.symm j) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.sum_apply]
  simp only [genRaw_primeData, Matrix.of_apply]
  rw [Equiv.sum_comp eF.symm (fun g => (chartCols a' z).incBlock
    (sqAt a a' z L κ (genUc (K := K) (ℓ := ℓ))) g (eS.symm i) (eS.symm j)),
    ← Matrix.sum_apply, ColSystem.sum_incBlock]

/-- The generic value of `E_0` is `E_{0,ℓ}`, reindexed. -/
theorem genObs_primeData (i : Fin t) (j : Fin s) :
    genObs (primeData L K eS eF κ τ gs) ℓ (primeObs K eS eO)
        (fun i => primeObsExp a a' z L κ τ (eO.symm i)) i j =
      Matrix.of fun α β => obsAt a a' z L κ τ (genUc (K := K) (ℓ := ℓ)) (eO.symm i, α)
        (eS.symm j, β) := by
  have h := obsBlock_primeData L (k := K) (K := K) (ℓ := ℓ) κ eS eF eO τ gs i j
  rw [genConst_self] at h
  exact h

/-- On an anchor column the generic value of `Σ` is `I_J diag(t_j)`, reindexed. -/
theorem genSigma_anchor (i : Fin s) (x : (chartCols a' z).InitIdx) :
    genSigma (primeData L K eS eF κ τ gs) ℓ i (eS (.inl x)) =
      Matrix.of fun α β => inclAt a a' z L τ (A := GenField K (paramCount a z) ℓ) (ℓ := ℓ)
        (eS.symm i, α) (x, β) :=
  sigmaBlock_anchor L (k := K) (K := K) (ℓ := ℓ) κ eS eF τ gs i x

variable {p : ℕ} [Fact p.Prime]

/-- **`E_0` is integral on the anchor generators** `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j`, by
evaluation at generic matrices and the integrality of the observed words there. -/
theorem obs_anchorGen_int (hPB : ProductBounds a a' z L κ τ p)
    (hC : CostComparisons a a' z L κ τ) (m₀ : Fin (numParams a a' z) →₀ ℕ)
    (hm₀ : IsLeastMono a a' z κ (anchorDetZ a a' z L) m₀)
    (hγ : ((anchorDetZ a a' z L).coeff m₀ : ZMod p) ≠ 0)
    {Hi : Matrix (Fin s) (Fin s) (Laur (SkewD (ZMod p) (paramCount a z)))}
    (hH : (primeData L (ZMod p) eS eF κ τ gs).pencilSum * Hi = 1)
    (hH' : Hi * (primeData L (ZMod p) eS eF κ τ gs).pencilSum = 1)
    (w : List (Fin m)) (x : (chartCols a' z).InitIdx) (i : Fin t) :
    IsIntL (((primeData L (ZMod p) eS eF κ τ gs).obsMat (primeObs (ZMod p) eS eO)
      (fun i => primeObsExp a a' z L κ τ (eO.symm i)) *ᵥ
      (primeData L (ZMod p) eS eF κ τ gs).anchorGen Hi w (eS (.inl x))) i) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set P := primeData L (ZMod p) eS eF κ τ gs
  set E0 := primeObs (ZMod p) eS eO
  set e0 : Fin t → ℤ := fun i => primeObsExp a a' z L κ τ (eO.symm i)
  obtain ⟨ℓ, hℓ, HGi, hinv, hord⟩ := exists_gen_word P hH hH' E0 e0 w
  obtain ⟨-, -, -, h4⟩ := hPB hC ℓ 1 hℓ one_pos m₀ hm₀ hγ
  set U := genUc (K := ZMod p) (ℓ := ℓ) (a := a) (z := z)
  set Hℓ := flatMat (sqAt a a' z L κ U)
  let eI : Fin s × Fin ℓ ≃ PrimeVar a' z × Fin ℓ := eS.symm.prodCongr (Equiv.refl _)
  let eO' : Fin t × Fin ℓ ≃ LowerPos n × Fin ℓ := eO.symm.prodCongr (Equiv.refl _)
  have F1 : flatMat (∑ f, genRaw P ℓ f) = Hℓ.submatrix eI eI := by
    rw [sum_genRaw_primeData]; rfl
  have hflat : Hℓ.submatrix eI eI * flatMat HGi = 1 := by
    rw [← F1, ← flatMat_mul, hinv, flatMat_one]
  have F2 : flatMat HGi = Hℓ⁻¹.submatrix eI eI := by
    rw [← Matrix.inv_submatrix_equiv, Matrix.inv_eq_right_inv hflat]
  have F3 : ∀ f, flatMat (genRaw P ℓ f) =
      (flatMat ((chartCols a' z).incBlock (sqAt a a' z L κ U) (eF.symm f))).submatrix eI eI :=
    fun f => by rw [genRaw_primeData]; rfl
  have F4 : flatMat (genObs P ℓ E0 e0) = (obsAt a a' z L κ τ U).submatrix eO' eI :=
    Matrix.ext fun q q' => by
      show genObs P ℓ E0 e0 q.1 q'.1 q.2 q'.2 = _
      rw [genObs_primeData]; rfl
  have F5 : ∀ q β, flatMat (genSigma P ℓ) q (eS (.inl x), β) =
      inclAt a a' z L τ (A := GenField (ZMod p) (paramCount a z) ℓ) (ℓ := ℓ) (eI q) (x, β) :=
    fun q β => by
      show genSigma P ℓ q.1 (eS (.inl x)) q.2 β = _
      rw [genSigma_anchor]; rfl
  let I := inclAt a a' z L τ (A := GenField (ZMod p) (paramCount a z) ℓ) (ℓ := ℓ)
  let S := segProd (fun f => Hℓ⁻¹ * flatMat ((chartCols a' z).incBlock (sqAt a a' z L κ U) f))
    (w.map eF.symm) 0 (w.map eF.symm).length
  have hW : flatMat (genObs P ℓ E0 e0 * wordMat HGi (genRaw P ℓ) w (HGi * genSigma P ℓ)) =
      (obsAt a a' z L κ τ U * S * Hℓ⁻¹).submatrix eO' eI * flatMat (genSigma P ℓ) := by
    rw [flatMat_mul, flatMat_wordMat, flatMat_mul, wordMat_eq_segProd, F2, F4]
    simp only [F3, submatrix_mul_equiv]
    rw [segProd_submatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, submatrix_mul_equiv,
      submatrix_mul_equiv]
    simp only [S, segProd_map, List.length_map]
    rfl
  have hkey : (genObs P ℓ E0 e0 * wordMat HGi (genRaw P ℓ) w (HGi * genSigma P ℓ))
      i (eS (.inl x)) = Matrix.of fun α β => ((obsAt a a' z L κ τ U * S * Hℓ⁻¹ * I)
        (eO.symm i, α) (x, β)) := by
    refine Matrix.ext fun α β => ?_
    have h := congrFun (congrFun hW (i, α)) (eS (.inl x), β)
    refine h.trans ?_
    rw [Matrix.mul_apply, Matrix.of_apply, Matrix.mul_apply]
    simp only [F5, submatrix_apply]
    exact Equiv.sum_comp eI (fun q => (obsAt a a' z L κ τ U * S * Hℓ⁻¹) (eO.symm i, α) q *
      I q (x, β))
  have hval : (P.obsMat E0 e0 *ᵥ P.anchorGen Hi w (eS (.inl x))) i =
      (P.obsMat E0 e0 * wordMat Hi (P.rawMat (ZMod p)) w (Hi * P.sigmaMat)) i (eS (.inl x)) := by
    rw [anchorGen_eq_wordMat]; rfl
  rw [isIntL_iff_ordL, hval]
  rcases hx : ordL ((P.obsMat E0 e0 * wordMat Hi (P.rawMat (ZMod p)) w (Hi * P.sigmaMat)) i
    (eS (.inl x))) with _ | o
  · exact le_top
  · refine WithTop.coe_le_coe.mpr (not_lt.mp fun ho => ?_)
    obtain ⟨α, β, hne⟩ := hord i (eS (.inl x)) o hx
    rw [hkey, Matrix.of_apply] at hne
    exact hne (h4 (w.map eF.symm) (eO.symm i, α) (x, β) o ho)

end Counting
