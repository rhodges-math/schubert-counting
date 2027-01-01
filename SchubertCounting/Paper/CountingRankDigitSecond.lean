module

public import SchubertCounting.Paper.CountingRankDigitSecondGen
public import SchubertCounting.Paper.CountingRankDigitRational
public import SchubertCounting.Paper.CountingRankOptFormula

/-!
# The second weight bound: the second pencil at nearby costs

With generic second matrices `Y_f` of size `h`, evaluation at generic matrices over `K = 𝕜(Y)`
gives a size `ℓ` at which the ranks and determinant orders of `H(Y)` and `H'(Y)` are those of their
generic values. Both generic determinants are the images of one polynomial `T` in the entries of
the generic first and second matrices, of total degree at most `shℓ(D + 1)`, under the weighted
maps at costs `(a, b)` and `(a', b')`. So `T ≠ 0` gives the invertibility of `H'(Y)`, and the
orders differ from `m` times each other by at most `shℓ(D + 1)` (`abs_order_sub_le_totalDegree`).
Dividing by `ℓ` gives the second weight bound (`secondWeightBound_of_finiteValues`); with the
rational weight bound these are the **weight-change bounds** (`changeWeight_of_finiteValues`).
-/

@[expose] public section

namespace Counting

namespace CostChange

open SkewFields Matrix MvPolynomial

/-- **Orders at two weights, by total degree.** -/
theorem abs_order_sub_le_totalDegree {σ k L : Type*} [Field k] [Field L]
    {ι : MvPolynomial σ k →+* L} (hι : Function.Injective ι) {P : MvPolynomial σ k} (hP : P ≠ 0)
    {w w' : σ → ℤ} {m : ℤ} (hm : 0 ≤ m) (hε : ∀ v, |w' v - m * w v| ≤ 1) :
    |(wtMap ι w' P).order - m * (wtMap ι w P).order| ≤ P.totalDegree := by
  refine abs_order_wtMap_sub_le hι hP hm fun μ hμ => ?_
  have he : monoWt w' μ - m * monoWt w μ = ∑ v ∈ μ.support, (μ v : ℤ) * (w' v - m * w v) := by
    simp only [monoWt, Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [he]
  calc |∑ v ∈ μ.support, (μ v : ℤ) * (w' v - m * w v)| ≤ ∑ v ∈ μ.support, (μ v : ℤ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => by
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_of_le_one_right (by positivity) (hε v))
    _ ≤ P.totalDegree := by
        have := le_totalDegree hμ
        unfold Finsupp.sum at this
        exact_mod_cast this

/-- The total degree of a determinant. -/
theorem totalDegree_det_le {σ k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ k)) {R : ℕ} (h : ∀ i j, (M i j).totalDegree ≤ R) :
    M.det.totalDegree ≤ Fintype.card n * R := by
  rw [det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : k →+* MvPolynomial σ k)]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ _i : n, R := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * R := by simp

/-- **The second weight bound**, from evaluation at generic matrices. -/
theorem secondWeightBound_of_finiteValues (hFV : FiniteValues) : SecondWeightBound := by
  intro k _ _ r s F _ P P' m D h hm hB ha hb hD hH
  have hm0 : 0 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  let e : Fin (s * h) ≃ Fin s × Fin h := finProdFinEquiv.symm
  let Q : Bool → OptData k r s F := fun t => cond t P' P
  let E : Bool → Matrix (Fin (s * h)) (Fin (s * h)) (RatExpr (GenSecond k F h) (Option (Fin r))) :=
    fun t => (secondExpr (Q t) (rankGenSecond k h)).submatrix e e
  obtain ⟨ℓ, hℓ, hfv⟩ := hFV (GenSecond k F h) (Or.inr ⟨k, F × Fin h × Fin h, inferInstance,
    inferInstance, inferInstance, ⟨RingEquiv.refl _⟩⟩) r {P.a, P'.a} Bool Bool
    (fun _ => s * h) (fun _ => s * h) (fun _ => s * h) E E fun a _ =>
      ⟨fun t i j => ⟨_, eval_secondExpr_L { Q t with a := a } (rankGenSecond k h) (e i) (e j)⟩,
        fun t i j => ⟨_, eval_secondExpr_L { Q t with a := a } (rankGenSecond k h) (e i) (e j)⟩⟩
  -- the generic values
  let T := (flatMat fun i j => secPoly (ℓ := ℓ) P.B (e i) (e j)).det
  let wt : Bool → SVar r ℓ F h → ℤ := fun t => secWt (Q t).a (Q t).b
  let Mℓ : Bool → Matrix (Fin (s * h)) (Fin (s * h)) (Matrix (Fin ℓ) (Fin ℓ) _) :=
    fun t i j => secMat (Q t).a (Q t).b (secPoly (ℓ := ℓ) P.B (e i) (e j))
  have hgen : ∀ t i j, (E t i j).Eval (algebraMap (GenSecond k F h) _) (genLetter ℓ (Q t).a)
      (Mℓ t i j) := fun t i j => by
    have := eval_secondExpr_gen (ℓ := ℓ) (Q t) (Q t).a (e i) (e j)
    have hQB : (Q t).B = P.B := by cases t; rfl; exact hB
    rwa [hQB] at this
  have hdet : ∀ t, (flatMat (Mℓ t)).det = wtMap secEmb (wt t) T := fun t =>
    (RingHom.map_det (wtMap secEmb (wt t)) _).symm
  have hlow : ∀ t i j, (E t i j).Eval (constL (GenSecond k F h) r) (compLetter (Q t).a)
      (((Q t).secondPencil (GenSecond k F h) (rankGenSecond k h)).submatrix e e i j) :=
    fun t i j => eval_secondExpr_L (Q t) (rankGenSecond k h) (e i) (e j)
  have hmem : ∀ t, (Q t).a ∈ ({P.a, P'.a} : Finset (Fin r → ℤ)) := by
    intro t; cases t <;> simp [Q]
  have hord : ∀ t o, IsOrdDet ((Q t).secondPencil (GenSecond k F h) (rankGenSecond k h)) o →
      wtMap secEmb (wt t) T ≠ 0 ∧ (wtMap secEmb (wt t) T).order = ℓ * o := fun t o ho => by
    obtain ⟨-, -, -, h4⟩ := hfv _ (hmem t)
    rw [← hdet]
    exact h4 t _ (Mℓ t) o (hlow t) (hgen t) (ho.submatrix e)
  obtain ⟨o, ho⟩ := exists_isOrdDet hH
  have hT : T ≠ 0 := fun h0 => (hord false o ho).1 (by rw [h0, map_zero])
  have hT' : wtMap secEmb (wt true) T ≠ 0 :=
    (map_ne_zero_iff _ (wtMap_injective secEmb_injective _)).mpr hT
  refine ⟨?_, fun o o' ho ho' => ?_⟩
  · obtain ⟨-, -, h3, -⟩ := hfv _ (hmem true)
    have hr := h3 true _ (Mℓ true) (hlow true) (hgen true)
    have hu : IsUnit (flatMat (Mℓ true)) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet]
      exact isUnit_iff_ne_zero.mpr hT'
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hr
    have hr' : rightRank ((P'.secondPencil (GenSecond k F h) (rankGenSecond k h)).submatrix e e) =
        Fintype.card (Fin (s * h)) := by
      rw [Fintype.card_fin]
      exact Nat.eq_of_mul_eq_mul_right hℓ hr
    have := isUnit_submatrix (isUnit_of_rightRank_eq hr') e.symm
    simpa [Matrix.submatrix_submatrix] using this
  · have h1 := (hord false o ho).2
    have h2 := (hord true o' ho').2
    have hb' := abs_order_sub_le_totalDegree (secEmb_injective (k := k) (r := r) (ℓ := ℓ)
      (F := F) (h := h)) hT (w := wt false) (w' := wt true) hm0 fun v => by
        rcases v with v | y
        · exact ha v.1
        · exact hb y.1
    have hdeg : T.totalDegree ≤ s * h * ℓ * (D + 1) := by
      have := totalDegree_det_le (flatMat fun i j => secPoly (ℓ := ℓ) P.B (e i) (e j))
        (R := D + 1) fun i j => totalDegree_secPoly_le P.B hD _ _ _ _
      simpa [Fintype.card_prod, Fintype.card_fin] using this
    rw [h1, h2] at hb'
    have h3 : (ℓ : ℤ) * |o' - m * o| ≤ ℓ * (s * h * (D + 1)) := by
      have hℓ0 : (0 : ℤ) ≤ ℓ := by positivity
      rw [← abs_of_nonneg hℓ0, ← abs_mul, abs_of_nonneg hℓ0]
      calc |(ℓ : ℤ) * (o' - m * o)| = |ℓ * o' - m * (ℓ * o)| := by ring_nf
        _ ≤ T.totalDegree := hb'
        _ ≤ ((s * h * ℓ * (D + 1) : ℕ) : ℤ) := by exact_mod_cast hdeg
        _ = ℓ * (s * h * (D + 1)) := by push_cast; ring
    exact le_of_mul_le_mul_left h3 (by exact_mod_cast hℓ)

/-- **The weight-change bounds**, from evaluation at generic matrices. -/
theorem changeWeight_of_finiteValues (hFV : FiniteValues) : ChangeWeight :=
  ⟨rationalWeightBound_of_finiteValues hFV, secondWeightBound_of_finiteValues hFV⟩

end CostChange

end Counting
