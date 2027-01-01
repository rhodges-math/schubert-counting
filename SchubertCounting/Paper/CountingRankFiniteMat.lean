module

public import SchubertCounting.Paper.CountingRankFiniteKey
public import SchubertCounting.Paper.CountingRankEvalDomainExpr

/-!
# Matrices of computations at matrices (for evaluation at generic matrices)

Matrices over `𝔻((π))` whose entries have coefficients in the domain of the evaluation at `W` are
evaluated entrywise (`Counting.evSerMat`); this is multiplicative and sends `diag(π^{μ_i})` to
`diag(π^{μ_i} I_ℓ)`. Integral series evaluate to matrices of integral Laurent series
(`Counting.laurInt`), so integral units over `𝒪` evaluate to matrices whose flattenings have
determinant of order `0` (`Counting.det_order_eq_zero`), and the flattening of `diag(π^{μ_i} I_ℓ)`
has determinant `π^{ℓ ∑ μ_i}` (`Counting.det_flatMat_diag`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Ev

variable {k : Type} [Field k] {r : ℕ} {K : Type} [Field K] [Algebra k K] {ℓ : ℕ}
  (W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) {m n p : Type*}

/-- A matrix whose entries have coefficients in the domain, as a matrix over `serSub`. -/
def serMat (M : Matrix m n (Laur (SkewD k r))) (hM : ∀ i j, M i j ∈ serSub (domSub k W)) :
    Matrix m n (serSub (G := Multiplicative ℤ) (domSub k W)) := fun i j => ⟨M i j, hM i j⟩

/-- **Entrywise evaluation at `W`** of a matrix over `𝔻((π))`. -/
noncomputable def evSerMat (M : Matrix m n (Laur (SkewD k r)))
    (hM : ∀ i j, M i j ∈ serSub (domSub k W)) :
    Matrix m n (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries K)) :=
  (serMat W M hM).map (evalSer k W)

/-- Entrywise evaluation is multiplicative. -/
theorem evSerMat_mul [Fintype n] {M : Matrix m n (Laur (SkewD k r))}
    {N : Matrix n p (Laur (SkewD k r))} (hM : ∀ i j, M i j ∈ serSub (domSub k W))
    (hN : ∀ i j, N i j ∈ serSub (domSub k W)) (hMN : ∀ i j, (M * N) i j ∈ serSub (domSub k W)) :
    evSerMat W (M * N) hMN = evSerMat W M hM * evSerMat W N hN := by
  have e : serMat W (M * N) hMN = serMat W M hM * serMat W N hN := by
    refine Matrix.ext fun i j => Subtype.ext ?_
    simp [serMat, Matrix.mul_apply]
  rw [evSerMat, e, Matrix.map_mul]
  rfl

/-- Entrywise evaluation maps the identity to the identity. -/
theorem evSerMat_one [DecidableEq n] (h : ∀ i j, (1 : Matrix n n (Laur (SkewD k r))) i j ∈
    serSub (domSub k W)) : evSerMat W 1 h = 1 := by
  have e : serMat W 1 h = 1 := Matrix.ext fun i j => Subtype.ext (by
    by_cases hij : i = j <;> simp [serMat, Matrix.one_apply, hij])
  rw [evSerMat, e, Matrix.map_one _ (map_zero _) (map_one _)]

/-- Entrywise evaluation of `diag(π^{μ_i})`. -/
theorem evSerMat_diag [DecidableEq n] (μ : n → ℤ)
    (h : ∀ i j, (diagonal fun i => piPow (μ i) : Matrix n n (Laur (SkewD k r))) i j ∈
      serSub (domSub k W)) :
    evSerMat W (diagonal fun i => piPow (μ i)) h =
      diagonal fun i => diagonal fun _ => HahnSeries.single (μ i) 1 := by
  have e : serMat W _ h = diagonal fun i => ⟨piPow (μ i), piPow_mem_serSub (μ i)⟩ :=
    Matrix.ext fun i j => Subtype.ext (by
      by_cases hij : i = j <;> simp [serMat, hij])
  rw [evSerMat, e, Matrix.diagonal_map (map_zero _)]
  congr 1
  funext i
  exact evalSer_piPow (μ i)

end Ev

section Int

variable (K : Type*) [Field K]

/-- The integral Laurent series `K[[π]] ⊂ K((π))`. -/
def laurInt : Subring (LaurentSeries K) where
  carrier := {x | 0 ≤ x.order}
  one_mem' := by simp [HahnSeries.order_one]
  zero_mem' := by simp [HahnSeries.order_zero]
  mul_mem' := by
    intro x y hx hy
    by_cases h0 : x = 0
    · simp [h0]
    by_cases h1 : y = 0
    · simp [h1]
    show 0 ≤ (x * y).order
    rw [HahnSeries.order_mul h0 h1]
    exact add_nonneg hx hy
  add_mem' := by
    intro x y hx hy
    by_cases h : x + y = 0
    · show 0 ≤ (x + y).order
      rw [h, HahnSeries.order_zero]
    exact le_trans (le_min hx hy) (HahnSeries.min_order_le_order_add h)
  neg_mem' := by
    intro x hx
    show 0 ≤ (-x).order
    rw [HahnSeries.order_neg]
    exact hx

variable {K}

/-- A Laurent series without negative exponents is integral. -/
theorem mem_laurInt_of_coeff {x : LaurentSeries K} (h : ∀ u < 0, x.coeff u = 0) :
    x ∈ laurInt K := by
  by_cases h0 : x = 0
  · rw [h0]
    exact (laurInt K).zero_mem
  show 0 ≤ x.order
  by_contra hneg
  exact (HahnSeries.coeff_order_eq_zero.not.mpr h0) (h _ (not_le.mp hneg))

/-- Determinants of integral matrices are integral. -/
theorem det_mem_laurInt {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n (LaurentSeries K)}
    (h : ∀ i j, X i j ∈ laurInt K) : X.det ∈ laurInt K := by
  have e := RingHom.map_det (laurInt K).subtype (fun i j => ⟨X i j, h i j⟩)
  have e' : (laurInt K).subtype.mapMatrix (fun i j => ⟨X i j, h i j⟩) = X := rfl
  rw [e'] at e
  rw [← e]
  exact Subtype.property _

/-- **Integral units have determinant of order `0`.** -/
theorem det_order_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n (LaurentSeries K)} (hX : ∀ i j, X i j ∈ laurInt K)
    (hY : ∀ i j, Y i j ∈ laurInt K) (h : X * Y = 1) : X.det ≠ 0 ∧ X.det.order = 0 := by
  have hd : X.det * Y.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have h0 : X.det ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have h1 : Y.det ≠ 0 := right_ne_zero_of_mul_eq_one hd
  have e := HahnSeries.order_mul h0 h1
  rw [hd, HahnSeries.order_one] at e
  have a : 0 ≤ X.det.order := det_mem_laurInt hX
  have b : 0 ≤ Y.det.order := det_mem_laurInt hY
  exact ⟨h0, by omega⟩

/-- Products of powers of `π`. -/
theorem prod_single_one {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∏ x ∈ s, (HahnSeries.single (f x) (1 : K) : LaurentSeries K) =
      HahnSeries.single (∑ x ∈ s, f x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, HahnSeries.single_mul_single, mul_one]

/-- The flattening of `diag(π^{μ_i} I_ℓ)` has determinant `π^{ℓ ∑ μ_i}`. -/
theorem det_flatMat_diag {n : Type*} [Fintype n] [DecidableEq n] {ℓ : ℕ} (μ : n → ℤ) :
    (flatMat (diagonal fun i => (diagonal fun _ => HahnSeries.single (μ i) 1 :
      Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries K)))).det =
      HahnSeries.single ((ℓ : ℤ) * ∑ i, μ i) 1 := by
  have e : flatMat (diagonal fun i => (diagonal fun _ => HahnSeries.single (μ i) 1 :
      Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries K))) =
      diagonal fun q : n × Fin ℓ => HahnSeries.single (μ q.1) 1 := by
    refine Matrix.ext fun ⟨i, p⟩ ⟨j, q⟩ => ?_
    by_cases hij : i = j
    · subst hij
      by_cases hpq : p = q
      · subst hpq
        simp [flatMat]
      · simp [flatMat, hpq]
    · simp [flatMat, hij]
  rw [e, Matrix.det_diagonal, prod_single_one, Fintype.sum_prod_type]
  congr 1
  simp [Finset.mul_sum]

end Int

/-- Integral series evaluate to matrices of integral Laurent series. -/
theorem evalSer_mem_laurInt {k : Type} [Field k] {r : ℕ} {K : Type} [Field K] [Algebra k K]
    {ℓ : ℕ} {W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K} {x : Laur (SkewD k r)} (hx : IsIntL x)
    (h : x ∈ serSub (domSub k W)) (p q : Fin ℓ) : evalSer k W ⟨x, h⟩ p q ∈ laurInt K :=
  mem_laurInt_of_coeff fun u hu => by
    rw [evalSer_coeff]
    have e := domHom_congr (W := W) (hx u hu) (mem_serSub_iff.mp h _) (domSub k W).zero_mem
    exact (congrFun (congrFun e p) q).trans (congrFun (congrFun (map_zero (domHom k W)) p) q)

end Counting
