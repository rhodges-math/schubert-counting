module

public import SchubertCounting.Paper.CountingRankDigitFlat
public import SchubertCounting.Paper.CountingRankDigitBorder

/-!
# The rational weight bound: the order of a rational value at nearby costs

For a signed square `S` of size `n` with determinant order `d` at costs `a` and `d'` at costs
`a' = m a + ε` (`m ≥ 0`, `|ε_i| ≤ 1`), `|d' - m d| ≤ n` (`abs_ordDet_sub_le`). By evaluation at
generic matrices both orders, multiplied by a common size `ℓ`, are orders of determinants of generic
values; these are quotients of polynomials by `Δ^{nℓ}`, whose orders at two costs are compared in
`CountingRankDigitFlat`.

For the scalar output `x = C Q⁻¹ B` of a system with bordered square `[[Q, B], [C, 0]]` of size
`q + 1`, `ord x` is the difference of the determinant orders of the bordered square and of `Q`
(`isOrdDet_border`), so `|ord x' - m ord x| ≤ (q + 1) + q ≤ 2 (q + 1)`: this is the rational
weight bound
(`rationalWeightBound_of_finiteValues`). The system stays defined at the new costs by
`isSysOutL_transfer`.
-/

@[expose] public section

namespace Counting

namespace CostChange

open SkewFields Matrix MvPolynomial Finset

section Shift

variable {k : Type*} [Field k] {r ℓ : ℕ}

/-- **Orders at two costs.** If the group degrees of every monomial of `P` are within total
distance `R` of `d`, then at costs `a` and `a' = m a + ε` (`m ≥ 0`, `|ε_i| ≤ 1`) the orders satisfy
`|ord' - m ord - ∑_i ε_i d_i| ≤ R`. -/
theorem abs_order_shift_le {L : Type*} [Field L] {ι : MvPolynomial (GVar r ℓ) k →+* L}
    (hι : Function.Injective ι) {P : MvPolynomial (GVar r ℓ) k} (hP : P ≠ 0)
    {d : Fin r → ℤ} {R : ℤ} (hN : NearDeg d R P) {a a' : Fin r → ℤ} {m : ℤ} (hm : 0 ≤ m)
    (hε : ∀ i, |a' i - m * a i| ≤ 1) :
    |(wtMap ι (costWt a') P).order - m * (wtMap ι (costWt a) P).order -
      ∑ i, (a' i - m * a i) * d i| ≤ R := by
  obtain ⟨-, m₀, hm₀, ho, hmin⟩ := exists_order_wtMap hι (costWt a) hP
  obtain ⟨-, m₁, hm₁, ho', hmin'⟩ := exists_order_wtMap hι (costWt a') hP
  have key : ∀ μ ∈ P.support, |monoWt (costWt a') μ - m * monoWt (costWt a) μ -
      ∑ i, (a' i - m * a i) * d i| ≤ R := by
    intro μ hμ
    rw [monoWt_costWt, monoWt_costWt]
    have he : ∑ i, a' i * grpDeg i μ - m * ∑ i, a i * grpDeg i μ -
        ∑ i, (a' i - m * a i) * d i = ∑ i, (a' i - m * a i) * (grpDeg i μ - d i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he]
    calc |∑ i, (a' i - m * a i) * (grpDeg i μ - d i)|
        ≤ ∑ i, |(a' i - m * a i) * (grpDeg i μ - d i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |grpDeg i μ - d i| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hε i)
      _ ≤ R := hN μ hμ
  rw [ho, ho']
  have h0 := abs_le.mp (key m₀ hm₀)
  have h1 := abs_le.mp (key m₁ hm₁)
  have hle : m * monoWt (costWt a) m₀ ≤ m * monoWt (costWt a) m₁ :=
    mul_le_mul_of_nonneg_left (hmin m₁ hm₁) hm
  have hle' := hmin' m₀ hm₀
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- `Δ^{nℓ}` times the generic value of the flattened determinant is the flattened polynomial
determinant, at every costs. -/
theorem wtMap_det_pVal (a : Fin r → ℤ) {n : ℕ}
    (B : Option (Fin r × Bool) → Matrix (Fin n) (Fin n) k) :
    wtMap (algebraMap (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ)) (costWt a)
        (flatMat fun x y => pVal (ℓ := ℓ) B x y).det =
      wtMap (algebraMap (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ)) (costWt a)
          (genDelta ^ (n * ℓ)) * (flatMat fun x y => wtMat a (wVal B x y)).det := by
  have h1 : (algebraMap (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ)).mapMatrix
      (flatMat fun x y => pVal (ℓ := ℓ) B x y) =
      algebraMap (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ) genDelta •
        flatMat fun x y => wVal (ℓ := ℓ) B x y := by
    ext ⟨x, p⟩ ⟨y, q⟩
    exact congrFun (congrFun (pVal_map B x y) p) q
  rw [← wtLift_algebraMap, ← wtLift_algebraMap, RingHom.map_det, h1, det_smul, map_mul, map_pow,
    RingHom.map_det, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp only [map_pow]
  rfl

/-- **Determinant orders at two costs, generically.** -/
theorem abs_detOrder_sub_le {n : ℕ} (hℓ : 0 < ℓ)
    (B : Option (Fin r × Bool) → Matrix (Fin n) (Fin n) k) {a a' : Fin r → ℤ} {m d d' : ℤ}
    (hm : 0 ≤ m) (hε : ∀ i, |a' i - m * a i| ≤ 1)
    (hd : (flatMat fun x y => wtMat (ℓ := ℓ) a (wVal B x y)).det ≠ 0 ∧
      (flatMat fun x y => wtMat (ℓ := ℓ) a (wVal B x y)).det.order = ℓ * d)
    (hd' : (flatMat fun x y => wtMat (ℓ := ℓ) a' (wVal B x y)).det ≠ 0 ∧
      (flatMat fun x y => wtMat (ℓ := ℓ) a' (wVal B x y)).det.order = ℓ * d') :
    |d' - m * d| ≤ n := by
  have hι : Function.Injective (algebraMap (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ)) :=
    IsFractionRing.injective _ _
  have hD : genDelta (k := k) (r := r) (ℓ := ℓ) ^ (n * ℓ) ≠ 0 := pow_ne_zero _ genDelta_ne_zero
  have hDb : ∀ b, wtMap (algebraMap _ (GenField k r ℓ)) (costWt b)
      (genDelta (k := k) (r := r) (ℓ := ℓ) ^ (n * ℓ)) ≠ 0 := fun b =>
    (map_ne_zero_iff _ (wtMap_injective hι _)).mpr hD
  have hT : (flatMat fun x y => pVal (ℓ := ℓ) B x y).det ≠ 0 := by
    intro h0
    have := wtMap_det_pVal (k := k) (ℓ := ℓ) a B
    rw [h0, map_zero] at this
    exact mul_ne_zero (hDb a) hd.1 this.symm
  have hord : ∀ b e, (flatMat fun x y => wtMat (ℓ := ℓ) b (wVal B x y)).det ≠ 0 ∧
      (flatMat fun x y => wtMat (ℓ := ℓ) b (wVal B x y)).det.order = ℓ * e →
      (wtMap (algebraMap _ (GenField k r ℓ)) (costWt b)
        (flatMat fun x y => pVal (ℓ := ℓ) B x y).det).order =
      (wtMap (algebraMap _ (GenField k r ℓ)) (costWt b)
        (genDelta (k := k) (r := r) (ℓ := ℓ) ^ (n * ℓ))).order + ℓ * e := fun b e he => by
    rw [wtMap_det_pVal, HahnSeries.order_mul_of_ne_zero (mul_ne_zero
      (HahnSeries.leadingCoeff_ne_zero.mpr (hDb b)) (HahnSeries.leadingCoeff_ne_zero.mpr he.1)),
      he.2]
  have hT' := abs_order_shift_le hι hT (nearDeg_det_pVal B) hm hε
  have hD' := abs_order_shift_le hι hD (nearDeg_genDelta_pow (n * ℓ)) hm hε
  rw [hord a d hd, hord a' d' hd'] at hT'
  set S := ∑ i, (a' i - m * a i) * ((n * ℓ * ℓ : ℕ) : ℤ)
  set oD := (wtMap (algebraMap _ (GenField k r ℓ)) (costWt a)
    (genDelta (k := k) (r := r) (ℓ := ℓ) ^ (n * ℓ))).order
  set oD' := (wtMap (algebraMap _ (GenField k r ℓ)) (costWt a')
    (genDelta (k := k) (r := r) (ℓ := ℓ) ^ (n * ℓ))).order
  have key : (ℓ : ℤ) * (d' - m * d) =
      (oD' + ℓ * d' - m * (oD + ℓ * d) - S) - (oD' - m * oD - S) := by ring
  have h3 : (ℓ : ℤ) * |d' - m * d| ≤ ℓ * n := by
    have hℓ0 : (0 : ℤ) ≤ ℓ := by positivity
    rw [← abs_of_nonneg hℓ0, ← abs_mul, abs_of_nonneg hℓ0, key]
    refine (abs_sub _ _).trans ?_
    push_cast at hT' hD'
    linarith
  exact le_of_mul_le_mul_left h3 (by exact_mod_cast hℓ)

end Shift

section Finite

variable {k : Type} [Field k] {r : ℕ}

/-- **Determinant orders of a signed square at two costs** (from evaluation at generic matrices).
-/
theorem abs_ordDet_sub_le (hFV : FiniteValues) [Finite k] {n : ℕ}
    (S : Option (Fin r × Bool) → Matrix (Fin n) (Fin n) k) {a a' : Fin r → ℤ} {m d d' : ℤ}
    (hm : 0 ≤ m) (hε : ∀ i, |a' i - m * a i| ≤ 1) (hd : IsOrdDet (signedPencilL a S) d)
    (hd' : IsOrdDet (signedPencilL a' S) d') : |d' - m * d| ≤ n := by
  obtain ⟨ℓ, hℓ, h⟩ := hFV k (Or.inl inferInstance) r {a, a'} Empty Unit (fun e => e.elim)
    (fun e => e.elim) (fun _ => n) (fun e => e.elim) (fun _ => pencilExpr S)
    fun b _ => ⟨fun t => t.elim, fun _ i j => ⟨_, eval_pencilExpr_L b S i j⟩⟩
  have key : ∀ b ∈ ({a, a'} : Finset (Fin r → ℤ)), ∀ e, IsOrdDet (signedPencilL b S) e →
      (flatMat fun x y => wtMat (ℓ := ℓ) b (wVal S x y)).det ≠ 0 ∧
      (flatMat fun x y => wtMat (ℓ := ℓ) b (wVal S x y)).det.order = ℓ * e := by
    intro b hb e he
    obtain ⟨-, -, -, h4⟩ := h b hb
    exact h4 () _ _ e (fun i j => eval_pencilExpr_L b S i j)
      (fun i j => eval_pencilExpr_gen b S i j) he
  exact abs_detOrder_sub_le hℓ S hm hε (key a (by simp) d hd) (key a' (by simp) d' hd')

/-- The bordered square of a system, with coefficients indexed by `Fin (q + 1)`. -/
def borderSq {q : ℕ} (Q : Option (Fin r × Bool) → Matrix (Fin q) (Fin q) k)
    (B : Option (Fin r × Bool) → Matrix (Fin q) (Fin 1) k)
    (C : Option (Fin r × Bool) → Matrix (Fin 1) (Fin q) k) (j : Option (Fin r × Bool)) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) k :=
  (fromBlocks (Q j) (B j) (C j) 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The signed pencil at the bordered square. -/
theorem signedPencilL_borderSq (a : Fin r → ℤ) {q : ℕ}
    (Q : Option (Fin r × Bool) → Matrix (Fin q) (Fin q) k)
    (B : Option (Fin r × Bool) → Matrix (Fin q) (Fin 1) k)
    (C : Option (Fin r × Bool) → Matrix (Fin 1) (Fin q) k) :
    signedPencilL a (borderSq Q B C) =
      (fromBlocks (signedPencilL a Q) (signedPencilL a B) (signedPencilL a C) 0).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  simp only [signedPencilL_eq]
  rw [← sgnPencil_fromBlocks]
  rfl

/-- The order of the output of a system is the difference of the determinant orders of its
bordered square and of `Q`. -/
theorem exists_ordDet_output (a : Fin r → ℤ) {q : ℕ}
    {Q : Option (Fin r × Bool) → Matrix (Fin q) (Fin q) k}
    {B : Option (Fin r × Bool) → Matrix (Fin q) (Fin 1) k}
    {C : Option (Fin r × Bool) → Matrix (Fin 1) (Fin q) k} {x : Laur (SkewD k r)}
    (hx : IsSysOutL a Q B C x) (hx0 : x ≠ 0) :
    ∃ dQ, IsOrdDet (signedPencilL a Q) dQ ∧
      IsOrdDet (signedPencilL a (borderSq Q B C)) (dQ + ordZ x) := by
  obtain ⟨Qi, h1, h2, rfl⟩ := hx
  obtain ⟨dQ, hdQ⟩ := exists_isOrdDet (M := signedPencilL a Q) ⟨⟨_, Qi, h1, h2⟩, rfl⟩
  refine ⟨dQ, hdQ, ?_⟩
  rw [signedPencilL_borderSq]
  exact (isOrdDet_border h1 h2 _ _ hdQ hx0).submatrix _

/-- **The rational weight bound**, from evaluation at generic matrices. -/
theorem rationalWeightBound_of_finiteValues (hFV : FiniteValues) : RationalWeightBound := by
  intro k _ _ r q Q B C a a' m x hm hε hx hx0
  obtain ⟨hex, hiff⟩ := isSysOutL_transfer a' hx
  refine ⟨hex, fun x' hx' => ⟨ordZ x, ordZ x', ordL_of_ne hx0,
    ordL_of_ne ((hiff x' hx').mp hx0), ?_⟩⟩
  have hm0 : 0 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  obtain ⟨dQ, hQ, hB⟩ := exists_ordDet_output a hx hx0
  obtain ⟨dQ', hQ', hB'⟩ := exists_ordDet_output a' hx' ((hiff x' hx').mp hx0)
  have h1 := abs_le.mp (abs_ordDet_sub_le hFV Q hm0 hε hQ hQ')
  have h2 := abs_le.mp (abs_ordDet_sub_le hFV (borderSq Q B C) hm0 hε hB hB')
  rw [abs_le]
  push_cast at h1 h2
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end Finite

end CostChange

end Counting
