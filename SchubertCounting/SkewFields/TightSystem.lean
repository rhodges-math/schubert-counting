module

public import SchubertCounting.SkewFields.TightPrimary

/-! # A linear system for `u T v`

Let `R'` be a representation on states `σ` (for instance the tight part of a representation)
and let `T` be a
two-sided inverse of `I - X⁰`, `X⁰ = ∑_ℓ M⁰_ℓ [ℓ]`, over `k((F))`. The value `u T v` is the output
of a linear system whose matrix is an affine pencil in the letters `U_i` with constant
coefficients (`SkewFields.tightPencil`): unknowns `y_x` (`x ∈ σ`) and `v_{i,y}` (`i ∈ ι`,
`y ∈ σ`), the equations `U_i v_{i,y} = y_y` implementing the inverse letters, and
`y_x - ∑_{y,i} (M⁰_{U_i})ₓᵧ U_i y_y - ∑_{y,i} (M⁰_{U_i⁻¹})ₓᵧ v_{i,y} = v_x`; the output is
`∑ u_x y_x`. It has `|σ| (1 + |ι|)` unknowns.

* `SkewFields.mulVec_tightPencil_inl`, `SkewFields.mulVec_tightPencil_inr`: the equations.
* `SkewFields.isUnit_tightPencil`: the system matrix is invertible.
* `SkewFields.tightPencil_solution`: its solution has output `u T v`.
-/

@[expose] public section

namespace SkewFields

open Matrix LinRep MNSeries

variable {k ι : Type*} [Field k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι]
  {a : ι → ℤ} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The pencil of the system: constant part (`none`) and the coefficient of each `U_i`. -/
def tightPencil (R' : LinRep k (ι × Bool) σ) : Option ι → Matrix (σ ⊕ ι × σ) (σ ⊕ ι × σ) k
  | none => Matrix.of fun r c => match r, c with
    | .inl x, .inl y => if x = y then 1 else 0
    | .inl x, .inr (i, y) => -R'.trans (i, false) x y
    | .inr (_, y), .inl y' => if y = y' then -1 else 0
    | .inr _, .inr _ => 0
  | some i => Matrix.of fun r c => match r, c with
    | .inl x, .inl y => -R'.trans (i, true) x y
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => 0
    | .inr (i', y), .inr (i'', y') => if i' = i ∧ i'' = i ∧ y = y' then 1 else 0

/-- The right side of the system: `v` on the unknowns `y`, zero on the unknowns `v_{i,y}`. -/
def tightIn (v : σ → k) : σ ⊕ ι × σ → k := Sum.elim v 0

/-- The output row: `u` on the unknowns `y`. -/
def tightOut (u : σ → k) : σ ⊕ ι × σ → k := Sum.elim u 0

variable (R' : LinRep k (ι × Bool) σ)

local notation "Q" => evalPencil (tightPencil R') (SeriesField.U (k := k) a)

/-- The equation of the unknown `v_{i,y}`: `U_i v_{i,y} - y_y`. -/
theorem mulVec_tightPencil_inr (z : σ ⊕ ι × σ → SeriesField k ι a) (i : ι) (y : σ) :
    (Q *ᵥ z) (.inr (i, y)) = SeriesField.U a i * z (.inr (i, y)) - z (.inl y) := by
  simp only [mulVec, dotProduct, evalPencil, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, tightPencil]
  simp only [apply_ite (algebraMap k (SeriesField k ι a)), map_one, map_neg, map_zero, ite_mul,
    one_mul, neg_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    zero_add, add_zero, Finset.sum_const_zero]
  rw [sub_eq_neg_add]
  congr 1
  have hin : ∀ x x₁, (∑ x₂, if i = x₂ ∧ x = x₂ ∧ y = x₁ then SeriesField.U (k := k) a x₂ else 0) =
      if x = i ∧ x₁ = y then SeriesField.U a i else 0 := by
    intro x x₁
    rw [Fintype.sum_eq_single i (fun b hb => ite_eq_right (fun h => hb h.1.symm))]
    by_cases h : x = i ∧ x₁ = y
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right (fun h' => h ⟨h'.2.1, h'.2.2.symm⟩), ite_eq_right h]
  simp only [hin, ite_mul, zero_mul]
  rw [Fintype.sum_eq_single i (fun b hb => Finset.sum_eq_zero fun x₁ _ =>
      ite_eq_right (fun h => hb h.1)),
    Fintype.sum_eq_single y (fun b hb => ite_eq_right (fun h => hb h.2)),
    ite_eq_left ⟨rfl, rfl⟩]

/-- The equation of the unknown `y_x`. -/
theorem mulVec_tightPencil_inl (z : σ ⊕ ι × σ → SeriesField k ι a) (x : σ) :
    (Q *ᵥ z) (.inl x) = z (.inl x) - ∑ y, ∑ i,
      (C (R'.trans (i, true) x y) * SeriesField.U a i * z (.inl y) +
        C (R'.trans (i, false) x y) * z (.inr (i, y))) := by
  simp only [mulVec, dotProduct, evalPencil, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, tightPencil]
  simp only [apply_ite (algebraMap k (SeriesField k ι a)), map_one, map_neg, map_zero, ite_mul,
    one_mul, neg_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    add_zero, Finset.sum_const_zero, Finset.sum_add_distrib, add_mul]
  rw [sub_eq_add_neg, neg_add, ← add_assoc]
  congr 1
  · congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [neg_mul]
    rfl
  · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [← Finset.sum_neg_distrib]
    rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The letter `(i, true)` is `U_i`. -/
theorem letterVal_true (i : ι) : letterVal (k := k) a (i, true) = SeriesField.U a i := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The letter `(i, false)` is `U_i⁻¹`. -/
theorem letterVal_false (i : ι) : letterVal (k := k) a (i, false) = (SeriesField.U a i)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have e : wordElt a [(i, false)] = (wordElt a [(i, true)])⁻¹ := by
    simp only [wordElt]
    rw [← map_inv, ← mk_letterInv]
    rfl
  rw [← letterVal_true, letterVal, letterVal, ← map_mul, e, inv_mul_cancel, map_one]

omit [Fintype ι] [DecidableEq ι] in
/-- Constants are central. -/
theorem C_mul_comm (c : k) (x : SeriesField k ι a) : C c * x = x * C c :=
  Algebra.commutes c x

omit [Fintype ι] [DecidableEq ι] in
/-- The letters are nonzero. -/
theorem U_ne_zero (i : ι) : (SeriesField.U a i : SeriesField k ι a) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := MNSeries.of (CostGroup.ofFreeGroup a (FreeGroup.of i))⁻¹)
    (by rw [SeriesField.U, ← map_mul, mul_inv_cancel, map_one])

omit [DecidableEq ι] in
/-- The rows of `(I - X⁰) y`. -/
theorem one_sub_letterMat_mulVec (y : σ → SeriesField k ι a) (x : σ) :
    ((1 - R'.letterMat a) *ᵥ y) x = y x - ∑ y', ∑ i,
      (C (R'.trans (i, true) x y') * SeriesField.U a i * y y' +
        C (R'.trans (i, false) x y') * ((SeriesField.U a i)⁻¹ * y y')) := by
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  congr 1
  simp only [mulVec, dotProduct, letterMat, Finset.sum_mul, Fintype.sum_prod_type,
    Fintype.sum_bool]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show (of (wordElt a [(i, true)]) : SeriesField k ι a) = letterVal a (i, true) from rfl,
    show (of (wordElt a [(i, false)]) : SeriesField k ι a) = letterVal a (i, false) from rfl,
    letterVal_true, letterVal_false, ← C_mul_comm, ← C_mul_comm, add_mul, mul_assoc, mul_assoc]

/-- With the inverse letters solved, the equations of the `y_x` are `(I - X⁰) y`. -/
theorem mulVec_tightPencil_inl_of (z : σ ⊕ ι × σ → SeriesField k ι a)
    (hz : ∀ i y, z (.inr (i, y)) = (SeriesField.U a i)⁻¹ * z (.inl y)) (x : σ) :
    (Q *ᵥ z) (.inl x) = ((1 - R'.letterMat a) *ᵥ fun y => z (.inl y)) x := by
  rw [mulVec_tightPencil_inl, one_sub_letterMat_mulVec]
  simp only [hz]

/-- The solution of the system for the right side `v`: `y = T v`, `v_{i,y} = U_i⁻¹ y_y`. -/
noncomputable def tightSol (T : Matrix σ σ (SeriesField k ι a)) (v : σ → k) :
    σ ⊕ ι × σ → SeriesField k ι a :=
  Sum.elim (T *ᵥ constCol v) fun p => (SeriesField.U a p.1)⁻¹ * (T *ᵥ constCol v) p.2

/-- The system matrix is invertible. -/
theorem isUnit_tightPencil {T : Matrix σ σ (SeriesField k ι a)}
    (hT : T * (1 - R'.letterMat a) = 1) : IsUnit Q := by
  refine (isUnit_iff_mulVec_eq_zero _).2 fun z hz => ?_
  have hinr : ∀ i y, z (.inr (i, y)) = (SeriesField.U a i)⁻¹ * z (.inl y) := by
    intro i y
    have h := congrFun hz (.inr (i, y))
    rw [mulVec_tightPencil_inr, Pi.zero_apply, sub_eq_zero] at h
    rw [← h, ← mul_assoc, inv_mul_cancel₀ (U_ne_zero i), one_mul]
  have hy : (fun y => z (.inl y)) = 0 := by
    have h1 : (1 - R'.letterMat a) *ᵥ (fun y => z (.inl y)) = 0 := funext fun x => by
      rw [← mulVec_tightPencil_inl_of R' z hinr, hz]; rfl
    rw [← one_mulVec (fun y => z (.inl y)), ← hT, ← mulVec_mulVec, h1, mulVec_zero]
  funext c
  rcases c with y | ⟨i, y⟩
  · exact congrFun hy y
  · rw [hinr, congrFun hy y, Pi.zero_apply, mul_zero, Pi.zero_apply]

/-- The solution solves the system, and its output is `u T v`. -/
theorem tightPencil_solution {T : Matrix σ σ (SeriesField k ι a)}
    (hT : (1 - R'.letterMat a) * T = 1) (u v : σ → k) :
    Q *ᵥ tightSol T v = constCol (tightIn v) ∧
      ∑ c, algebraMap k _ (tightOut u c) * tightSol T v c =
        ∑ x, ∑ y, C (u x) * T x y * C (v y) := by
  have hinr : ∀ i y, tightSol T v (.inr (i, y)) =
      (SeriesField.U a i)⁻¹ * tightSol T v (.inl y) := fun _ _ => rfl
  refine ⟨funext fun c => ?_, ?_⟩
  · rcases c with x | ⟨i, y⟩
    · rw [mulVec_tightPencil_inl_of R' _ hinr]
      change ((1 - R'.letterMat a) *ᵥ (T *ᵥ constCol v)) x = _
      rw [mulVec_mulVec, hT, one_mulVec]
      rfl
    · rw [mulVec_tightPencil_inr, hinr, ← mul_assoc, mul_inv_cancel₀ (U_ne_zero i), one_mul,
        sub_self]
      simp [constCol, tightIn]
  · simp only [Fintype.sum_sum_type, tightOut, tightSol, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, mulVec, dotProduct,
      constCol, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc]
    rfl

end SkewFields
