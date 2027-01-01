module

public import SchubertCounting.Paper.CountingRankParamDomain

/-!
# The domain of a matrix evaluation (for evaluation at generic matrices)

For matrices `W_i ∈ Mat_ℓ(K)` over a field `K ⊇ k`, the elements of `𝔻` given by some rational
expression defined at the `W_i` form a subring `Counting.domSub k W` of `𝔻`. By the identity
assertion of the common domain (`rationalIdentity`) the value at the `W_i` does not depend on the
expression, and evaluation is a ring homomorphism `Counting.domHom k W : domSub k W → Mat_ℓ(K)`
(`Counting.domHom_eq`). This is the common domain on which the identity assertion applies to
each coefficient calculation in the proof of evaluation at generic matrices.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable (k : Type) [Field k] {r : ℕ} {K : Type} [Field K] [Algebra k K] {ℓ : ℕ}
  (W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K)

variable {k} in
/-- A constant evaluates in `𝔻` to its image. -/
theorem eval_const_skewD (c : k) :
    (RatExpr.const c : RatExpr k (Fin r)).Eval (constD k r) (letterD k r) (constD k r c) :=
  .const c

variable {k} in
/-- A constant evaluates at matrices to the scalar matrix. -/
theorem eval_const_mat (c : k) :
    (RatExpr.const c : RatExpr k (Fin r)).Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) K)) W
      (algebraMap k _ c) :=
  .const c

/-- The elements of `𝔻` with an expression defined at the matrices `W_i`. -/
def domSub : Subring (SkewD k r) where
  carrier := {x | ∃ e : RatExpr k (Fin r), e.Eval (constD k r) (letterD k r) x ∧
    ∃ y, e.Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) K)) W y}
  one_mem' := ⟨.const 1, by simpa using eval_const_skewD (r := r) (1 : k), _, .const 1⟩
  zero_mem' := ⟨.const 0, by simpa using eval_const_skewD (r := r) (0 : k), _, .const 0⟩
  add_mem' := by
    rintro x x' ⟨e, he, y, hy⟩ ⟨e', he', y', hy'⟩
    exact ⟨.add e e', .add he he', _, .add hy hy'⟩
  mul_mem' := by
    rintro x x' ⟨e, he, y, hy⟩ ⟨e', he', y', hy'⟩
    exact ⟨.mul e e', .mul he he', _, .mul hy hy'⟩
  neg_mem' := by
    rintro x ⟨e, he, y, hy⟩
    refine ⟨.mul (.const (-1)) e, ?_, _, .mul (.const (-1)) hy⟩
    have := RatExpr.Eval.mul (RatExpr.Eval.const (c := constD k r) (X := letterD k r) (-1)) he
    simpa using this

variable {k W}

/-- The value at `W` of an element of the domain. -/
noncomputable def domVal (x : domSub k W) : Matrix (Fin ℓ) (Fin ℓ) K :=
  Classical.choose (Classical.choose_spec x.2).2

/-- The value at `W` is the value of any expression defined there (`rationalIdentity`). -/
theorem domVal_eq (x : domSub k W) {e : RatExpr k (Fin r)}
    (he : e.Eval (constD k r) (letterD k r) (x : SkewD k r)) {y : Matrix (Fin ℓ) (Fin ℓ) K}
    (hy : e.Eval (algebraMap k _) W y) : domVal x = y := by
  have h1 := Classical.choose_spec x.2
  have h2 := Classical.choose_spec h1.2
  exact rationalIdentity k r _ _ _ h1.1 he K ℓ W _ _ h2 hy

variable (k W)

/-- **Evaluation at the matrices `W_i`**, a ring homomorphism on its domain. -/
noncomputable def domHom : domSub k W →+* Matrix (Fin ℓ) (Fin ℓ) K where
  toFun := domVal
  map_one' := by
    have h1 := eval_const_skewD (r := r) (1 : k)
    have h2 := eval_const_mat W (1 : k)
    rw [map_one] at h1 h2
    exact domVal_eq 1 h1 h2
  map_zero' := by
    have h1 := eval_const_skewD (r := r) (0 : k)
    have h2 := eval_const_mat W (0 : k)
    rw [map_zero] at h1 h2
    exact domVal_eq 0 h1 h2
  map_add' x x' := by
    obtain ⟨e, he, y, hy⟩ := x.2
    obtain ⟨e', he', y', hy'⟩ := x'.2
    rw [domVal_eq (x + x') (.add he he') (.add hy hy'), domVal_eq x he hy, domVal_eq x' he' hy']
  map_mul' x x' := by
    obtain ⟨e, he, y, hy⟩ := x.2
    obtain ⟨e', he', y', hy'⟩ := x'.2
    rw [domVal_eq (x * x') (.mul he he') (.mul hy hy'), domVal_eq x he hy, domVal_eq x' he' hy']

variable {k W}

/-- An element with an expression defined at `W` lies in the domain. -/
theorem mem_domSub {x : SkewD k r} {e : RatExpr k (Fin r)}
    (he : e.Eval (constD k r) (letterD k r) x)
    {y : Matrix (Fin ℓ) (Fin ℓ) K} (hy : e.Eval (algebraMap k _) W y) : x ∈ domSub k W :=
  ⟨e, he, y, hy⟩

/-- The evaluation is the value of any expression defined at `W`. -/
theorem domHom_eq {x : SkewD k r} {e : RatExpr k (Fin r)}
    (he : e.Eval (constD k r) (letterD k r) x) {y : Matrix (Fin ℓ) (Fin ℓ) K}
    (hy : e.Eval (algebraMap k _) W y) : domHom k W ⟨x, mem_domSub he hy⟩ = y :=
  domVal_eq _ he hy

/-- Constants lie in the domain. -/
theorem constD_mem_domSub (c : k) : constD k r c ∈ domSub k W :=
  mem_domSub (.const c) (.const c)

/-- Constants evaluate to scalar matrices. -/
theorem domHom_constD (c : k) :
    domHom k W ⟨constD k r c, constD_mem_domSub c⟩ = algebraMap k _ c :=
  domHom_eq (.const c) (.const c)

/-- Letters lie in the domain. -/
theorem letterD_mem_domSub (i : Fin r) : letterD k r i ∈ domSub k W :=
  mem_domSub (.letter i) (.letter i)

/-- The letter `U_i` evaluates to `W_i`. -/
theorem domHom_letterD (i : Fin r) : domHom k W ⟨letterD k r i, letterD_mem_domSub i⟩ = W i :=
  domHom_eq (.letter i) (.letter i)

end Counting
