module

public import SchubertCounting.SkewFields.AffineRank
public import SchubertCounting.SkewFields.Realization

/-! # Independence of the order

Whether a rational expression is defined, and whether it
vanishes, does not depend on the costs `a` that order the free group. Both are invertibility
conditions on the affine pencils of its systems (`SkewFields.RatExpr.exists_eval_iff_good`,
`SkewFields.RatExpr.eval_eq_zero_iff`), and the nullity of an affine pencil is given by the
order-free rank formula. Hence the identity on rational expressions gives ring isomorphisms
`ψ : rationalClosure k ι a ≃+* rationalClosure k ι b` (`SkewFields.orderChange`), fixing `k` and the
letters, and ranks of matrices over the rational closures do not depend on the order
(`SkewFields.rightNullity_map_orderChange`).
-/

@[expose] public section

namespace SkewFields

open Module MulOpposite Matrix

section RingEquiv

variable {E E' : Type*} [DivisionRing E] [DivisionRing E'] {m n : Type*} [Fintype n]

/-- A square matrix over a division ring is invertible exactly when its nullity is zero. -/
theorem isUnit_iff_rightNullity_eq_zero [DecidableEq n] (A : Matrix n n E) :
    IsUnit A ↔ rightNullity A = 0 := by
  rw [isUnit_iff_mulVec_eq_zero, rightNullity, Submodule.finrank_eq_zero, rightKer,
    LinearMap.ker_eq_bot']
  rfl

/-- The nullity does not decrease under an isomorphism of division rings. -/
theorem rightNullity_le_map_ringEquiv (σ : E ≃+* E') (A : Matrix m n E) :
    rightNullity A ≤ rightNullity (A.map σ) := by
  let b := Module.finBasis Eᵐᵒᵖ (rightKer A)
  have hmem : ∀ j, (fun y => σ ((b j : n → E) y)) ∈ rightKer (A.map σ) := fun j => by
    have h := (b j).2
    rw [mem_rightKer] at h ⊢
    ext x
    have := congrArg σ (congrFun h x)
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using this
  let v : Fin (finrank Eᵐᵒᵖ (rightKer A)) → rightKer (A.map σ) := fun j => ⟨_, hmem j⟩
  have hli : LinearIndependent E'ᵐᵒᵖ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hb := Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun i => op (σ.symm (unop (g i)))) (by
        ext y
        have := congrArg (fun z : rightKer (A.map σ) => σ.symm ((z : n → E') y)) hg
        simpa [v, smul_eq_mul_unop, map_sum, map_mul, Submodule.coe_sum] using this) j
    have : σ.symm (unop (g j)) = 0 := by simpa using hb
    simpa using congrArg (fun z => op (σ z)) this
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin] at this

/-- Ranks are preserved by an isomorphism of division rings. -/
theorem rightNullity_map_ringEquiv (σ : E ≃+* E') (A : Matrix m n E) :
    rightNullity (A.map σ) = rightNullity A := by
  refine le_antisymm ?_ (rightNullity_le_map_ringEquiv σ A)
  have := rightNullity_le_map_ringEquiv σ.symm (A.map σ)
  rwa [Matrix.map_map, show (σ.symm ∘ σ) = id from funext σ.symm_apply_apply,
    Matrix.map_id] at this

end RingEquiv

section Transfer

variable {k ι : Type*} [Field k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]

/-- Invertibility of a square affine pencil does not depend on the costs. -/
theorem isUnit_evalPencil_iff {n : Type*} [Fintype n] [DecidableEq n]
    (B : Option ι → Matrix n n k) (a b : ι → ℤ) :
    IsUnit (evalPencil B (SeriesField.U (k := k) a)) ↔
      IsUnit (evalPencil B (SeriesField.U (k := k) b)) := by
  rw [isUnit_iff_rightNullity_eq_zero, isUnit_iff_rightNullity_eq_zero]
  have h : (rightNullity (evalPencil B (SeriesField.U (k := k) a)) : ℤ) =
      rightNullity (evalPencil B (SeriesField.U (k := k) b)) :=
    (isGreatest_rightNullity_series B).unique (isGreatest_rightNullity_series B)
  rw [Nat.cast_inj.mp h]

/-- The invertibility conditions of an expression do not depend on the costs. -/
theorem good_iff (e : RatExpr k ι) (a b : ι → ℤ) :
    RatExpr.Good (SeriesField.U (k := k) a) e ↔ RatExpr.Good (SeriesField.U (k := k) b) e := by
  induction e with
  | const _ => exact Iff.rfl
  | letter _ => exact Iff.rfl
  | add f g ihf ihg => exact and_congr ihf ihg
  | mul f g ihf ihg => exact and_congr ihf ihg
  | inv f ih => exact and_congr ih (isUnit_evalPencil_iff (RatExpr.pen (RatExpr.inv f)) a b)

/-- Whether an expression is defined does not depend on the costs. -/
theorem exists_eval_iff (e : RatExpr k ι) (a b : ι → ℤ) :
    (∃ x, e.Eval (algebraMap k (SeriesField k ι a)) (SeriesField.U a) x) ↔
      ∃ y, e.Eval (algebraMap k (SeriesField k ι b)) (SeriesField.U b) y := by
  rw [RatExpr.exists_eval_iff_good, RatExpr.exists_eval_iff_good, good_iff e a b]

/-- Whether a defined expression vanishes does not depend on the costs. -/
theorem eval_eq_zero_iff_eval_eq_zero {e : RatExpr k ι} {a b : ι → ℤ} {x : SeriesField k ι a}
    {y : SeriesField k ι b} (hx : e.Eval (algebraMap k _) (SeriesField.U a) x)
    (hy : e.Eval (algebraMap k _) (SeriesField.U b) y) : x = 0 ↔ y = 0 := by
  rw [RatExpr.eval_eq_zero_iff _ hx, RatExpr.eval_eq_zero_iff _ hy]
  exact not_congr (isUnit_evalPencil_iff (RatExpr.pen (RatExpr.inv e)) a b)

/-- Identities between rational expressions do not depend on the costs. -/
theorem eval_eq_iff_eval_eq {e e' : RatExpr k ι} {a b : ι → ℤ} {x x' : SeriesField k ι a}
    {y y' : SeriesField k ι b} (hx : e.Eval (algebraMap k _) (SeriesField.U a) x)
    (hx' : e'.Eval (algebraMap k _) (SeriesField.U a) x')
    (hy : e.Eval (algebraMap k _) (SeriesField.U b) y)
    (hy' : e'.Eval (algebraMap k _) (SeriesField.U b) y') : x = x' ↔ y = y' := by
  have h := eval_eq_zero_iff_eval_eq_zero (hx.add ((RatExpr.Eval.const (-1)).mul hx'))
    (hy.add ((RatExpr.Eval.const (-1)).mul hy'))
  simp only [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

/-- The underlying map of the order change. -/
noncomputable def orderChangeFun (a b : ι → ℤ) (x : rationalClosure k ι a) :
    rationalClosure k ι b :=
  let he := (mem_rationalClosure_iff a x.1).mp x.2
  let hy := (exists_eval_iff he.choose a b).mp ⟨_, he.choose_spec⟩
  ⟨hy.choose, (mem_rationalClosure_iff b _).mpr ⟨he.choose, hy.choose_spec⟩⟩

/-- The order change evaluates every rational expression at costs `b` to the image of its value. -/
theorem eval_orderChangeFun {a b : ι → ℤ} {e : RatExpr k ι} {x : rationalClosure k ι a}
    (hx : e.Eval (algebraMap k _) (SeriesField.U a) (x : SeriesField k ι a)) :
    e.Eval (algebraMap k _) (SeriesField.U b) (orderChangeFun a b x : SeriesField k ι b) := by
  have h0 := ((mem_rationalClosure_iff a x.1).mp x.2).choose_spec
  have h1 := ((exists_eval_iff ((mem_rationalClosure_iff a x.1).mp x.2).choose a b).mp
    ⟨_, h0⟩).choose_spec
  obtain ⟨y, hy⟩ := (exists_eval_iff e a b).mp ⟨_, hx⟩
  have := (eval_eq_iff_eval_eq hx h0 hy h1).mp rfl
  rw [this] at hy
  exact hy

/-- The order-change isomorphism `ψ` between the rational closures at costs `a` and `b`: the
identity on rational expressions. -/
noncomputable def orderChange (a b : ι → ℤ) : rationalClosure k ι a ≃+* rationalClosure k ι b where
  toFun := orderChangeFun a b
  invFun := orderChangeFun b a
  left_inv x := by
    obtain ⟨e, he⟩ := (mem_rationalClosure_iff a x.1).mp x.2
    exact Subtype.ext (RatExpr.Eval.unique (eval_orderChangeFun (eval_orderChangeFun he)) he)
  right_inv y := by
    obtain ⟨e, he⟩ := (mem_rationalClosure_iff b y.1).mp y.2
    exact Subtype.ext (RatExpr.Eval.unique (eval_orderChangeFun (eval_orderChangeFun he)) he)
  map_mul' x y := by
    obtain ⟨e, he⟩ := (mem_rationalClosure_iff a x.1).mp x.2
    obtain ⟨e', he'⟩ := (mem_rationalClosure_iff a y.1).mp y.2
    exact Subtype.ext (RatExpr.Eval.unique (eval_orderChangeFun (x := x * y) (he.mul he'))
      ((eval_orderChangeFun he).mul (eval_orderChangeFun he')))
  map_add' x y := by
    obtain ⟨e, he⟩ := (mem_rationalClosure_iff a x.1).mp x.2
    obtain ⟨e', he'⟩ := (mem_rationalClosure_iff a y.1).mp y.2
    exact Subtype.ext (RatExpr.Eval.unique (eval_orderChangeFun (x := x + y) (he.add he'))
      ((eval_orderChangeFun he).add (eval_orderChangeFun he')))

/-- `ψ` is the identity on rational expressions. -/
theorem eval_orderChange {a b : ι → ℤ} {e : RatExpr k ι} {x : rationalClosure k ι a}
    (hx : e.Eval (algebraMap k _) (SeriesField.U a) (x : SeriesField k ι a)) :
    e.Eval (algebraMap k _) (SeriesField.U b) (orderChange a b x : SeriesField k ι b) :=
  eval_orderChangeFun hx

/-- Ranks of matrices over the rational closure do not depend on the order. -/
theorem rightNullity_map_orderChange {m n : Type*} [Fintype n] (a b : ι → ℤ)
    (A : Matrix m n (rationalClosure k ι a)) :
    rightNullity (A.map (orderChange a b)) = rightNullity A :=
  rightNullity_map_ringEquiv _ A

end Transfer

end SkewFields
