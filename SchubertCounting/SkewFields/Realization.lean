module

public import SchubertCounting.SkewFields.Systems

/-! # Realization of rational expressions by systems

If a rational expression evaluates to `x` in a division `k`-algebra, its system is invertible and
its solution has output `x` (`SkewFields.RatExpr.Eval.realizes`), by induction on the expression.
Conversely an expression is defined exactly when the bordered systems of all its inverses are
invertible (`SkewFields.RatExpr.exists_eval_iff_good`), and a
defined expression vanishes exactly when its bordered system is singular
(`SkewFields.RatExpr.eval_eq_zero_iff`): the Schur complement of the bordered square is the output.
-/

@[expose] public section

namespace SkewFields

open Matrix MulOpposite

namespace RatExpr

variable {k ι : Type*} [Field k] [DecidableEq ι] {E : Type*} [DivisionRing E] [Algebra k E]
  [Fintype ι] (X : ι → E)

omit [DecidableEq ι] [Fintype ι] in
/-- The defining square of a constant or a letter with value `t`. -/
abbrev leafMat (t : E) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) E :=
  fromBlocks (1 : Matrix Unit Unit E) (of fun _ _ => -t) 0 (1 : Matrix Unit Unit E)

/-- The system of a constant `c` is the defining square with value `c`. -/
theorem sysMat_const (c : k) : sysMat (ι := ι) X (const c) = leafMat (algebraMap k E c) := by
  ext (u | u) (v | v) <;> simp [sysMat, pen, evalPencil]

/-- The system of a letter is the defining square with value `Xᵢ`. -/
theorem sysMat_letter (i : ι) :
    sysMat X (letter (k := k) i) = leafMat (X i) := by
  have h : ∀ (x : ι) (M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) k) a b,
      (if x = i then M else 0) a b = if x = i then M a b else 0 := by
    intros; split_ifs <;> rfl
  ext (u | u) (v | v) <;>
    simp [sysMat, pen, evalPencil, h, apply_ite (algebraMap k E), ite_mul, Finset.sum_ite_eq']

/-- The system of a sum is block diagonal. -/
theorem sysMat_add (f g : RatExpr k ι) :
    sysMat X (add f g) = fromBlocks (sysMat X f) 0 0 (sysMat X g) := by
  rw [sysMat, pen, evalPencil_fromBlocks, evalPencil_zero, evalPencil_zero]
  rfl

/-- The system of a product couples the two systems through the rank-one block `-(col f)(row g)`. -/
theorem sysMat_mul (f g : RatExpr k ι) :
    sysMat X (mul f g) = fromBlocks (sysMat X f)
      ((-vecMulVec (colV f) (rowV g)).map (algebraMap k E)) 0 (sysMat X g) := by
  rw [sysMat, pen, evalPencil_fromBlocks, evalPencil_const, evalPencil_zero]
  rfl

/-- The system of an inverse borders the system of the expression. -/
theorem sysMat_inv (f : RatExpr k ι) :
    sysMat X (inv f) = fromBlocks (sysMat X f) ((of fun x _ => colV f x).map (algebraMap k E))
      ((of fun _ y => rowV f y).map (algebraMap k E)) 0 := by
  rw [sysMat, pen, evalPencil_fromBlocks, evalPencil_const, evalPencil_const, evalPencil_zero]
  rfl

omit [DecidableEq ι] [Fintype ι] in
/-- The two-unknown system copying `t` into the output. -/
theorem realizes_leaf (t : E) :
    IsUnit (leafMat t) ∧
      ∃ z, leafMat t *ᵥ z =
        constCol (Sum.elim (0 : Unit → k) 1) ∧
        ∑ y, algebraMap k E (Sum.elim (1 : Unit → k) 0 y) * z y = t := by
  refine ⟨(isUnit_iff_mulVec_eq_zero _).mpr fun w hw => ?_, Sum.elim (fun _ => t) (fun _ => 1),
    ?_, ?_⟩
  · have h1 := congrFun hw (Sum.inl ())
    have h2 := congrFun hw (Sum.inr ())
    simp [Matrix.mulVec, dotProduct] at h1 h2
    ext (u | u) <;> cases u <;> simp_all
  · ext (u | u) <;> simp [Matrix.mulVec, dotProduct, constCol]
  · simp [Fintype.sum_sum_type]

/-- A column `w` with a zero image under a block matrix: its two parts. -/
theorem mulVec_sumElim_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m E} {B : Matrix m n E} {C : Matrix n m E} {D : Matrix n n E}
    {w : m ⊕ n → E} (hw : fromBlocks A B C D *ᵥ w = 0) :
    A *ᵥ (w ∘ Sum.inl) + B *ᵥ (w ∘ Sum.inr) = 0 ∧
      C *ᵥ (w ∘ Sum.inl) + D *ᵥ (w ∘ Sum.inr) = 0 := by
  rw [fromBlocks_mulVec] at hw
  exact ⟨funext fun t => congrFun hw (Sum.inl t), funext fun t => congrFun hw (Sum.inr t)⟩

/-- A column on a sum of two index types vanishes when both parts vanish. -/
theorem eq_zero_of_parts {m n : Type*} {w : m ⊕ n → E} (h1 : w ∘ Sum.inl = 0)
    (h2 : w ∘ Sum.inr = 0) : w = 0 := by
  ext (t | t)
  · exact congrFun h1 t
  · exact congrFun h2 t

omit [DecidableEq ι] [Fintype ι] in
/-- The output of the negated, right-scaled solution is the negated, right-scaled output. -/
theorem output_neg_mul (e : RatExpr k ι) (z : e.Idx → E) (t : E) :
    output e (-fun r => z r * t) = -(output e z * t) := by
  simp [output, Finset.sum_mul, mul_assoc, Finset.sum_neg_distrib]

omit [DecidableEq ι] [Fintype ι] in
/-- The output commutes with right multiplication of the solution by a scalar. -/
theorem output_mul (e : RatExpr k ι) (z : e.Idx → E) (t : E) :
    output e (fun r => z r * t) = output e z * t := by
  simp [output, Finset.sum_mul, mul_assoc]

/-- The bordered system of an inverse realizes the inverse of the output. -/
theorem realizes_inv {f : RatExpr k ι} {x y : E} (hf : Realizes X f x) (hxy : x * y = 1)
    (hyx : y * x = 1) : Realizes X (inv f) y := by
  obtain ⟨uf, zf, hzf, hof⟩ := hf
  rw [isUnit_iff_mulVec_eq_zero] at uf
  refine ⟨(isUnit_iff_mulVec_eq_zero _).mpr fun w hw => ?_,
    Sum.elim (fun t => zf t * y) (fun _ => -y), ?_, ?_⟩
  · rw [sysMat_inv] at hw
    obtain ⟨h1, h2⟩ := mulVec_sumElim_eq_zero hw
    simp only [zero_mulVec, add_zero] at h2
    set t := w (Sum.inr ())
    have hcol : (of fun x _ => colV f x).map (algebraMap k E) *ᵥ (w ∘ Sum.inr) =
        fun r => constCol (colV f) r * t := by
      ext r; simp [Matrix.mulVec, dotProduct, constCol, t]
    have hrow : (of fun (_ : Unit) y => rowV f y).map (algebraMap k E) *ᵥ (w ∘ Sum.inl) =
        fun _ => output f (w ∘ Sum.inl) := by
      ext; simp [Matrix.mulVec, dotProduct, output]
    rw [hcol] at h1
    rw [hrow] at h2
    have hk : sysMat X f *ᵥ ((w ∘ Sum.inl) + fun r => zf r * t) = 0 := by
      rw [mulVec_add, mulVec_mul_right, hzf]; exact h1
    have hw1 : w ∘ Sum.inl = -fun r => zf r * t := eq_neg_of_add_eq_zero_left (uf _ hk)
    have hout : output f (w ∘ Sum.inl) = 0 := congrFun h2 ()
    rw [hw1, output_neg_mul, hof, neg_eq_zero] at hout
    have ht : t = 0 := by rw [← one_mul t, ← hyx, mul_assoc, hout, mul_zero]
    refine eq_zero_of_parts ?_ (funext fun u => ?_)
    · rw [hw1, ht]; ext r; simp
    · cases u; exact ht
  · rw [sysMat_inv, fromBlocks_mulVec]
    ext (r | r)
    · simp [Matrix.mulVec, dotProduct, constCol, colV, mulVec_mul_right]
      rw [show (∑ x, sysMat X f r x * zf x) = (sysMat X f *ᵥ zf) r from rfl, hzf, constCol,
        add_neg_cancel]
    · simp [Matrix.mulVec, dotProduct, constCol, colV]
      rw [← hxy, ← hof, ← output_mul]
      rfl
  · simp [output, rowV, Fintype.sum_sum_type]

/-- An expression that evaluates to `x` is realized by its system with output `x`. -/
theorem Eval.realizes {e : RatExpr k ι} {x : E} (h : Eval (algebraMap k E) X e x) :
    Realizes X e x := by
  induction h with
  | const c => rw [Realizes, sysMat_const]; exact realizes_leaf _
  | letter i => rw [Realizes, sysMat_letter]; exact realizes_leaf _
  | @add f g x y _ _ ihf ihg =>
    obtain ⟨uf, zf, hzf, hof⟩ := ihf
    obtain ⟨ug, zg, hzg, hog⟩ := ihg
    rw [isUnit_iff_mulVec_eq_zero] at uf ug
    refine ⟨(isUnit_iff_mulVec_eq_zero _).mpr fun w hw => ?_, Sum.elim zf zg, ?_, ?_⟩
    · rw [sysMat_add] at hw
      obtain ⟨h1, h2⟩ := mulVec_sumElim_eq_zero hw
      simp only [zero_mulVec, add_zero, zero_add] at h1 h2
      exact eq_zero_of_parts (uf _ h1) (ug _ h2)
    · rw [sysMat_add, fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, hzf, hzg]
      exact (constCol_sumElim _ _).symm
    · rw [← hof, ← hog]
      simp only [output, rowV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  | @mul f g x y _ _ ihf ihg =>
    obtain ⟨uf, zf, hzf, hof⟩ := ihf
    obtain ⟨ug, zg, hzg, hog⟩ := ihg
    rw [isUnit_iff_mulVec_eq_zero] at uf ug
    refine ⟨(isUnit_iff_mulVec_eq_zero _).mpr fun w hw => ?_,
      Sum.elim (fun t => zf t * y) zg, ?_, ?_⟩
    · rw [sysMat_mul] at hw
      obtain ⟨h1, h2⟩ := mulVec_sumElim_eq_zero hw
      simp only [zero_mulVec, zero_add] at h2
      have h2' := ug _ h2
      rw [h2', mulVec_zero, add_zero] at h1
      exact eq_zero_of_parts (uf _ h1) h2'
    · rw [sysMat_mul, fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, hzg]
      rw [show (RatExpr.mul f g).colV = Sum.elim (0 : f.Idx → k) (colV g) from rfl,
        constCol_sumElim,
        mulVec_mul_right, hzf, ← hog]
      congr 1
      ext t
      simp [Matrix.mulVec, dotProduct, vecMulVec, constCol, output, Finset.mul_sum, mul_assoc]
    · rw [← hof, ← output_mul f zf y, ← hog]
      simp [output, rowV, Fintype.sum_sum_type]
  | @inv f x y _ hxy hyx ihf => exact realizes_inv X ihf hxy hyx

/-- The bordered square of an expression with output `x` is invertible exactly when `x ≠ 0`. -/
theorem isUnit_sysMat_inv_iff {f : RatExpr k ι} {x : E} (hf : Realizes X f x) :
    IsUnit (sysMat X (inv f)) ↔ x ≠ 0 := by
  refine ⟨fun hu hx => ?_, fun hx =>
    (realizes_inv X hf (mul_inv_cancel₀ hx) (inv_mul_cancel₀ hx)).1⟩
  obtain ⟨_, zf, hzf, hof⟩ := hf
  rw [isUnit_iff_mulVec_eq_zero] at hu
  have hw := hu (Sum.elim zf fun _ => -1) (by
    rw [sysMat_inv, fromBlocks_mulVec]
    ext (r | r)
    · simp [Matrix.mulVec, dotProduct]
      rw [show (∑ x, sysMat X f r x * zf x) = (sysMat X f *ᵥ zf) r from rfl, hzf, constCol,
        add_neg_cancel]
    · simp [Matrix.mulVec, dotProduct]
      rw [← hx, ← hof]
      rfl)
  have := congrFun hw (Sum.inr ())
  simp at this

/-- The invertibility conditions of an expression: the bordered system of every inverse in it is
invertible. -/
def Good : RatExpr k ι → Prop
  | const _ => True
  | letter _ => True
  | add f g => Good f ∧ Good g
  | mul f g => Good f ∧ Good g
  | inv f => Good f ∧ IsUnit (sysMat X (inv f))

/-- An expression is defined exactly when the bordered systems of all its inverses are
invertible. -/
theorem exists_eval_iff_good (e : RatExpr k ι) :
    (∃ x, Eval (algebraMap k E) X e x) ↔ Good X e := by
  induction e with
  | const c => exact ⟨fun _ => trivial, fun _ => ⟨_, Eval.const c⟩⟩
  | letter i => exact ⟨fun _ => trivial, fun _ => ⟨_, Eval.letter i⟩⟩
  | add f g ihf ihg =>
    constructor
    · rintro ⟨_, h⟩
      cases h with
      | add hf hg => exact ⟨ihf.mp ⟨_, hf⟩, ihg.mp ⟨_, hg⟩⟩
    · rintro ⟨hf, hg⟩
      obtain ⟨x, hx⟩ := ihf.mpr hf
      obtain ⟨y, hy⟩ := ihg.mpr hg
      exact ⟨_, Eval.add hx hy⟩
  | mul f g ihf ihg =>
    constructor
    · rintro ⟨_, h⟩
      cases h with
      | mul hf hg => exact ⟨ihf.mp ⟨_, hf⟩, ihg.mp ⟨_, hg⟩⟩
    · rintro ⟨hf, hg⟩
      obtain ⟨x, hx⟩ := ihf.mpr hf
      obtain ⟨y, hy⟩ := ihg.mpr hg
      exact ⟨_, Eval.mul hx hy⟩
  | inv f ih =>
    constructor
    · rintro ⟨_, h⟩
      cases h with
      | inv hf hxy hyx =>
        exact ⟨ih.mp ⟨_, hf⟩, (realizes_inv X (Eval.realizes X hf) hxy hyx).1⟩
    · rintro ⟨hg, hu⟩
      obtain ⟨x, hx⟩ := ih.mpr hg
      have hx0 := (isUnit_sysMat_inv_iff X (Eval.realizes X hx)).mp hu
      exact ⟨_, Eval.inv hx (mul_inv_cancel₀ hx0) (inv_mul_cancel₀ hx0)⟩

/-- A defined expression vanishes exactly when its bordered system is singular. -/
theorem eval_eq_zero_iff {e : RatExpr k ι} {x : E} (h : Eval (algebraMap k E) X e x) :
    x = 0 ↔ ¬IsUnit (sysMat X (inv e)) := by
  rw [isUnit_sysMat_inv_iff X (Eval.realizes X h), not_not]

end RatExpr

end SkewFields
