module

public import SchubertCounting.Paper.CountingRankEvalRank

/-!
# Systems of rational expressions in rings with the kernel criterion

The identity assertion of the common domain evaluates the defining affine systems of rational
expressions over the free skew field at matrices. Here the systems of `SkewFields.RatExpr` (unknowns
`e.Idx`, pencil `e.pen`, input column `e.colV`, output row `e.rowV`) are evaluated in any
`k`-algebra `R` in which a square matrix with zero kernel on columns is a unit (`KerCrit R`;
`Mat_ℓ(K)` is such a ring). If an expression evaluates to `x` in `R` (all indicated inverses exist),
its system is invertible and its solution has output `x` (`Counting.evalR_realizesR`), exactly as
over a division ring. The bordered square of an inverse is the square of `inv f`; if it is
invertible, the output of `f` is a unit (`Counting.isUnit_of_realizesR_inv`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

/-- **The kernel criterion** for a ring `R`: a square matrix over `R` that kills no nonzero
column is a unit. -/
def KerCrit (R : Type*) [Ring R] : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n R),
    (∀ w : n → R, A *ᵥ w = 0 → w = 0) → IsUnit A

/-- A unit kills no nonzero column, in any ring. -/
theorem eq_zero_of_isUnit_mulVec {R : Type*} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsUnit A) {w : n → R} (hw : A *ᵥ w = 0) : w = 0 := by
  obtain ⟨u, rfl⟩ := hA
  rw [← one_mulVec w, ← u.inv_mul, ← mulVec_mulVec, hw, mulVec_zero]

variable {k ι R : Type*} [Field k] [Ring R] [Algebra k R]

section Blocks

variable [Fintype ι] {l m n o : Type*}

omit [Fintype ι] in
/-- A constant column in `R`. -/
def constColR (v : n → k) : n → R := fun y => algebraMap k R (v y)

/-- A pencil with block coefficients evaluates blockwise. -/
theorem evalPencilR_fromBlocks (A : Option ι → Matrix n l k) (B : Option ι → Matrix n m k)
    (C : Option ι → Matrix o l k) (D : Option ι → Matrix o m k) (X : ι → R) :
    evalPencilR (fun j => fromBlocks (A j) (B j) (C j) (D j)) X =
      fromBlocks (evalPencilR A X) (evalPencilR B X) (evalPencilR C X) (evalPencilR D X) := by
  ext (x | x) (y | y) <;> simp [evalPencilR]

/-- A constant pencil evaluates to its image. -/
theorem evalPencilR_const (C : Matrix m n k) (X : ι → R) :
    evalPencilR (fun j => if j = none then C else 0) X = C.map (algebraMap k R) := by
  ext x y
  simp [evalPencilR]

/-- The zero pencil evaluates to zero. -/
theorem evalPencilR_zero (X : ι → R) :
    evalPencilR (fun _ => (0 : Matrix m n k)) X = 0 := by
  ext x y
  simp [evalPencilR]

omit [Fintype ι] in
/-- Constant columns of a disjoint union are formed blockwise. -/
theorem constColR_sumElim (v : m → k) (w : n → k) :
    (constColR (Sum.elim v w) : m ⊕ n → R) = Sum.elim (constColR v) (constColR w) := by
  ext (x | x) <;> rfl

omit [Fintype ι] in
/-- Right multiplication of a column by a scalar of `R` commutes with a matrix. -/
theorem mulVec_mul_rightR [Fintype n] (A : Matrix m n R) (z : n → R) (y : R) :
    A *ᵥ (fun t => z t * y) = fun x => (A *ᵥ z) x * y := by
  ext x
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

end Blocks

variable [DecidableEq ι] [Fintype ι] (X : ι → R)

/-- The defining pencil of the system of `e`, evaluated at the letters `X` in `R`. -/
def sysMatR (e : RatExpr k ι) : Matrix e.Idx e.Idx R := evalPencilR (RatExpr.pen e) X

omit [DecidableEq ι] [Fintype ι] in
/-- The output of a solution `z`. -/
def outputR (e : RatExpr k ι) (z : e.Idx → R) : R := ∑ y, algebraMap k R (RatExpr.rowV e y) * z y

/-- `e` is realized in `R` with value `x`: its system is invertible and its solution has output
`x`. -/
def RealizesR (e : RatExpr k ι) (x : R) : Prop :=
  IsUnit (sysMatR X e) ∧ ∃ z, sysMatR X e *ᵥ z = constColR (RatExpr.colV e) ∧ outputR e z = x

omit [DecidableEq ι] [Fintype ι] in
/-- The defining square of a constant or a letter with value `t`. -/
abbrev leafMatR (t : R) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R :=
  fromBlocks (1 : Matrix Unit Unit R) (of fun _ _ => -t) 0 (1 : Matrix Unit Unit R)

/-- The defining square of a constant. -/
theorem sysMatR_const (c : k) :
    sysMatR (ι := ι) X (.const c) = leafMatR (algebraMap k R c) := by
  ext (u | u) (v | v) <;> simp [sysMatR, RatExpr.pen, evalPencilR]

/-- The defining square of a letter. -/
theorem sysMatR_letter (i : ι) : sysMatR X (.letter (k := k) i) = leafMatR (X i) := by
  have h : ∀ (x : ι) (M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) k) a b,
      (if x = i then M else 0) a b = if x = i then M a b else 0 := by
    intros; split_ifs <;> rfl
  ext (u | u) (v | v) <;>
    simp [sysMatR, RatExpr.pen, evalPencilR, h, apply_ite (algebraMap k R), ite_mul,
      Finset.sum_ite_eq']

/-- The defining square of a sum is block diagonal. -/
theorem sysMatR_add (f g : RatExpr k ι) :
    sysMatR X (.add f g) = fromBlocks (sysMatR X f) 0 0 (sysMatR X g) := by
  rw [sysMatR, RatExpr.pen, evalPencilR_fromBlocks, evalPencilR_zero, evalPencilR_zero]
  rfl

/-- The defining square of a product is block upper triangular. -/
theorem sysMatR_mul (f g : RatExpr k ι) :
    sysMatR X (.mul f g) = fromBlocks (sysMatR X f)
      ((-vecMulVec (RatExpr.colV f) (RatExpr.rowV g)).map (algebraMap k R)) 0 (sysMatR X g) := by
  rw [sysMatR, RatExpr.pen, evalPencilR_fromBlocks, evalPencilR_const, evalPencilR_zero]
  rfl

/-- The defining square of an inverse is the bordered square of the system. -/
theorem sysMatR_inv (f : RatExpr k ι) :
    sysMatR X (.inv f) = fromBlocks (sysMatR X f)
      ((of fun x _ => RatExpr.colV f x).map (algebraMap k R))
      ((of fun _ y => RatExpr.rowV f y).map (algebraMap k R)) 0 := by
  rw [sysMatR, RatExpr.pen, evalPencilR_fromBlocks, evalPencilR_const, evalPencilR_const,
    evalPencilR_zero]
  rfl

omit [DecidableEq ι] [Fintype ι] in
/-- A kernel column of a block matrix gives the two block equations. -/
theorem mulVec_sumElim_eq_zeroR {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R}
    {w : m ⊕ n → R} (hw : fromBlocks A B C D *ᵥ w = 0) :
    A *ᵥ (w ∘ Sum.inl) + B *ᵥ (w ∘ Sum.inr) = 0 ∧
      C *ᵥ (w ∘ Sum.inl) + D *ᵥ (w ∘ Sum.inr) = 0 := by
  rw [fromBlocks_mulVec] at hw
  exact ⟨funext fun t => congrFun hw (Sum.inl t), funext fun t => congrFun hw (Sum.inr t)⟩

omit [DecidableEq ι] [Fintype ι] in
/-- A column on a disjoint union vanishes when both parts vanish. -/
theorem eq_zero_of_partsR {m n : Type*} {w : m ⊕ n → R} (h1 : w ∘ Sum.inl = 0)
    (h2 : w ∘ Sum.inr = 0) : w = 0 := by
  ext (t | t)
  · exact congrFun h1 t
  · exact congrFun h2 t

omit [DecidableEq ι] [Fintype ι] in
/-- The output is right linear in the solution. -/
theorem outputR_mul (e : RatExpr k ι) (z : e.Idx → R) (t : R) :
    outputR e (fun r => z r * t) = outputR e z * t := by
  simp [outputR, Finset.sum_mul, mul_assoc]

omit [DecidableEq ι] [Fintype ι] in
/-- The system copying `t` into the output. -/
theorem realizesR_leaf (t : R) :
    IsUnit (leafMatR t) ∧ ∃ z, leafMatR t *ᵥ z = constColR (Sum.elim (0 : Unit → k) 1) ∧
      ∑ y, algebraMap k R (Sum.elim (1 : Unit → k) 0 y) * z y = t := by
  refine ⟨⟨⟨leafMatR t, leafMatR (-t), ?_, ?_⟩, rfl⟩, Sum.elim (fun _ => t) (fun _ => 1), ?_, ?_⟩
  · ext (u | u) (v | v) <;> simp [fromBlocks_multiply]
  · ext (u | u) (v | v) <;> simp [fromBlocks_multiply]
  · ext (u | u) <;> simp [Matrix.mulVec, dotProduct, constColR]
  · simp [Fintype.sum_sum_type]

variable {X}

/-- The bordered system `(Q, -B; C, 0)` of an inverse realizes the inverse of the output. -/
theorem realizesR_inv (hK : KerCrit R) {f : RatExpr k ι} {x y : R} (hf : RealizesR X f x)
    (hxy : x * y = 1) (hyx : y * x = 1) : RealizesR X (.inv f) y := by
  obtain ⟨uf, zf, hzf, hof⟩ := hf
  refine ⟨hK _ _ fun w hw => ?_, Sum.elim (fun t => zf t * y) (fun _ => -y), ?_, ?_⟩
  · rw [sysMatR_inv] at hw
    obtain ⟨h1, h2⟩ := mulVec_sumElim_eq_zeroR hw
    simp only [zero_mulVec, add_zero] at h2
    set t := w (Sum.inr ())
    have hcol : (of fun x _ => RatExpr.colV f x).map (algebraMap k R) *ᵥ (w ∘ Sum.inr) =
        fun r => constColR (RatExpr.colV f) r * t := by
      ext r; simp [Matrix.mulVec, dotProduct, constColR, t]
    have hrow : (of fun (_ : Unit) y => RatExpr.rowV f y).map (algebraMap k R) *ᵥ
        (w ∘ Sum.inl) = fun _ => outputR f (w ∘ Sum.inl) := by
      ext; simp [Matrix.mulVec, dotProduct, outputR]
    rw [hcol] at h1
    rw [hrow] at h2
    have hk : sysMatR X f *ᵥ ((w ∘ Sum.inl) + fun r => zf r * t) = 0 := by
      rw [mulVec_add, mulVec_mul_rightR, hzf]; exact h1
    have hw1 : w ∘ Sum.inl = -fun r => zf r * t :=
      eq_neg_of_add_eq_zero_left (eq_zero_of_isUnit_mulVec uf hk)
    have hout : outputR f (w ∘ Sum.inl) = 0 := congrFun h2 ()
    have hneg : outputR f (-fun r => zf r * t) = -(outputR f zf * t) := by
      simp [outputR, Finset.sum_mul, mul_assoc, Finset.sum_neg_distrib]
    rw [hw1, hneg, hof, neg_eq_zero] at hout
    have ht : t = 0 := by rw [← one_mul t, ← hyx, mul_assoc, hout, mul_zero]
    refine eq_zero_of_partsR ?_ (funext fun u => ?_)
    · rw [hw1, ht]; ext r; simp
    · cases u; exact ht
  · rw [sysMatR_inv, fromBlocks_mulVec]
    ext (r | r)
    · simp [Matrix.mulVec, dotProduct, constColR, RatExpr.colV, mulVec_mul_rightR]
      rw [show (∑ x, sysMatR X f r x * zf x) = (sysMatR X f *ᵥ zf) r from rfl, hzf, constColR,
        add_neg_cancel]
    · simp [Matrix.mulVec, dotProduct, constColR, RatExpr.colV]
      rw [← hxy, ← hof, ← outputR_mul]
      rfl
  · simp [outputR, RatExpr.rowV, Fintype.sum_sum_type]

/-- An expression that evaluates to `x` in `R` is realized by its system with output `x`. -/
theorem evalR_realizesR (hK : KerCrit R) {e : RatExpr k ι} {x : R}
    (h : RatExpr.Eval (algebraMap k R) X e x) : RealizesR X e x := by
  induction h with
  | const c => rw [RealizesR, sysMatR_const]; exact realizesR_leaf _
  | letter i => rw [RealizesR, sysMatR_letter]; exact realizesR_leaf _
  | @add f g x y _ _ ihf ihg =>
    obtain ⟨uf, zf, hzf, hof⟩ := ihf
    obtain ⟨ug, zg, hzg, hog⟩ := ihg
    refine ⟨hK _ _ fun w hw => ?_, Sum.elim zf zg, ?_, ?_⟩
    · rw [sysMatR_add] at hw
      obtain ⟨h1, h2⟩ := mulVec_sumElim_eq_zeroR hw
      simp only [zero_mulVec, add_zero, zero_add] at h1 h2
      exact eq_zero_of_partsR (eq_zero_of_isUnit_mulVec uf h1) (eq_zero_of_isUnit_mulVec ug h2)
    · rw [sysMatR_add, fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, hzf, hzg]
      exact (constColR_sumElim _ _).symm
    · rw [← hof, ← hog]
      simp only [outputR, RatExpr.rowV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  | @mul f g x y _ _ ihf ihg =>
    obtain ⟨uf, zf, hzf, hof⟩ := ihf
    obtain ⟨ug, zg, hzg, hog⟩ := ihg
    refine ⟨hK _ _ fun w hw => ?_, Sum.elim (fun t => zf t * y) zg, ?_, ?_⟩
    · rw [sysMatR_mul] at hw
      obtain ⟨h1, h2⟩ := mulVec_sumElim_eq_zeroR hw
      simp only [zero_mulVec, zero_add] at h2
      have h2' := eq_zero_of_isUnit_mulVec ug h2
      rw [h2', mulVec_zero, add_zero] at h1
      exact eq_zero_of_partsR (eq_zero_of_isUnit_mulVec uf h1) h2'
    · rw [sysMatR_mul, fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, hzg]
      rw [show (RatExpr.mul f g).colV = Sum.elim (0 : f.Idx → k) (RatExpr.colV g) from rfl,
        constColR_sumElim, mulVec_mul_rightR, hzf, ← hog]
      congr 1
      ext t
      simp [Matrix.mulVec, dotProduct, vecMulVec, constColR, outputR, Finset.mul_sum, mul_assoc]
    · rw [← hof, ← outputR_mul f zf y, ← hog]
      simp [outputR, RatExpr.rowV, Fintype.sum_sum_type]
  | @inv f x y _ hxy hyx ihf => exact realizesR_inv hK ihf hxy hyx

/-- If the bordered square of `f` (the square of `inv f`) is invertible, the output of `f` is
not annihilated on the right by any nonzero element. -/
theorem eq_zero_of_realizesR_inv {f : RatExpr k ι} {x : R} (hf : RealizesR X f x)
    (hu : IsUnit (sysMatR X (.inv f))) {t : R} (ht : x * t = 0) : t = 0 := by
  obtain ⟨_, zf, hzf, hof⟩ := hf
  have hw := eq_zero_of_isUnit_mulVec hu (w := Sum.elim (fun r => zf r * t) fun _ => -t) (by
    rw [sysMatR_inv, fromBlocks_mulVec]
    ext (r | r)
    · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.zero_apply]
      rw [mulVec_mul_rightR, hzf]
      simp [Matrix.mulVec, dotProduct, constColR]
    · simp [Matrix.mulVec, dotProduct, ← mul_assoc]
      rw [← Finset.sum_mul, show (∑ x, algebraMap k R (RatExpr.rowV f x) * zf x) =
        outputR f zf from rfl, hof, ht])
  have := congrFun hw (Sum.inr ())
  simpa using this
