module

public import SchubertCounting.Paper.CountingRankDigitExpr
public import SchubertCounting.Paper.CountingRankOptBound

/-!
# The second pencil as computations (for the second weight bound)

The square `H(Y) = ∑_f π^{b_f} B_f(π^{a_i} U_i) ⊗ Y_f`, with constants in a field
`K`, is a matrix of computations in the letters `U_i` and `π` (`secondExpr`): a word is the ordered
product of its letters (`wordExpr`), a polynomial the sum of its terms (`ncExpr`), and `π^b` a
power of `π` or of `π⁻¹` (`piExpr`). At costs `a` in `𝔻_K((π))` the computations evaluate to
`H(Y)` (`eval_secondExpr_L`).
-/

@[expose] public section

namespace Counting

namespace CostChange

open SkewFields Matrix

section Expr

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ}

/-- A word as a computation: the ordered product of its letters. -/
def wordExpr : List (Fin r) → RatExpr K (Option (Fin r))
  | [] => .const 1
  | i :: w => .mul (.letter (some i)) (wordExpr w)

/-- A noncommutative polynomial over `𝕜` as a computation over `K`. -/
noncomputable def ncExpr (p : NCPoly k r) : RatExpr K (Option (Fin r)) :=
  exprSum (p.coeff.support.toList.map fun w =>
    .mul (.const (algebraMap k K (p.coeff w))) (wordExpr w.toList))

/-- `n`-fold product of a computation. -/
def powExpr (e : RatExpr K (Option (Fin r))) : ℕ → RatExpr K (Option (Fin r))
  | 0 => .const 1
  | n + 1 => .mul e (powExpr e n)

/-- `π^b` as a computation. -/
def piExpr (b : ℤ) : RatExpr K (Option (Fin r)) :=
  if 0 ≤ b then powExpr (.letter none) b.toNat else powExpr (.inv (.letter none)) (-b).toNat

variable {R : Type*} [Ring R]

/-- Values of the computation of a word. -/
theorem eval_wordExpr (c : K →+* R) (X : Option (Fin r) → R) (w : List (Fin r)) :
    RatExpr.Eval c X (wordExpr w) ((w.map fun i => X (some i)).prod) := by
  induction w with
  | nil =>
    have := RatExpr.Eval.const (c := ⇑c) (X := X) (1 : K)
    rwa [map_one] at this
  | cons i w ih => exact .mul (.letter _) ih

/-- Values of the computation of a noncommutative polynomial. -/
theorem eval_ncExpr (c : K →+* R) (X : Option (Fin r) → R) (p : NCPoly k r) :
    RatExpr.Eval c X (ncExpr p) (ncEval (c.comp (algebraMap k K)) (fun i => X (some i)) p) := by
  have := eval_exprSum c X (fun w => .mul (.const (algebraMap k K (p.coeff w)))
    (wordExpr w.toList)) (fun w => c (algebraMap k K (p.coeff w)) *
      (w.toList.map fun i => X (some i)).prod) p.coeff.support.toList
    fun w _ => .mul (.const _) (eval_wordExpr c X _)
  rwa [Finset.sum_map_toList] at this

/-- Values of the computation of a power. -/
theorem eval_powExpr (c : K →+* R) (X : Option (Fin r) → R) {e : RatExpr K (Option (Fin r))}
    {x : R} (he : RatExpr.Eval c X e x) (n : ℕ) : RatExpr.Eval c X (powExpr e n) (x ^ n) := by
  induction n with
  | zero =>
    have := RatExpr.Eval.const (c := ⇑c) (X := X) (1 : K)
    rwa [map_one, ← pow_zero x] at this
  | succ n ih => rw [pow_succ']; exact .mul he ih

/-- The value of `π^b`, given a two-sided inverse `πi` of the letter `π`. -/
def piVal (X : Option (Fin r) → R) (πi : R) (b : ℤ) : R :=
  if 0 ≤ b then X none ^ b.toNat else πi ^ (-b).toNat

/-- Values of the computation of `π^b`. -/
theorem eval_piExpr (c : K →+* R) {X : Option (Fin r) → R} {πi : R} (h1 : X none * πi = 1)
    (h2 : πi * X none = 1) (b : ℤ) : RatExpr.Eval c X (piExpr b) (piVal X πi b) := by
  unfold piExpr piVal
  split_ifs
  · exact eval_powExpr c X (.letter none) _
  · exact eval_powExpr c X (.inv (.letter none) h1 h2) _

end Expr

section Second

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F]
variable {K : Type} [Field K] [Algebra k K]

/-- **The second pencil `H(Y)` as computations.** -/
noncomputable def secondExpr (P : OptData k r s F) {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K) :
    Matrix (Fin s × Fin h) (Fin s × Fin h) (RatExpr K (Option (Fin r))) := fun p q =>
  exprSum ((Finset.univ : Finset F).toList.map fun f =>
    .mul (.mul (piExpr (P.b f)) (ncExpr (P.B f p.1 q.1))) (.const (Y f p.2 q.2)))

/-- Natural powers of `π`. -/
theorem piPow_natPow (n : ℕ) : (piPow 1 : Laur (SkewD K r)) ^ n = piPow n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, piPow_mul]; push_cast; rfl

/-- Natural powers of `π⁻¹`. -/
theorem piPow_inv_natPow (n : ℕ) : (piPow (-1) : Laur (SkewD K r)) ^ n = piPow (-n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, piPow_mul]; push_cast; ring_nf

/-- The value of `π^b` at the letters `π^{a_i} U_i`. -/
theorem piVal_compLetter (a : Fin r → ℤ) (b : ℤ) :
    piVal (compLetter (k := K) (r := r) a) (piPow (-1)) b = piPow b := by
  unfold piVal
  split_ifs with hb
  · rw [show compLetter (k := K) (r := r) a none = piPow 1 from rfl, piPow_natPow,
      Int.toNat_of_nonneg hb]
  · rw [piPow_inv_natPow, Int.toNat_of_nonneg (by omega), neg_neg]

/-- At costs `a` in `𝔻_K((π))` the computations `secondExpr P Y` evaluate to `H(Y)`. -/
theorem eval_secondExpr_L (P : OptData k r s F) {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K)
    (p q : Fin s × Fin h) :
    RatExpr.Eval (constL K r) (compLetter P.a) (secondExpr P Y p q)
      (P.secondPencil K Y p q) := by
  have h1 : compLetter (k := K) (r := r) P.a none * piPow (-1) = 1 := by
    rw [show compLetter (k := K) (r := r) P.a none = piPow 1 from rfl, piPow_mul]; rfl
  have h2 : piPow (-1) * compLetter (k := K) (r := r) P.a none = 1 := by
    rw [show compLetter (k := K) (r := r) P.a none = piPow 1 from rfl, piPow_mul]; rfl
  have := eval_exprSum (constL K r) (compLetter P.a) _ (fun f =>
    piVal (compLetter (k := K) (r := r) P.a) (piPow (-1)) (P.b f) *
      ncEval ((constL K r).comp (algebraMap k K)) (fun i => compLetter P.a (some i))
        (P.B f p.1 q.1) * constL K r (Y f p.2 q.2)) (Finset.univ : Finset F).toList
    fun f _ => .mul (.mul (eval_piExpr _ h1 h2 _) (eval_ncExpr _ _ _)) (.const _)
  rw [Finset.sum_map_toList] at this
  have hv : P.secondPencil K Y p q = ∑ f, piVal (compLetter (k := K) (r := r) P.a) (piPow (-1))
      (P.b f) * ncEval ((constL K r).comp (algebraMap k K)) (fun i => compLetter P.a (some i))
        (P.B f p.1 q.1) * constL K r (Y f p.2 q.2) := by
    simp only [OptData.secondPencil, OptData.rawMat, piVal_compLetter]
    rfl
  rw [hv]
  exact this

end Second

end CostChange

end Counting
