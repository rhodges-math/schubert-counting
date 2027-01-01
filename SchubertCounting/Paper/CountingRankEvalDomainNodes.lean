module

public import SchubertCounting.Paper.CountingRankEvalIdent

/-!
# Inverse nodes and definedness at matrices (for the common domain)

An expression is defined in a ring exactly when the bordered squares `(Q, -B; C, 0)` of all its
inverses are invertible. Here:

* `invNodes e`: the operands `f` of the inverses `f⁻¹` occurring in `e`;
* `isUnit_sysMat_of_eval`: over a division `k`-algebra, the bordered square of every inverse
  node of a defined expression is invertible (rank formula for affine pencils);
* `exists_evalR_of_invNodes`: in a ring with the kernel criterion, an expression whose inverse
  nodes have invertible bordered squares is defined;
* `isUnit_flat_generic`: an affine pencil over `k` invertible at some matrices `Zᵢ ∈ Mat_ℓ(K)`
  is invertible at the generic matrices of size `ℓ` (its determinant is a polynomial in the
  entries, nonzero at `Z`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k ι : Type*} [Field k]

/-- The operands `f` of the inverses `f⁻¹` occurring in an expression. -/
def invNodes : RatExpr k ι → List (RatExpr k ι)
  | .const _ => []
  | .letter _ => []
  | .add f g => invNodes f ++ invNodes g
  | .mul f g => invNodes f ++ invNodes g
  | .inv f => f :: invNodes f

variable [DecidableEq ι] [Fintype ι]

/-- Over a division `k`-algebra, the bordered square of every inverse node of a defined expression
is invertible. -/
theorem isUnit_sysMat_of_eval {E : Type*} [DivisionRing E] [Algebra k E] (X : ι → E)
    {e : RatExpr k ι} {x : E} (h : RatExpr.Eval (algebraMap k E) X e x) :
    ∀ f ∈ invNodes e, IsUnit (RatExpr.sysMat X (.inv f)) := by
  induction h with
  | const c => simp [invNodes]
  | letter i => simp [invNodes]
  | add _ _ ihf ihg =>
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    exacts [ihf f hf, ihg f hf]
  | mul _ _ ihf ihg =>
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    exacts [ihf f hf, ihg f hf]
  | @inv f x y hf hxy hyx ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (RatExpr.realizes_inv X (RatExpr.Eval.realizes X hf) hxy hyx).1
    · exact ih g hg

variable {R : Type*} [Ring R] [Algebra k R]

/-- In a ring with the kernel criterion, an element annihilating no nonzero element on the right
is a unit. -/
theorem isUnit_of_mul_eq_zero (hK : KerCrit R) {x : R} (hx : ∀ t, x * t = 0 → t = 0) :
    IsUnit x := by
  have hA := hK Unit (of fun _ _ => x) fun w hw => funext fun u => by
    cases u
    refine hx _ ?_
    have := congrFun hw ()
    simpa [Matrix.mulVec, dotProduct] using this
  obtain ⟨⟨A, B, hAB, hBA⟩, hA⟩ := hA
  simp only at hA
  subst hA
  refine ⟨⟨x, B () (), ?_, ?_⟩, rfl⟩
  · have := congrFun (congrFun hAB ()) ()
    simpa [Matrix.mul_apply] using this
  · have := congrFun (congrFun hBA ()) ()
    simpa [Matrix.mul_apply] using this

/-- In a ring with the kernel criterion, an expression whose inverse nodes have invertible
bordered squares is defined. -/
theorem exists_evalR_of_invNodes (hK : KerCrit R) (X : ι → R) {e : RatExpr k ι}
    (h : ∀ f ∈ invNodes e, IsUnit (sysMatR X (.inv f))) :
    ∃ y, RatExpr.Eval (algebraMap k R) X e y := by
  induction e with
  | const c => exact ⟨_, .const c⟩
  | letter i => exact ⟨_, .letter i⟩
  | add f g ihf ihg =>
    obtain ⟨x, hx⟩ := ihf fun f' hf' => h f' (List.mem_append_left _ hf')
    obtain ⟨y, hy⟩ := ihg fun f' hf' => h f' (List.mem_append_right _ hf')
    exact ⟨_, .add hx hy⟩
  | mul f g ihf ihg =>
    obtain ⟨x, hx⟩ := ihf fun f' hf' => h f' (List.mem_append_left _ hf')
    obtain ⟨y, hy⟩ := ihg fun f' hf' => h f' (List.mem_append_right _ hf')
    exact ⟨_, .mul hx hy⟩
  | inv f ih =>
    obtain ⟨x, hx⟩ := ih fun f' hf' => h f' (List.mem_cons_of_mem _ hf')
    have hu := h f List.mem_cons_self
    obtain ⟨⟨_, y, hxy, hyx⟩, rfl⟩ := isUnit_of_mul_eq_zero hK fun t ht =>
      eq_zero_of_realizesR_inv (evalR_realizesR hK hx) hu ht
    exact ⟨y, .inv hx hxy hyx⟩

end Counting
