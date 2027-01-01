module

public import SchubertCounting.Paper.CountingTwoListMiddleProfile
public import SchubertCounting.Paper.CountingFixedJoinScalarOrdinary

/-!
# Lemma 8.29 for the middle matrices `A_α(S_X, Y)`, `S_X ∈ 𝒯_X`

Let `h` be a positive multiple of `h_0` and let `T_X` be the computed first tuple (given by its
code), with anchor `0`. For every point `S_X` of `𝒯_X` (the tuple and its joins), the
generic evaluation `A_α(X, Y)` is invertible exactly when `A_α(S_X, Y)` is, and then every block
of `A_α(S_X, Y)⁻¹` selected by a row and a column has the intrinsic order of the corresponding
generic block, no lower terms and an invertible initial matrix. At `S_X = T_X` the determinant
order is `h · h_X` times the generic order.

The proof follows Lemma 8.29: the generic second list is identified with the split passive
matrices of a cyclic division algebra of degree `h` (the coefficient embedding
`scalarCyclicOrdinaryMap`), and Proposition 7.48 in the first list, with bound `s + 1`, is the
fullness of `T_X` and of its joins over that division algebra.

* `joinTuple`: the point of `𝒯_X` at a join point, as a tuple of square matrices.
-/

@[expose] public section

namespace Counting.OrderMin

open CentralMultivar Complexity GaussSeries Matrix SkewFields FixedJoin

noncomputable section

attribute [local irreducible] cycS
attribute [local instance] scalarCoordinateOrder scalarCoordinateWF

/-- The cyclic coefficient ring with adjoined central rational variables is a division ring. -/
local instance twoListMiddleCyclicFractionDivisionRing (k ι : Type*) [Field k] [Fintype ι]
    (m : ℕ) : DivisionRing (Frac (RationalCyclicDivision k m) ι) :=
  foldedFractionDivisionRing (RationalCyclicDivision k m) ι

private local instance splitLaurField (k : Type*) [Field k] (m : ℕ) :
    Field (Laur (RationalVarField k (Fin (m + 1)))) :=
  Laurent.instField (RationalVarField k (Fin (m + 1)))

private local instance splitVarField (k ι : Type*) [Field k] (m : ℕ) :
    Field (RationalVarField (Laur (RationalVarField k (Fin (m + 1)))) ι) :=
  inferInstanceAs
    (Field (FractionRing (MvPolynomial ι (Laur (RationalVarField k (Fin (m + 1)))))))

/-- The point of `𝒯_X` at a join point `p` of the tuple `T` with anchor `e`, as a tuple of
square matrices of size `p.size h`. -/
def joinTuple {ι E : Type*} [Field E] [DecidableEq ι] {h : ℕ}
    (T : ι → Matrix (Fin h) (Fin h) E) (e : Fin h) (p : JoinPoint ι) :
    ι → Matrix (Fin (p.size h)) (Fin (p.size h)) E :=
  fun i => (joinPointTuple T e p (some i)).submatrix (p.finIndex h) (p.finIndex h)

/-- The constant letter of a join point is the identity. -/
theorem optLetter_joinTuple {ι E : Type*} [Field E] [DecidableEq ι] {h : ℕ}
    (T : ι → Matrix (Fin h) (Fin h) E) (e : Fin h) (p : JoinPoint ι) (l : Option ι) :
    optLetter (joinTuple T e p) l =
      (joinPointTuple T e p l).submatrix (p.finIndex h) (p.finIndex h) := by
  cases l with
  | some i => rfl
  | none =>
    change (1 : Matrix _ _ E) = _
    cases p with
    | base => exact (Matrix.submatrix_one_equiv _).symm
    | individual i =>
      change (1 : Matrix (Fin (h + h)) (Fin (h + h)) E) =
        (fromBlocks (1 : Matrix (Fin h) (Fin h) E) 0 0 1).submatrix finSumFinEquiv.symm
          finSumFinEquiv.symm
      rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    | simultaneous =>
      change (1 : Matrix (Fin (h + h)) (Fin (h + h)) E) =
        (fromBlocks (1 : Matrix (Fin h) (Fin h) E) 0 0 1).submatrix finSumFinEquiv.symm
          finSumFinEquiv.symm
      rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Join points have positive size. -/
theorem joinPoint_size_pos {ι : Type*} {h : ℕ} (hh : 0 < h) (p : JoinPoint ι) :
    0 < p.size h := by
  cases p <;> simp only [JoinPoint.size] <;> omega

private theorem scaleTop_iff (n : ℕ) (e : WithTop ℤ) : scaleDetOrder n e = ⊤ ↔ e = ⊤ := by
  cases e with
  | top => exact iff_of_true rfl rfl
  | coe x => exact iff_of_false WithTop.coe_ne_top WithTop.coe_ne_top

private theorem isUnit_iff_of_detOrder {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {S₁ S₂ : Type*} [DivisionRing S₁] [DivisionRing S₂]
    {P : Matrix α α (Laur S₁)} {Q : Matrix β β (Laur S₂)} {n n' : ℕ} {d : WithTop ℤ}
    (hP : detOrder P = scaleDetOrder n d) (hQ : detOrder Q = scaleDetOrder n' d) :
    IsUnit P ↔ IsUnit Q := by
  rw [← not_iff_not, ← detOrder_eq_top_iff, ← detOrder_eq_top_iff, hP, hQ, scaleTop_iff,
    scaleTop_iff]

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

local notation "RX" => FoldedTupleShape.pairFirst B hG hN
local notation "RY" => FoldedTupleShape.pairSecond B hG hR hN

end

end Counting.OrderMin
