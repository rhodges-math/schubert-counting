module

public import SchubertCounting.Paper.CountingPerturbEquivariantSubst

/-! # Simultaneous conjugation of the arguments

The equivariant rational matrices are functions of a list `b = (b_j)_{j ∈ J}` of `h × h`
matrices of independent commuting indeterminates, modelled by the variables `(j, i, l)` of
`MvPolynomial (J × ι × ι) R`. A constant invertible matrix `u` acts by simultaneous conjugation
`b_j ↦ u b_j u⁻¹`, an invertible linear change of the variables (`Counting.conjPoly`). It extends
to rational functions (`Counting.conjFrac`). A matrix `M(b)` of rational functions is
*equivariant* under `u` when `M(u b u⁻¹) = u M(b) u⁻¹`.
-/

@[expose] public section

namespace Counting

open MvPolynomial

noncomputable section

variable {R : Type*} [CommRing R] {J ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entry `(u b_j u⁻¹)_{il}` as a linear form in the entries of `b`. -/
def conjVar (u : (Matrix ι ι R)ˣ) (y : J × ι × ι) : MvPolynomial (J × ι × ι) R :=
  ∑ a, ∑ b, C ((u : Matrix ι ι R) y.2.1 a * (↑u⁻¹ : Matrix ι ι R) b y.2.2) * X (y.1, a, b)

/-- Simultaneous conjugation `b_j ↦ u b_j u⁻¹` of the arguments of a polynomial. -/
def conjPoly (u : (Matrix ι ι R)ˣ) : MvPolynomial (J × ι × ι) R →ₐ[R] MvPolynomial (J × ι × ι) R :=
  aeval (conjVar u)

/-- Conjugation of a variable. -/
theorem conjPoly_X (u : (Matrix ι ι R)ˣ) (j : J) (i l : ι) :
    conjPoly u (X (j, i, l)) =
      ∑ a, ∑ b, C ((u : Matrix ι ι R) i a * (↑u⁻¹ : Matrix ι ι R) b l) * X (j, a, b) := by
  simp [conjPoly, conjVar]

/-- Conjugation fixes the constants. -/
theorem conjPoly_C (u : (Matrix ι ι R)ˣ) (c : R) : conjPoly (J := J) u (C c) = C c := by
  simp [conjPoly]

/-- Conjugation by `u⁻¹` undoes conjugation by `u`. -/
theorem conjPoly_inv_conjPoly (u : (Matrix ι ι R)ˣ) (P : MvPolynomial (J × ι × ι) R) :
    conjPoly u⁻¹ (conjPoly u P) = P := by
  suffices h : (conjPoly (J := J) u⁻¹).comp (conjPoly u) = AlgHom.id R _ by
    exact congrArg (fun f : MvPolynomial (J × ι × ι) R →ₐ[R] _ => f P) h
  apply MvPolynomial.algHom_ext
  rintro ⟨j, i, l⟩
  rw [AlgHom.comp_apply, conjPoly_X, AlgHom.id_apply]
  simp only [map_sum, map_mul, conjPoly_X, conjPoly_C, inv_inv]
  simp only [Finset.mul_sum, ← mul_assoc, ← C_mul]
  rw [sum_comm_four]
  simp_rw [← Finset.sum_mul, ← map_sum]
  have key : ∀ a' b', (∑ a, ∑ b, (u : Matrix ι ι R) i a * (↑u⁻¹ : Matrix ι ι R) b l *
      (↑u⁻¹ : Matrix ι ι R) a a' * (u : Matrix ι ι R) b' b) =
      (1 : Matrix ι ι R) i a' * (1 : Matrix ι ι R) b' l := by
    intro a' b'
    rw [← u.mul_inv, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [key]
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single l]
  · simp
  · intro b' hb'
    simp [Matrix.one_apply_ne hb']
  · intro a' ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [Matrix.one_apply_ne (Ne.symm ha')]

/-- Conjugation of the arguments is injective. -/
theorem conjPoly_injective (u : (Matrix ι ι R)ˣ) : Function.Injective (conjPoly (J := J) u) :=
  fun P Q h => by rw [← conjPoly_inv_conjPoly u P, h, conjPoly_inv_conjPoly]

variable [IsDomain R]

/-- Simultaneous conjugation `b_j ↦ u b_j u⁻¹` of the arguments of a rational function. -/
def conjFrac (u : (Matrix ι ι R)ˣ) :
    FractionRing (MvPolynomial (J × ι × ι) R) →+* FractionRing (MvPolynomial (J × ι × ι) R) :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (J × ι × ι) R)
      (FractionRing (MvPolynomial (J × ι × ι) R))).comp (conjPoly u).toRingHom)
    ((IsFractionRing.injective _ _).comp (conjPoly_injective u))

/-- On polynomials, conjugation of rational functions is conjugation of polynomials. -/
theorem conjFrac_algebraMap (u : (Matrix ι ι R)ˣ) (P : MvPolynomial (J × ι × ι) R) :
    conjFrac u (algebraMap _ (FractionRing (MvPolynomial (J × ι × ι) R)) P) =
      algebraMap _ _ (conjPoly u P) :=
  IsFractionRing.lift_algebraMap _ _

/-- Conjugation of rational functions fixes the constants. -/
theorem conjFrac_C (u : (Matrix ι ι R)ˣ) (c : R) :
    conjFrac (J := J) u (algebraMap R _ c) = algebraMap R _ c := by
  rw [IsScalarTower.algebraMap_apply R (MvPolynomial (J × ι × ι) R), conjFrac_algebraMap,
    algebraMap_eq, conjPoly_C]

/-- A matrix of rational functions is equivariant under `u` when conjugating its arguments by
`u` conjugates it by `u`. -/
def IsConjEquivariant (u : (Matrix ι ι R)ˣ)
    (M : Matrix ι ι (FractionRing (MvPolynomial (J × ι × ι) R))) : Prop :=
  M.map (conjFrac u) =
    (u : Matrix ι ι R).map (algebraMap R _) * M * (↑u⁻¹ : Matrix ι ι R).map (algebraMap R _)

end

end Counting
