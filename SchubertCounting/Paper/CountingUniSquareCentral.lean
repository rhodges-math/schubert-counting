module

public import SchubertCounting.Paper.CountingCentralMultivarOre
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Batteries.Data.List.Count
public import Init.Data.Repr
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! # Central multiples of polynomials over a finite-dimensional division algebra

Let `E` be a division ring and `C` a field mapping centrally into `E` (an algebra `E` over
`C`) with a finite `C`-basis `b` of `E`. For central variables `ν`, the polynomial ring `E[ν]`
is free over `C[ν]` with the basis `b`. Left multiplication by `P ∈ E[ν]` has a matrix `M_P`
over `C[ν]`; the adjugate of `M_P` produces `Q` with `P Q = det M_P ∈ C[ν]`, and `det M_P ≠ 0`
because `E[ν]` has no zero divisors.

* `UniSquare.exists_central_multiple`: every nonzero `P ∈ E[ν]` has a right multiple which is a
  nonzero central polynomial `f ∈ C[ν]`. This is the step "every element of `𝒟_T` has the form
  `P/f` with `0 ≠ f ∈ F[T]`" of Lemma 5.28 for a division algebra finite-dimensional over a
  central subfield.
-/

@[expose] public section

namespace Counting.UniSquare

open Module Matrix CentralMultivar

noncomputable section

variable {E : Type*} [DivisionRing E] {C : Type*} [Field C] [Algebra C E] {ν : Type*}
  {ι : Type*}

/-- The central polynomials `C[ν] → E[ν]`. -/
def cpoly : MvPolynomial ν C →+* Polys E ν :=
  AddMonoidAlgebra.mapRingHom (ν →₀ ℕ) (algebraMap C E)

/-- The `j`-th coordinate in the basis `b`, applied coefficientwise. -/
def coordPoly (b : Basis ι C E) (j : ι) : Polys E ν →+ MvPolynomial ν C where
  toFun p := AddMonoidAlgebra.map (b.coord j).toAddMonoidHom p
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

/-- Coordinates of a monomial. -/
theorem coordPoly_single (b : Basis ι C E) (j : ι) (m : ν →₀ ℕ) (e : E) :
    coordPoly b j (AddMonoidAlgebra.single m e) = AddMonoidAlgebra.single m (b.repr e j) :=
  AddMonoidAlgebra.map_single _ _ _

/-- A central monomial. -/
theorem cpoly_single (m : ν →₀ ℕ) (c : C) :
    (cpoly (AddMonoidAlgebra.single m c : MvPolynomial ν C) : Polys E ν) =
      AddMonoidAlgebra.single m (algebraMap C E c) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

private theorem repr_mul_algebraMap (b : Basis ι C E) (e : E) (c : C) (j : ι) :
    b.repr (e * algebraMap C E c) j = b.repr e j * c := by
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_apply, smul_eq_mul,
    mul_comm]

/-- Coordinates are `C[ν]`-linear: `coord_j(x f) = coord_j(x) f` for central `f`. -/
theorem coordPoly_mul_cpoly (b : Basis ι C E) (j : ι) (x : Polys E ν) (f : MvPolynomial ν C) :
    coordPoly b j (x * cpoly f) = coordPoly b j x * f := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
  | single m e =>
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, mul_add, map_add, hf, hg, mul_add]
    | single n c =>
      rw [cpoly_single, AddMonoidAlgebra.single_mul_single, coordPoly_single, coordPoly_single,
        AddMonoidAlgebra.single_mul_single, repr_mul_algebraMap]

variable [Fintype ι]

/-- Every polynomial is `∑_j b_j coord_j(p)`. -/
theorem sum_coordPoly (b : Basis ι C E) (p : Polys E ν) :
    ∑ j, AddMonoidAlgebra.single 0 (b j) * cpoly (coordPoly b j p) = p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy]
  | single m e =>
    simp only [coordPoly_single, cpoly_single, AddMonoidAlgebra.single_mul_single, zero_add]
    have hs := map_sum (AddMonoidAlgebra.singleAddHom (R := E) m)
      (fun j => b j * algebraMap C E (b.repr e j)) Finset.univ
    simp only [AddMonoidAlgebra.singleAddHom_apply] at hs
    rw [← hs]
    congr 1
    conv_rhs => rw [← b.sum_repr e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.commutes]

/-- Polynomials with equal coordinates are equal. -/
theorem eq_of_coordPoly (b : Basis ι C E) {p q : Polys E ν}
    (h : ∀ j, coordPoly b j p = coordPoly b j q) : p = q := by
  rw [← sum_coordPoly b p, ← sum_coordPoly b q]
  simp only [h]

variable [DecidableEq ι]

/-- The coordinates of `∑_k b_k v_k` are `v`. -/
theorem coordPoly_sum (b : Basis ι C E) (v : ι → MvPolynomial ν C) (j : ι) :
    coordPoly b j (∑ k, AddMonoidAlgebra.single 0 (b k) * cpoly (v k)) = v j := by
  simp only [map_sum, coordPoly_mul_cpoly, coordPoly_single, Basis.repr_self]
  rw [Finset.sum_eq_single j]
  · simp only [Finsupp.single_eq_same]
    exact one_mul _
  · intro k _ hk
    rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h.symm hk),
      AddMonoidAlgebra.single_zero, zero_mul]
  · simp

/-- The matrix of left multiplication by `P` in the basis `b`. -/
def mulMatrix (b : Basis ι C E) (P : Polys E ν) : Matrix ι ι (MvPolynomial ν C) :=
  fun j k => coordPoly b j (P * AddMonoidAlgebra.single 0 (b k))

omit [DecidableEq ι] in
/-- In coordinates, left multiplication by `P` is `M_P`. -/
theorem coordPoly_mul (b : Basis ι C E) (P x : Polys E ν) (j : ι) :
    coordPoly b j (P * x) = (mulMatrix b P *ᵥ fun k => coordPoly b k x) j := by
  conv_lhs => rw [← sum_coordPoly b x]
  simp only [Finset.mul_sum, ← mul_assoc, map_sum, coordPoly_mul_cpoly, Matrix.mulVec,
    dotProduct, mulMatrix]

/-- **Central multiples.** If `E` has a finite basis over a central subfield `C`, every nonzero
`P ∈ E[ν]` has a right multiple `P Q = f` with `0 ≠ f ∈ C[ν]`. -/
theorem exists_central_multiple (b : Basis ι C E) {P : Polys E ν} (hP : P ≠ 0) :
    ∃ (Q : Polys E ν) (f : MvPolynomial ν C), f ≠ 0 ∧ P * Q = cpoly f := by
  classical
  let M := mulMatrix b P
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let x : Polys E ν := ∑ k, AddMonoidAlgebra.single 0 (b k) * cpoly (v k)
    have hx : x ≠ 0 := by
      intro hx0
      apply hv0
      funext j
      rw [← coordPoly_sum b v j]
      change coordPoly b j x = 0
      rw [hx0, map_zero]
    have hPx : P * x = 0 := by
      apply eq_of_coordPoly b
      intro j
      rw [coordPoly_mul, map_zero]
      have hc : (fun k => coordPoly b k x) = v := funext fun k => coordPoly_sum b v k
      rw [hc]
      exact congrFun hv j
    exact mul_ne_zero hP hx hPx
  let w : ι → MvPolynomial ν C := fun j => coordPoly b j 1
  let Q : Polys E ν := ∑ k, AddMonoidAlgebra.single 0 (b k) * cpoly ((M.adjugate *ᵥ w) k)
  refine ⟨Q, M.det, hdet, eq_of_coordPoly b fun j => ?_⟩
  rw [coordPoly_mul]
  have hc : (fun k => coordPoly b k Q) = M.adjugate *ᵥ w :=
    funext fun k => coordPoly_sum b _ k
  rw [hc, Matrix.mulVec_mulVec, Matrix.mul_adjugate, ← one_mul (cpoly M.det),
    coordPoly_mul_cpoly]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, w, mul_comm]
  rfl

end

end Counting.UniSquare
