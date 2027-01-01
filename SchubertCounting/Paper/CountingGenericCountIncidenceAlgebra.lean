module

public import SchubertCounting.Paper.CountingGenericCountIncidence
public import SchubertCounting.Paper.CountingIndependenceMap
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.FiniteType

/-! # The affine scheme of tuples of distinct normalized intersection flags -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix MvPolynomial SchubertIntersections

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (m : ℕ)
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "V" => PairIncidenceVar u v w m

private theorem incidenceUpper_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Mat R) :
    (incidenceUpper M).map φ = incidenceUpper (M.map φ) := by
  ext i j
  simp only [incidenceUpper, Matrix.map_apply]
  split_ifs <;> simp

private theorem map_pairIncidenceEval {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (T : Mat R) (q : V → R) (e : PairIncidenceRow n m) :
    φ (pairIncidenceEval u v w m T q e) =
      pairIncidenceEval u v w m (T.map φ) (fun j => φ (q j)) e := by
  cases e with
  | second i r c =>
    change (((T * cellMatrix (Fin.revPerm * v) (fun j => q (.second i j)) -
      cellMatrix (Fin.revPerm * u) (fun j => q (.first i j)) *
        incidenceUpper (fun j l => q (.secondChange i j l))).map φ) r c) = _
    rw [Matrix.map_sub φ (map_sub φ), Matrix.map_mul, Matrix.map_mul, map_cellMatrix,
        map_cellMatrix,
      incidenceUpper_map φ (show Mat R from fun j l => q (.secondChange i j l))]
    rfl
  | opposite i r c =>
    change ((((permBlock Fin.revPerm : Mat R) * cellMatrix w (fun j => q (.opposite i j)) -
      cellMatrix (Fin.revPerm * u) (fun j => q (.first i j)) *
        incidenceUpper (fun j l => q (.oppositeChange i j l))).map φ) r c) = _
    rw [Matrix.map_sub φ (map_sub φ), Matrix.map_mul, Matrix.map_mul, permBlock_map_hom φ,
      map_cellMatrix, map_cellMatrix,
      incidenceUpper_map φ (show Mat R from fun j l => q (.oppositeChange i j l))]
    rfl
  | distinct ij =>
    simp only [pairIncidenceEval, map_sub, map_sum, map_mul, map_one]

/-- The coordinate ring of lower triangular targets. -/
abbrev LowerTargetRing (n : ℕ) (k : Type*) [CommRing k] := MvPolynomial (LowerPos n) k

/-- The universal lower triangular matrix over its coordinate ring. -/
noncomputable def lowerPolynomialMatrix (n : ℕ) (k : Type*) [CommRing k] :
    Matrix (Fin n) (Fin n) (LowerTargetRing n k) :=
  fun i j => if h : j ≤ i then X (LowerPos.mk i j h) else 0

/-- A specialization of the lower coordinate variables gives the given lower
matrix, including its zero entries above the diagonal. -/
theorem lowerPolynomialMatrix_map {k K : Type*} [CommRing k] [CommRing K]
    (φ : LowerTargetRing n k →+* K) (T : Mat K) (hT : IsLowerTri T)
    (h : ∀ e : LowerPos n, φ (X e) = T e.row e.col) :
    (lowerPolynomialMatrix n k).map φ = T := by
  ext i j
  rw [Matrix.map_apply]
  by_cases hij : j ≤ i
  · rw [lowerPolynomialMatrix, dite_eq_left hij]
    exact h (LowerPos.mk i j hij)
  · rw [lowerPolynomialMatrix, dite_eq_right hij, map_zero, hT i j (lt_of_not_ge hij)]

variable (k : Type) [Field k]

local notation "A" => LowerTargetRing n k
local notation "P" => MvPolynomial V A

/-- The affine incidence equations over the coordinate ring of lower targets. -/
noncomputable def pairIncidencePolynomial : PairIncidenceRow n m → P :=
  pairIncidenceEval u v w m ((lowerPolynomialMatrix n k).map MvPolynomial.C) MvPolynomial.X

/-- The ideal of the affine family of tuples of distinct flags. -/
noncomputable def pairIncidenceIdeal : Ideal P :=
  Ideal.span (Set.range (pairIncidencePolynomial u v w m k))

/-- The coordinate algebra of the affine family of tuples of distinct flags. -/
abbrev PairIncidenceAlgebra := P ⧸ pairIncidenceIdeal u v w m k

variable {k} {K : Type} [Field K] [Algebra (LowerTargetRing n k) K]

private theorem pairIncidencePolynomial_aeval (T : Mat K) (hT : IsLowerTri T)
    (hEval : ∀ e : LowerPos n, algebraMap A K (X e) = T e.row e.col)
    (q : V → K) (e : PairIncidenceRow n m) :
    aeval q (pairIncidencePolynomial u v w m k e) = pairIncidenceEval u v w m T q e := by
  let φ : P →ₐ[A] K := aeval q
  have hT' : (((lowerPolynomialMatrix n k).map MvPolynomial.C).map φ.toRingHom) = T := by
    rw [Matrix.map_map]
    have hf : φ.toRingHom.comp MvPolynomial.C = algebraMap A K := by
      apply RingHom.ext
      exact fun f => aeval_C q f
    change (lowerPolynomialMatrix n k).map (φ.toRingHom.comp MvPolynomial.C) = T
    rw [hf]
    exact lowerPolynomialMatrix_map _ T hT hEval
  have hq : (fun j : V => φ (X j)) = q := funext (aeval_X q)
  have he := map_pairIncidenceEval u v w m φ.toRingHom
    ((lowerPolynomialMatrix n k).map MvPolynomial.C) MvPolynomial.X e
  change aeval q (pairIncidencePolynomial u v w m k e) =
    pairIncidenceEval u v w m (((lowerPolynomialMatrix n k).map MvPolynomial.C).map φ.toRingHom)
      (fun j => φ (X j)) e at he
  rw [hT', hq] at he
  exact he

/-- In each field specialization, points of the affine incidence family are
equivalent in existence to an enumeration of the prescribed number of flags. -/
theorem pairIncidenceAlgebra_solvable_iff (T : Mat K) (hT : IsLowerTri T) (hDet : IsUnit T.det)
    (hEval : ∀ e : LowerPos n, algebraMap A K (X e) = T e.row e.col) :
    Nonempty (PairIncidenceAlgebra u v w m k →ₐ[A] K) ↔
      Nonempty (Fin m ↪ RichardsonFirstCell u v w T hDet) := by
  let I := pairIncidenceIdeal u v w m k
  let H := pairIncidencePolynomial u v w m k
  refine Iff.trans ?_ (exists_pairIncidenceEval_zero_iff u v w m T hDet)
  constructor
  · rintro ⟨f⟩
    let ψ : P →ₐ[A] K := f.comp (Ideal.Quotient.mkₐ A I)
    let q (i : V) := ψ (X i)
    have hψ : ψ = aeval q := by
      ext i
      exact (aeval_X q i).symm
    refine ⟨q, fun e => ?_⟩
    rw [← pairIncidencePolynomial_aeval u v w m T hT hEval, ← hψ]
    change f (Ideal.Quotient.mk I (H e)) = 0
    have he : Ideal.Quotient.mk I (H e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self e))
    rw [he, map_zero]
  · rintro ⟨q, hq⟩
    have hf : I ≤ RingHom.ker (aeval (R := A) q).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨e, rfl⟩
      change aeval q (pairIncidencePolynomial u v w m k e) = 0
      rw [pairIncidencePolynomial_aeval u v w m T hT hEval]
      exact hq e
    exact ⟨Ideal.Quotient.liftₐ I (aeval q) (fun _ hp => hf hp)⟩

end Counting

