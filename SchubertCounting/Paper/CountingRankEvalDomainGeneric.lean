module

public import SchubertCounting.Paper.CountingRankEvalDomainNodes

/-!
# Invertibility at generic matrices (for the common domain)

`isUnit_flat_generic`: an affine pencil over `k` that is invertible at some matrices
`Zᵢ ∈ Mat_ℓ(K)` (`K ⊇ k` a field) is invertible at the generic matrices `Xᵢ` of size `ℓ` over
the field `F_ℓ` of rational functions in their entries: its determinant at `X` is the image of a
polynomial in the entries whose value at `Z` is the (nonzero) determinant at `Z`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k : Type*} [Field k] {r ℓ : ℕ}

variable (k r ℓ) in
/-- The generic matrices with polynomial entries `X_{i,p,q}`. -/
noncomputable def polyMatrix (i : Fin r) :
    Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin r × Fin ℓ × Fin ℓ) k) :=
  fun p q => MvPolynomial.X (i, p, q)

/-- The entries of a flattened pencil at matrices over a commutative `k`-algebra. -/
theorem flatMat_evalPencilR_apply {R : Type*} [CommRing R] [Algebra k R] {ι n : Type*}
    [Fintype ι] (B : Option ι → Matrix n n k) (X : ι → Matrix (Fin ℓ) (Fin ℓ) R)
    (p q : n × Fin ℓ) :
    flatMat (evalPencilR B X) p q =
      ∑ j, algebraMap k R (B j p.1 q.1) * optLetter X j p.2 q.2 := by
  simp only [flatMat, evalPencilR_apply, Matrix.sum_apply, algebraMap_eq_diagonal, diagonal_mul,
    Pi.algebraMap_apply]

/-- A ring homomorphism over `k` maps the flattened pencil at `X` to the pencil at the images. -/
theorem map_flatMat_evalPencilR {R S : Type*} [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] {ι n : Type*} [Fintype ι] (B : Option ι → Matrix n n k)
    (X : ι → Matrix (Fin ℓ) (Fin ℓ) R) (f : R →+* S)
    (hf : ∀ c, f (algebraMap k R c) = algebraMap k S c) :
    (flatMat (evalPencilR B X)).map f = flatMat (evalPencilR B fun i => (X i).map f) := by
  ext p q
  rw [map_apply, flatMat_evalPencilR_apply, flatMat_evalPencilR_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hf]
  congr 1
  cases j with
  | none => simp [optLetter, Matrix.one_apply, apply_ite f]
  | some i => rfl

/-- **Generic invertibility.** An affine pencil invertible at some `Zᵢ ∈ Mat_ℓ(K)` is invertible
at the generic matrices of size `ℓ`. -/
theorem isUnit_flat_generic {n : Type*} [Fintype n] [DecidableEq n]
    (B : Option (Fin r) → Matrix n n k) {K : Type*} [Field K] [Algebra k K]
    (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (hZ : IsUnit (flatMat (evalPencilR B Z))) :
    IsUnit (flatMat (evalPencilR B (genMatrix k r ℓ))) := by
  set φ :=
    (MvPolynomial.aeval (R := k) fun v : Fin r × Fin ℓ × Fin ℓ => Z v.1 v.2.1 v.2.2).toRingHom
  set ψ := algebraMap (MvPolynomial (Fin r × Fin ℓ × Fin ℓ) k) (GenField k r ℓ)
  set Pp := flatMat (evalPencilR B (polyMatrix k r ℓ))
  have h1 : Pp.map φ = flatMat (evalPencilR B Z) := by
    rw [map_flatMat_evalPencilR B _ φ fun c => (MvPolynomial.aeval _).commutes c]
    congr 2
    funext i
    ext p q
    simp [φ, polyMatrix]
  have h2 : Pp.map ψ = flatMat (evalPencilR B (genMatrix k r ℓ)) := by
    rw [map_flatMat_evalPencilR B _ ψ fun c => (IsScalarTower.algebraMap_apply k _ _ c).symm]
    rfl
  have hdet : φ Pp.det ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h1]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hZ).ne_zero
  have hP : Pp.det ≠ 0 := fun h0 => hdet (by rw [h0, map_zero])
  rw [Matrix.isUnit_iff_isUnit_det, ← h2, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr fun h0 =>
    hP ((injective_iff_map_eq_zero ψ).mp (IsFractionRing.injective _ _) _ h0)

end Counting
