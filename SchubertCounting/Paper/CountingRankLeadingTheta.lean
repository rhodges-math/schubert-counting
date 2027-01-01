module

public import SchubertCounting.Paper.CountingRankFiniteCert
public import SchubertCounting.Paper.CountingLatticeLeading
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The substitution `U_i(θ) = I + θ(Z_i - I)` (for the leading-data test)

`Counting.thetaMat Z`: the matrices `U_i(θ) = I_ℓ + θ(Z_i - I_ℓ)` over `K(θ)`. An affine pencil
invertible at the `Z_i` stays invertible at the `U_i(θ)`: its determinant is a polynomial in `θ`
whose value at `θ = 1` is the determinant at the `Z_i` (`Counting.isUnit_pencilAt_theta`). Hence
finitely many elements of `𝔻` are in the domain of the evaluation at the `U_i(θ)` for suitable
`Z_i` over a finite extension (from the common domain with parameters):
they remain defined over `K(θ)` at `U_i(θ)`, since they are defined at `θ = 1`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Polynomial

variable {k : Type} [Field k] {r : ℕ} {K : Type} [Field K] [Algebra k K] {ℓ : ℕ}

/-- The matrices `U_i(θ) = I_ℓ + θ(Z_i - I_ℓ)` over `K(θ)`. -/
noncomputable def thetaMat (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (i : Fin r) :
    Matrix (Fin ℓ) (Fin ℓ) (RatFunc K) := fun p q =>
  (if p = q then 1 else 0) +
    RatFunc.X * (algebraMap K (RatFunc K) (Z i p q) - if p = q then 1 else 0)

/-- The same matrices over `K[θ]`. -/
noncomputable def thetaPoly (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (i : Fin r) :
    Matrix (Fin ℓ) (Fin ℓ) K[X] := fun p q =>
  (if p = q then 1 else 0) + X * (C (Z i p q) - if p = q then 1 else 0)

/-- `U_i(θ)` is the image of its polynomial version. -/
theorem thetaMat_eq (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (i : Fin r) (p q : Fin ℓ) :
    thetaMat Z i p q = algebraMap K[X] (RatFunc K) (thetaPoly Z i p q) := by
  simp only [thetaMat, thetaPoly, map_add, map_mul, map_sub, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, apply_ite (algebraMap K[X] (RatFunc K)), map_one, map_zero,
    RatFunc.algebraMap_eq_C]

/-- `U_i(1) = Z_i`. -/
theorem eval_thetaPoly (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (i : Fin r) (p q : Fin ℓ) :
    (thetaPoly Z i p q).eval 1 = Z i p q := by
  simp only [thetaPoly, eval_add, eval_mul, eval_X, eval_sub, eval_C, one_mul]
  split_ifs <;> simp

/-- **Pencils stay invertible at `U_i(θ)`.** -/
theorem isUnit_pencilAt_theta {m : ℕ} (B : Option (Fin r) → Matrix (Fin m) (Fin m) k)
    (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (h : IsUnit (pencilAt B Z)) :
    IsUnit (pencilAt B (thetaMat Z)) := by
  classical
  let Q : Matrix (Fin m × Fin ℓ) (Fin m × Fin ℓ) K[X] := fun p q =>
    algebraMap k K[X] (B none p.1 q.1) * (1 : Matrix (Fin ℓ) (Fin ℓ) K[X]) p.2 q.2 +
      ∑ i, algebraMap k K[X] (B (some i) p.1 q.1) * thetaPoly Z i p.2 q.2
  have hQ : pencilAt B (thetaMat Z) = Q.map (algebraMap K[X] (RatFunc K)) := by
    refine Matrix.ext fun p q => ?_
    show _ = algebraMap K[X] (RatFunc K) (Q p q)
    simp only [pencilAt, Q, map_add, map_mul, map_sum, thetaMat_eq,
      IsScalarTower.algebraMap_apply k K[X] (RatFunc K), Matrix.one_apply,
      apply_ite (algebraMap K[X] (RatFunc K)), map_one, map_zero]
  have hQ1 : Q.map (evalRingHom (1 : K)) = pencilAt B Z := by
    refine Matrix.ext fun p q => ?_
    show evalRingHom (1 : K) (Q p q) = _
    simp only [pencilAt, Q, map_add, map_mul, map_sum, coe_evalRingHom,
      eval_thetaPoly, Matrix.one_apply, apply_ite (eval (1 : K)), eval_one, eval_zero,
      Polynomial.algebraMap_apply, eval_C]
  have hd : Q.det ≠ 0 := by
    intro h0
    have := RingHom.map_det (evalRingHom (1 : K)) Q
    rw [RingHom.mapMatrix_apply, hQ1, h0, map_zero] at this
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero this.symm
  rw [Matrix.isUnit_iff_isUnit_det, hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    isUnit_iff_ne_zero]
  exact fun h0 => hd ((injective_iff_map_eq_zero _).mp (IsFractionRing.injective K[X] (RatFunc K))
    _ h0)

end Counting
