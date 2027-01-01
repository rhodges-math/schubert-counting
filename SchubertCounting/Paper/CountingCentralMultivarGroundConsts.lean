module

public import SchubertCounting.Paper.CountingCentralMultivarGround

/-! # The two sets of generators of the central fraction field -/

@[expose] public section

namespace Counting.CentralMultivar

open SkewFields

noncomputable section

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] {g r : ℕ}

local notation "E" => (ι →₀ ℕ)
local notation "K" => Frac k ι
local notation "D" => TwoGroupField k (Fin g) (Fin r)
local notation "F" => TwoGroupField K (Fin g) (Fin r)

/-- The two-group field over `k` is a division ring. -/
local instance constsBaseDivisionRing : DivisionRing D :=
  Subfield.toDivisionRing (TwoGroupField k (Fin g) (Fin r))

/-- The two-group field over the central rational functions is a division ring. -/
local instance constsFracDivisionRing : DivisionRing F :=
  Subfield.toDivisionRing (TwoGroupField K (Fin g) (Fin r))

/-- The ground field `k` as constants of the two-group field over `k`. -/
abbrev dConst : k →+* D := TwoGroupField.const

/-- Include the original two-group field as the constant polynomials. -/
def coeffFrac : D →+* Frac D ι :=
  ofPoly.comp AddMonoidAlgebra.singleZeroRingHom

/-- On the constants the embedding of fractions is the scalar extension. -/
@[simp] theorem groundFraction_coeffFrac (x : D) :
    groundFraction (coeffFrac (ι := ι) x) = groundExtension x := by
  change groundFraction (ofPoly (AddMonoidAlgebra.single 0 x)) = _
  rw [groundFraction_ofPoly, groundPolynomial_single]
  have h : (groundMonomial (0 : E) : K) = 1 := by
    rw [groundMonomial, ← AddMonoidAlgebra.one_def, map_one]
  rw [h, map_one, one_mul]

/-- Polynomials over `k` as polynomials over the two-group field, coefficientwise. -/
def includeGroundPoly : Polys k ι →+* Polys D ι :=
  AddMonoidAlgebra.mapRingHom E dConst

omit [Fintype ι] in
private theorem includeGroundPoly_injective :
    Function.Injective (includeGroundPoly (k := k) (ι := ι) (g := g) (r := r)) :=
  AddMonoidAlgebra.map_injective (dConst (k := k) (g := g) (r := r)).toAddMonoidHom
    (dConst (k := k) (g := g) (r := r)).injective

/-- Polynomials over `k`, included coefficientwise in the central fractions over the two-group
field. -/
def groundPolyToFrac : Polys k ι →+* Frac D ι :=
  ofPoly.comp includeGroundPoly

/-- A nonzero polynomial over `k` becomes a unit in the central fractions over the two-group
field. -/
theorem groundPolyToFrac_isUnit (p : Polys k ι) (hp : p ≠ 0) :
    IsUnit ((groundPolyToFrac : Polys k ι →+* Frac D ι) p) := by
  let f : Polys k ι →+* Frac D ι := groundPolyToFrac
  have hf : Function.Injective f := ofPoly_injective.comp includeGroundPoly_injective
  exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff f hf).2 hp)

/-- Include central rational functions of ground-field coefficients in the larger
central fraction ring. -/
def groundRational : K →+* Frac D ι :=
  lift groundPolyToFrac groundPolyToFrac_isUnit

private theorem groundRational_ofPoly (p : Polys k ι) :
    (groundRational : K →+* Frac D ι) (ofPoly p) =
      (groundPolyToFrac : Polys k ι →+* Frac D ι) p :=
  lift_ofPoly (groundPolyToFrac : Polys k ι →+* Frac D ι) groundPolyToFrac_isUnit p

private theorem groundPolynomial_of_groundPoly (p : Polys k ι) :
    (groundPolynomial (g := g) (r := r)) (includeGroundPoly p) =
      TwoGroupField.const (ofPoly p : K) := by
  classical
  have hp : ∑ e ∈ p.coeff.support, AddMonoidAlgebra.single e (p.coeff e) = p :=
    AddMonoidAlgebra.sum_coeff_single _
  conv_lhs => rw [← hp, map_sum, map_sum]
  conv_rhs => rw [← hp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [includeGroundPoly, AddMonoidAlgebra.mapRingHom_single, groundPolynomial_single,
    groundExtension, TwoGroupField.extend_const, ← map_mul]
  congr 1
  change ofPoly (AddMonoidAlgebra.single e 1) * ofPoly (AddMonoidAlgebra.single 0 (p.coeff e)) = _
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

/-- The ground rational functions are realized as ground constants in the extended
two-group field. -/
@[simp] theorem groundFraction_groundRational (t : K) :
    (groundFraction (g := g) (r := r)) (groundRational t) = TwoGroupField.const t := by
  obtain ⟨p, q, hq, ht⟩ := exists_clear_left t
  let f : K →+* F := TwoGroupField.const
  have hqn : f (ofPoly q) ≠ 0 :=
    (map_ne_zero_iff f f.injective).2 ((map_ne_zero_iff ofPoly ofPoly_injective).2 hq)
  let φ : K →+* F := groundFraction.comp groundRational
  have hh (p : Polys k ι) : φ (ofPoly p) = f (ofPoly p) := by
    change groundFraction (groundRational (ofPoly p)) = TwoGroupField.const (ofPoly p : K)
    rw [groundRational_ofPoly, groundPolyToFrac, RingHom.comp_apply, groundFraction_ofPoly]
    exact groundPolynomial_of_groundPoly p
  have h₁ := congrArg f ht
  have h₂ := congrArg φ ht
  rw [map_mul] at h₁
  rw [map_mul, hh q, hh p] at h₂
  exact mul_left_cancel₀ hqn (h₂.trans h₁.symm)

end

end Counting.CentralMultivar
