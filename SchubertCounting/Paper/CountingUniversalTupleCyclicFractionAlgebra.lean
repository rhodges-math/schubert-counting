module

public import SchubertCounting.Paper.CountingUniversalTupleFractionMaps
public import SchubertCounting.Paper.CountingUniversalTupleCyclicCoeffs

/-! # Central scalars and Frobenius after adjoining rational variables -/

@[expose] public section

namespace Counting

open CentralMultivar Matrix SkewFields

noncomputable section

variable {D k K : Type*} [DivisionRing D] [Field k] [Field K] {ι : Type*} [Fintype ι]

/-- A central scalar stays central after adjoining central rational variables. -/
theorem foldedFraction_const_commutes (x : D) (hx : ∀ y, Commute x y) (y : Frac D ι) :
    Commute (foldedFractionConst x) y := by
  have hp (p : Polys D ι) : Commute (foldedFractionConst x) (ofPoly p) := by
    classical
    have he : ∑ e ∈ p.coeff.support, AddMonoidAlgebra.single e (p.coeff e) = p :=
      AddMonoidAlgebra.sum_coeff_single p
    rw [← he, map_sum]
    apply Commute.sum_right
    intro e _
    change Commute (ofPoly (AddMonoidAlgebra.single 0 x))
      (ofPoly (AddMonoidAlgebra.single e (p.coeff e)))
    rw [commute_iff_eq, ← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, zero_add, add_zero, (hx _).eq]
  obtain ⟨p, q, hq, hy⟩ := exists_clear_left y
  have hne : ofPoly q ≠ 0 := (map_ne_zero_iff _ ofPoly_injective).mpr hq
  have he : (ofPoly q)⁻¹ * ofPoly p = y := by
    rw [← hy, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [← he]
  exact (hp q).inv_right₀.mul_right (hp p)

/-- Laurent and rational variables carry the unchanged central scalar algebra. -/
@[instance_reducible] def foldedFractionAlgebra [Algebra k D] : Algebra k (Frac D ι) :=
  (foldedFractionConst.comp (algebraMap k D)).toAlgebra' fun x y =>
    (foldedFraction_const_commutes (algebraMap k D x) (Algebra.commutes x) y).eq

/-- The extended cyclic inclusion with its central rational variables fixed. -/
def foldedCyclicFractionMap (f : k →+* K) (m : ℕ) :
    Frac (RationalCyclicDivision k m) ι →+* Frac (RationalCyclicDivision K m) ι :=
  mapCoeffs (rationalCyclicMap f m)

/-- The identity of `k` induces the identity of the fraction field. -/
@[simp] theorem foldedCyclicFractionMap_id (m : ℕ) :
    foldedCyclicFractionMap (ι := ι) (RingHom.id k) m =
      RingHom.id (Frac (RationalCyclicDivision k m) ι) := by
  rw [foldedCyclicFractionMap, rationalCyclicMap_id, foldedFraction_map_id]

/-- The map induced by a composite is the composite of the induced maps. -/
theorem foldedCyclicFractionMap_comp {L : Type*} [Field L] (f : k →+* K) (g : K →+* L) (m : ℕ) :
    foldedCyclicFractionMap (ι := ι) (g.comp f) m =
      (foldedCyclicFractionMap g m).comp (foldedCyclicFractionMap f m) := by
  simp only [foldedCyclicFractionMap, rationalCyclicMap_comp, foldedFraction_map_comp]

/-- The induced map sends constants to constants. -/
@[simp] theorem foldedCyclicFractionMap_const (f : k →+* K) (m : ℕ) (x : k) :
    foldedCyclicFractionMap (ι := ι) f m (foldedFractionConst (rationalCyclicConst k m x)) =
      foldedFractionConst (rationalCyclicConst K m (f x)) := by
  simp only [foldedCyclicFractionMap, foldedFraction_map_const, rationalCyclicMap_const]

/-- Iterating the map induced by `σ` gives the map induced by `σ ^ n`. -/
theorem foldedCyclicFractionMap_iterate [Algebra k K] (m : ℕ) (σ : K ≃ₐ[k] K) (n : ℕ)
    (x : Frac (RationalCyclicDivision K m) ι) :
    (foldedCyclicFractionMap σ.toRingHom m)^[n] x =
      foldedCyclicFractionMap (σ ^ n).toRingHom m x := by
  induction n with
  | zero =>
    change x = foldedCyclicFractionMap (RingHom.id K) m x
    rw [foldedCyclicFractionMap_id, RingHom.id_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    change ((foldedCyclicFractionMap σ.toRingHom m).comp
      (foldedCyclicFractionMap (σ ^ n).toRingHom m)) x =
      foldedCyclicFractionMap (σ.toRingHom.comp (σ ^ n).toRingHom) m x
    rw [foldedCyclicFractionMap_comp]

/-- Frobenius fixes the smaller cyclic coefficient ring and its central variables. -/
theorem foldedCyclicFractionMap_fixes [Algebra k K] (m : ℕ) (σ : K ≃ₐ[k] K)
    (x : Frac (RationalCyclicDivision k m) ι) :
    foldedCyclicFractionMap σ.toRingHom m (foldedCyclicFractionMap (algebraMap k K) m x) =
      foldedCyclicFractionMap (algebraMap k K) m x := by
  have hf : σ.toRingHom.comp (algebraMap k K) = algebraMap k K :=
    RingHom.ext fun y => σ.commutes y
  rw [← RingHom.comp_apply, ← foldedCyclicFractionMap_comp, hf]

/-- Ground scalar towers are respected by the central fraction coefficient maps. -/
theorem foldedCyclicFractionMap_tower {L : Type*} [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] (m : ℕ) (x : Frac (RationalCyclicDivision k m) ι) :
    foldedCyclicFractionMap (algebraMap K L) m (foldedCyclicFractionMap (algebraMap k K) m x) =
      foldedCyclicFractionMap (algebraMap k L) m x := by
  rw [← RingHom.comp_apply, ← foldedCyclicFractionMap_comp, ← IsScalarTower.algebraMap_eq k K L]

end
end Counting
