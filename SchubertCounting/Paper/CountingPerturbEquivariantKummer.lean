module

public import SchubertCounting.Paper.CountingPerturbEquivariantEval

/-! # The Kummer twists act as conjugation by the clock and the shift

The two Galois generators multiplying one of `r^{1/h}, s^{1/h}` by the root of unity act on the
basis `P^a Q^b` by conjugation by `Q` and `P^{-1}`. In the Hahn
model these generators are the coefficient twists by the characters `(a, b) ↦ χ(b)` and
`(a, b) ↦ χ(-a)` of the exponents (`Counting.clockChar`, `Counting.shiftChar`), and the scalar
parts cancel, so they act as conjugation by the constant clock `D` and shift `S`
(`Counting.clock_conj_weyl`, `Counting.shift_conj_weyl`). Applied to evaluations, a twist
therefore equals the evaluation after simultaneous conjugation of the arguments
(`Counting.twist_comp_evFrac`).
-/

@[expose] public section

namespace Counting

open MvPolynomial FreeField.QuantumMatrices

noncomputable section

variable {k : Type*} [Field k] {d : ℕ} [NeZero d] (χ : AddChar (ZMod d) k)
variable {J ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ ZMod d)

/-- A unit of `d × d` matrices transported to matrices indexed by `ι` along `e`. -/
def reindexUnit (u : (Matrix (ZMod d) (ZMod d) k)ˣ) : (Matrix ι ι k)ˣ :=
  Units.map (Matrix.reindexAlgEquiv k k e.symm).toRingEquiv.toMonoidHom u

/-- Entries of a transported unit. -/
theorem reindexUnit_apply (u : (Matrix (ZMod d) (ZMod d) k)ˣ) (i l : ι) :
    (reindexUnit e u : Matrix ι ι k) i l = (u : Matrix (ZMod d) (ZMod d) k) (e i) (e l) := by
  simp [reindexUnit]

/-- Entries of the inverse of a transported unit. -/
theorem reindexUnit_inv_apply (u : (Matrix (ZMod d) (ZMod d) k)ˣ) (i l : ι) :
    (↑(reindexUnit e u)⁻¹ : Matrix ι ι k) i l =
      (↑u⁻¹ : Matrix (ZMod d) (ZMod d) k) (e i) (e l) := by
  simp [reindexUnit, Units.coe_map_inv]

/-- The Kummer twist `(a, b) ↦ χ(b)`, acting as conjugation by the clock. -/
def clockChar : AddChar (ℤ ×ₗ ℤ) (CoeffField J d k) where
  toFun g := algebraMap k _ (χ ((ofLex g).2 : ZMod d))
  map_zero_eq_one' := by simp
  map_add_eq_mul' g g' := by simp [AddChar.map_add_eq_mul]

/-- The Kummer twist `(a, b) ↦ χ(-a)`, acting as conjugation by the shift. -/
def shiftChar : AddChar (ℤ ×ₗ ℤ) (CoeffField J d k) where
  toFun g := algebraMap k _ (χ (-((ofLex g).1 : ZMod d)))
  map_zero_eq_one' := by simp
  map_add_eq_mul' g g' := by simp [AddChar.map_add_eq_mul, mul_comm]

/-- The clock twist at the exponent of `P^a Q^b`. -/
theorem clockChar_weylExp (a b : ZMod d) :
    clockChar (J := J) χ (weylExp a b) = algebraMap k _ (χ b) := by
  simp [clockChar, weylExp]

/-- The shift twist at the exponent of `P^a Q^b`. -/
theorem shiftChar_weylExp (a b : ZMod d) :
    shiftChar (J := J) χ (weylExp a b) = algebraMap k _ (χ (-a)) := by
  simp [shiftChar, weylExp]

/-- Conjugation by the clock scales `D^a S^b` by `χ(b)`. -/
theorem clock_conj_weyl (a b : ZMod d) :
    (weylUnit χ 1 0 : Matrix _ _ k) * weyl χ a b * (↑(weylUnit χ 1 0)⁻¹ : Matrix _ _ k) =
      χ b • weyl χ a b := by
  rw [weylUnit_val, weyl_clock_mul, Matrix.smul_mul, mul_assoc, ← weylUnit_val χ 1 0,
    Units.mul_inv, mul_one]

/-- Conjugation by the shift scales `D^a S^b` by `χ(-a)`. -/
theorem shift_conj_weyl (a b : ZMod d) :
    (weylUnit χ 0 1 : Matrix _ _ k) * weyl χ a b * (↑(weylUnit χ 0 1)⁻¹ : Matrix _ _ k) =
      χ (-a) • weyl χ a b := by
  rw [weylUnit_val, weyl_shift_mul, Matrix.smul_mul, mul_assoc, ← weylUnit_val χ 0 1,
    Units.mul_inv, mul_one]

variable {χ}

/-- A twist acting on the basis as conjugation by `u` acts on the generic elements as
conjugation by `u`. -/
theorem twist_weylGen (u : (Matrix (ZMod d) (ZMod d) k)ˣ) (c : ZMod d → ZMod d → k)
    (hu : ∀ a b, (u : Matrix _ _ k) * weyl χ a b * (↑u⁻¹ : Matrix _ _ k) = c a b • weyl χ a b)
    (ψ : AddChar (ℤ ×ₗ ℤ) (CoeffField J d k))
    (hψ : ∀ a b, ψ (weylExp a b) = algebraMap k _ (c a b)) (j : J) (x y : ZMod d) :
    hahnTwist ψ (weylGen χ j x y) =
      ∑ x', ∑ y', HahnSeries.C (algebraMap k _ ((u : Matrix _ _ k) x x')) * weylGen χ j x' y' *
        HahnSeries.C (algebraMap k _ ((↑u⁻¹ : Matrix _ _ k) y' y)) := by
  simp only [weylGen, map_sum, hahnTwist_single, hψ, Finset.mul_sum, Finset.sum_mul,
    C_mul_single_mul_C]
  rw [sum_comm_four]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp_rw [sum_single]
  congr 1
  have h1 := congrFun (congrFun (hu a b) x) y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul] at h1
  rw [Finset.sum_comm] at h1
  rw [← mul_assoc, ← map_mul, ← h1]
  simp only [map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- A twist acting on the basis as conjugation by `u` commutes the substitution with
simultaneous conjugation of the arguments by `u`. -/
theorem twist_comp_weylSubst (u : (Matrix (ZMod d) (ZMod d) k)ˣ) (c : ZMod d → ZMod d → k)
    (hu : ∀ a b, (u : Matrix _ _ k) * weyl χ a b * (↑u⁻¹ : Matrix _ _ k) = c a b • weyl χ a b)
    (ψ : AddChar (ℤ ×ₗ ℤ) (CoeffField J d k))
    (hψ : ∀ a b, ψ (weylExp a b) = algebraMap k _ (c a b)) :
    (hahnTwist ψ).comp (weylSubst χ e) =
      (weylSubst χ e).comp (conjPoly (J := J) (reindexUnit e u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, conjPoly_C,
      weylSubst_C, hahnTwist_C]
  · rintro ⟨j, i, l⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, conjPoly_X,
      weylSubst_X, map_sum, map_mul, weylSubst_C, reindexUnit_apply, reindexUnit_inv_apply]
    rw [twist_weylGen u c hu ψ hψ, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun b' _ => ?_
    ring

variable [CharZero k]

/-- A twist acting on the basis as conjugation by `u` commutes evaluation of rational functions
with simultaneous conjugation of the arguments by `u`. -/
theorem twist_comp_evFrac (hχ : χ.IsPrimitive) (u : (Matrix (ZMod d) (ZMod d) k)ˣ)
    (c : ZMod d → ZMod d → k)
    (hu : ∀ a b, (u : Matrix _ _ k) * weyl χ a b * (↑u⁻¹ : Matrix _ _ k) = c a b • weyl χ a b)
    (ψ : AddChar (ℤ ×ₗ ℤ) (CoeffField J d k))
    (hψ : ∀ a b, ψ (weylExp a b) = algebraMap k _ (c a b)) :
    (hahnTwist ψ).comp (evFrac χ e hχ) =
      (evFrac χ e hχ).comp (conjFrac (J := J) (reindexUnit e u)) := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial (J × ι × ι) k)
  intro P
  simp only [RingHom.comp_apply, evFrac_algebraMap, conjFrac_algebraMap]
  exact RingHom.congr_fun (twist_comp_weylSubst e u c hu ψ hψ) P

end

end Counting
