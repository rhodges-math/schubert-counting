module

public import SchubertCounting.Paper.CountingPerturbEquivariantKummer

/-! # Equivariant rational matrices are invertible

The residue step for equivariant rational matrices: a nonzero `h × h` matrix `M(b)` of rational
functions in the entries of `b`, with coefficients in a field `k` of characteristic zero
containing a primitive `h`th root of unity, which is equivariant under simultaneous conjugation by
the clock and the shift, is invertible (`Counting.det_ne_zero_of_conj`).

Proof: substitute the generic elements `Σ c_{jab} P^a Q^b` of the cyclic
algebra for the `b_j` (an injective field map). The Kummer twists act on the output as conjugation
by the clock and the shift, so each coefficient of the output in the split basis is fixed by both,
that is, lies on the line `L · D^x S^y` of its exponent (`Counting.exists_eq_smul_weyl`). The output
is therefore the image of an element of the twisted Hahn division ring, which is nonzero by
genericity, hence a unit.
-/

@[expose] public section

namespace Counting

open MvPolynomial FreeField.QuantumMatrices FreeField.QuantumLift

noncomputable section

variable {k : Type*} [Field k] [CharZero k] {d : ℕ} [NeZero d] {χ : AddChar (ZMod d) k}
variable {J ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ ZMod d)

omit [CharZero k] [NeZero d] in
/-- The Weyl monomials over an extension field. -/
theorem weyl_map {L : Type*} [Field L] (f : k →+* L) (a b : ZMod d) :
    (weyl χ a b).map f = weyl (f.toMonoidHom.compAddChar χ) a b := by
  ext x y
  simp only [Matrix.map_apply, weyl]
  split_ifs <;> simp

/-- The coefficients of a series multiplied by constants on both sides. -/
theorem coeff_C_mul_mul_C {Γ L : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [CommRing L] (r t : L) (f : HahnSeries Γ L) (g : Γ) :
    (HahnSeries.C r * f * HahnSeries.C t).coeff g = r * f.coeff g * t := by
  rw [mul_assoc, mul_comm f, ← mul_assoc, ← map_mul, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]
  ring

/-- The entries of an equivariant matrix after evaluation, twisted by a character that acts on
the basis as conjugation by `u`, are conjugated by `u`. -/
theorem twist_evFrac_entry (hχ : χ.IsPrimitive) (u : (Matrix (ZMod d) (ZMod d) k)ˣ)
    (c : ZMod d → ZMod d → k)
    (hu : ∀ a b, (u : Matrix _ _ k) * weyl χ a b * (↑u⁻¹ : Matrix _ _ k) = c a b • weyl χ a b)
    (ψ : AddChar (ℤ ×ₗ ℤ) (CoeffField J d k))
    (hψ : ∀ a b, ψ (weylExp a b) = algebraMap k _ (c a b))
    (M : Matrix ι ι (FractionRing (MvPolynomial (J × ι × ι) k)))
    (hM : IsConjEquivariant (reindexUnit e u) M) (x y : ZMod d) :
    hahnTwist ψ (evFrac χ e hχ (M (e.symm x) (e.symm y))) =
      ∑ x', ∑ y', HahnSeries.C (algebraMap k _ ((u : Matrix _ _ k) x x')) *
        evFrac χ e hχ (M (e.symm x') (e.symm y')) *
          HahnSeries.C (algebraMap k _ ((↑u⁻¹ : Matrix _ _ k) y' y)) := by
  have h1 := RingHom.congr_fun (twist_comp_evFrac e hχ u c hu ψ hψ) (M (e.symm x) (e.symm y))
  rw [RingHom.comp_apply, RingHom.comp_apply] at h1
  rw [h1]
  have h2 := congrFun (congrFun hM (e.symm x)) (e.symm y)
  rw [Matrix.map_apply] at h2
  rw [h2]
  have hC : ∀ r : k, evFrac χ e hχ (algebraMap k (FractionRing (MvPolynomial (J × ι × ι) k)) r) =
      HahnSeries.C (algebraMap k _ r) := by
    intro r
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (J × ι × ι) k), evFrac_algebraMap,
      algebraMap_eq, weylSubst_C]
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, hC, reindexUnit_apply,
    reindexUnit_inv_apply, Equiv.apply_symm_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]

variable (χ) in
/-- The evaluation at the generic elements of a matrix of rational functions, indexed by
`ZMod d` through `e`. -/
def evMat (hχ : χ.IsPrimitive) (M : Matrix ι ι (FractionRing (MvPolynomial (J × ι × ι) k))) :
    Matrix (ZMod d) (ZMod d) (HahnSeries (ℤ ×ₗ ℤ) (CoeffField J d k)) :=
  fun x y => evFrac χ e hχ (M (e.symm x) (e.symm y))

variable (χ) in
/-- The coefficient matrix at the exponent `g` of the evaluation. -/
def evCoeff (hχ : χ.IsPrimitive) (M : Matrix ι ι (FractionRing (MvPolynomial (J × ι × ι) k)))
    (g : ℤ ×ₗ ℤ) : Matrix (ZMod d) (ZMod d) (CoeffField J d k) :=
  fun x y => (evMat χ e hχ M x y).coeff g

/-- The coefficient matrices of an equivariant matrix are conjugated by `u` up to the value of
the twisting character. -/
theorem evCoeff_conj (hχ : χ.IsPrimitive) (u : (Matrix (ZMod d) (ZMod d) k)ˣ)
    (c : ZMod d → ZMod d → k)
    (hu : ∀ a b, (u : Matrix _ _ k) * weyl χ a b * (↑u⁻¹ : Matrix _ _ k) = c a b • weyl χ a b)
    (ψ : AddChar (ℤ ×ₗ ℤ) (CoeffField J d k))
    (hψ : ∀ a b, ψ (weylExp a b) = algebraMap k _ (c a b))
    (M : Matrix ι ι (FractionRing (MvPolynomial (J × ι × ι) k)))
    (hM : IsConjEquivariant (reindexUnit e u) M) (g : ℤ ×ₗ ℤ) :
    (u : Matrix (ZMod d) (ZMod d) k).map (algebraMap k (CoeffField J d k)) * evCoeff χ e hχ M g *
      (↑u⁻¹ : Matrix (ZMod d) (ZMod d) k).map (algebraMap k (CoeffField J d k)) =
        ψ g • evCoeff χ e hχ M g := by
  ext x y
  have h := congrArg (fun f => HahnSeries.coeff f g) (twist_evFrac_entry e hχ u c hu ψ hψ M hM x y)
  simp only [coeff_hahnTwist, HahnSeries.coeff_sum, coeff_C_mul_mul_C] at h
  rw [Matrix.smul_apply, smul_eq_mul]
  change _ = ψ g * (evFrac χ e hχ (M (e.symm x) (e.symm y))).coeff g
  rw [h]
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Commutation up to a scalar from conjugation up to a scalar. -/
theorem mul_eq_smul_of_conj {L : Type*} [Field L] {A B Z : Matrix (ZMod d) (ZMod d) L} {c : L}
    (hBA : B * A = 1) (h : A * Z * B = c • Z) : A * Z = c • (Z * A) := by
  calc A * Z = A * Z * (B * A) := by rw [hBA, mul_one]
    _ = A * Z * B * A := by simp only [mul_assoc]
    _ = c • (Z * A) := by rw [h, Matrix.smul_mul]

omit [CharZero k] in
/-- The mapped inverse of a unit is a left inverse of the mapped unit. -/
theorem map_inv_mul_map {L : Type*} [Field L] (f : k →+* L) (u : (Matrix (ZMod d) (ZMod d) k)ˣ) :
    (↑u⁻¹ : Matrix (ZMod d) (ZMod d) k).map f * (u : Matrix (ZMod d) (ZMod d) k).map f = 1 := by
  rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ f.map_zero f.map_one]

/-- **The residue step for equivariant rational matrices.** A nonzero matrix of rational functions
in the entries of `b`, equivariant under simultaneous conjugation by the clock and the shift, is
invertible. -/
theorem det_ne_zero_of_conj (hχ : χ.IsPrimitive)
    (M : Matrix ι ι (FractionRing (MvPolynomial (J × ι × ι) k))) (hM : M ≠ 0)
    (hD : IsConjEquivariant (reindexUnit e (weylUnit χ 1 0)) M)
    (hS : IsConjEquivariant (reindexUnit e (weylUnit χ 0 1)) M) : M.det ≠ 0 := by
  classical
  have : CharZero (CoeffField J d k) :=
    charZero_of_injective_algebraMap (algebraMap k (CoeffField J d k)).injective
  set χL : AddChar (ZMod d) (CoeffField J d k) :=
    (algebraMap k (CoeffField J d k)).toMonoidHom.compAddChar χ with hχLdef
  have hχL : χL.IsPrimitive :=
    AddChar.IsPrimitive.compMulHom_of_isPrimitive hχ (algebraMap k (CoeffField J d k)).injective
  -- every coefficient matrix lies on the line of its Weyl monomial
  have hline : ∀ g : ℤ ×ₗ ℤ, ∃ c : CoeffField J d k, evCoeff χ e hχ M g =
      c • weyl χL ((ofLex g).1 : ZMod d) ((ofLex g).2 : ZMod d) := by
    intro g
    have hc := evCoeff_conj e hχ (weylUnit χ 1 0) (fun _ b => χ b) (clock_conj_weyl χ)
      (clockChar χ) (clockChar_weylExp χ) M hD g
    have hs := evCoeff_conj e hχ (weylUnit χ 0 1) (fun a _ => χ (-a)) (shift_conj_weyl χ)
      (shiftChar χ) (shiftChar_weylExp χ) M hS g
    have hc1 := map_inv_mul_map (algebraMap k (CoeffField J d k)) (weylUnit χ 1 0)
    have hs1 := map_inv_mul_map (algebraMap k (CoeffField J d k)) (weylUnit χ 0 1)
    rw [weylUnit_val, weyl_map] at hc hs hc1 hs1
    exact exists_eq_smul_weyl hχL (mul_eq_smul_of_conj hc1 hc) (mul_eq_smul_of_conj hs1 hs)
  -- the evaluation is the image of an element of the twisted division ring
  let Y : HahnSeries (ℤ ×ₗ ℤ) (Matrix (ZMod d) (ZMod d) (CoeffField J d k)) :=
    ∑ x, ∑ y, (evMat χ e hχ M x y).map (Matrix.singleAddMonoidHom x y)
  have hYc : ∀ g, Y.coeff g = evCoeff χ e hχ M g := by
    intro g
    simp only [Y, HahnSeries.coeff_sum, HahnSeries.map_coeff, Matrix.singleAddMonoidHom_apply]
    exact (Matrix.matrix_eq_sum_single _).symm
  have hY : Y ∈ DivisionSubring χL := by
    intro g
    obtain ⟨c, hc⟩ := hline g
    rw [hYc, hc]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  have hsplit : FreeField.HahnMatrix.split Y = evMat χ e hχ M := by
    ext x y g
    change Y.coeff g x y = _
    rw [hYc]
    rfl
  have hY0 : (⟨Y, hY⟩ : DivisionSubring χL) ≠ 0 := by
    intro h0
    apply hM
    ext i l
    have h1 : evMat χ e hχ M (e i) (e l) = 0 := by
      rw [← hsplit]
      have : Y = 0 := congrArg Subtype.val h0
      rw [this, map_zero]
      rfl
    simpa [evMat] using h1
  have hunit : IsUnit (evMat χ e hχ M) := by
    rw [← hsplit]
    exact (isUnit_iff_ne_zero.mpr hY0).map (representation χL)
  have hdet : (evMat χ e hχ M).det = evFrac χ e hχ M.det := by
    rw [RingHom.map_det (evFrac χ e hχ) M]
    exact Matrix.det_reindex_self e ((evFrac χ e hχ).mapMatrix M)
  intro h0
  have := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [hdet, h0, map_zero] at this
  exact not_isUnit_zero this

end

end Counting
