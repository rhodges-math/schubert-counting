module

public import SchubertCounting.Paper.CountingBitStepSetup

/-! # Scaling the central indeterminates by powers of `π`

The division ring `𝔅(𝖦, π)` of the proof of Lemma 8.3 is realized as the central fractions
`Frac (Laur D) ι` of the polynomials in the independent central indeterminates `X_i` (`i ∈ ι`)
over `𝔅(π) = Laur D`.

* `fracScale w`: the substitution `X_i ↦ π^{w_i} X_i`, a ring endomorphism of `𝔅(𝖦, π)` fixing
  `𝔅(π)` pointwise (`fracScale_const`, `fracScale_var`). On polynomials it has the inverse
  substitution `X_i ↦ π^{-w_i} X_i` (`polyScale_neg_comp`), so it is injective and extends to
  the fractions, where it is an automorphism (`fracScale_neg_comp`).
* `fracEmbed`: the embedding of `𝔅(𝖦, π)` into the Laurent series `Laur (Frac D ι)` over
  `𝔅(𝖦)` that is the identity on `𝔅(π)` (coefficientwise) and on the indeterminates
  (`fracEmbed_const`, `fracEmbed_var`). A nonzero polynomial over `Laur D` has a nonzero
  coefficient of some power of `π`, which is a nonzero polynomial over `D`
  (`polyEmbed_ne_zero`).
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {ι : Type} [Fintype ι]

section Scale

/-- The weight `∑_i w_i α_i` of an exponent vector `α`. -/
def expWeight (w : ι → ℤ) (α : ι →₀ ℕ) : ℤ := ∑ i, w i * (α i : ℤ)

/-- The zero exponent has weight zero. -/
theorem expWeight_zero (w : ι → ℤ) : expWeight w 0 = 0 := by
  simp [expWeight]

/-- The weight is additive. -/
theorem expWeight_add (w : ι → ℤ) (α β : ι →₀ ℕ) :
    expWeight w (α + β) = expWeight w α + expWeight w β := by
  simp only [expWeight, FunLike.coe_add, Pi.add_apply, Nat.cast_add, mul_add,
    Finset.sum_add_distrib]

/-- The exponent of `X_i` has weight `w_i`. -/
theorem expWeight_single (w : ι → ℤ) (i : ι) : expWeight w (Finsupp.single i 1) = w i := by
  classical
  simp [expWeight, Finsupp.single_apply]

/-- The monomials `X^α ↦ π^{⟨w, α⟩} X^α`, multiplicatively. -/
def scaleMon (w : ι → ℤ) : Multiplicative (ι →₀ ℕ) →* Polys (Laur D) ι where
  toFun x := AddMonoidAlgebra.single x.toAdd (piPow (expWeight w x.toAdd))
  map_one' := by
    simp only [toAdd_one, expWeight_zero, piPow_zero]
    rfl
  map_mul' x y := by
    simp only [toAdd_mul, expWeight_add, AddMonoidAlgebra.single_mul_single, piPow_mul]

/-- The constants of `Laur D` commute with the scaled monomials `scaleMon w x`. -/
theorem scaleMon_comm (w : ι → ℤ) (c : Laur D) (x : Multiplicative (ι →₀ ℕ)) :
    Commute (AddMonoidAlgebra.singleZeroRingHom c) (scaleMon (D := D) w x) := by
  change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single x.toAdd _ =
    AddMonoidAlgebra.single x.toAdd _ * AddMonoidAlgebra.single 0 c
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, zero_add,
    add_zero, piPow_comm]

/-- The substitution `X_i ↦ π^{w_i} X_i` on polynomials over `Laur D`. -/
def polyScale (w : ι → ℤ) : Polys (Laur D) ι →+* Polys (Laur D) ι :=
  AddMonoidAlgebra.liftNCRingHom AddMonoidAlgebra.singleZeroRingHom (scaleMon w)
    (scaleMon_comm w)

/-- The substitution on a monomial: `c X^α ↦ c π^{⟨w, α⟩} X^α`. -/
theorem polyScale_single (w : ι → ℤ) (α : ι →₀ ℕ) (c : Laur D) :
    polyScale w (AddMonoidAlgebra.single α c) =
      AddMonoidAlgebra.single α (c * piPow (expWeight w α)) := by
  rw [polyScale, AddMonoidAlgebra.liftNCRingHom_single]
  change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single α _ = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add]
  rfl

/-- The substitution with the opposite weights inverts `polyScale w`. -/
theorem polyScale_neg_comp (w : ι → ℤ) :
    (polyScale (D := D) (-w)).comp (polyScale w) = RingHom.id _ := by
  have hw (α : ι →₀ ℕ) : expWeight (-w) α = -expWeight w α := by
    simp [expWeight, Finset.sum_neg_distrib]
  refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) (fun α => ?_)
  · simp only [RingHom.comp_apply, RingHom.id_apply, polyScale_single, expWeight_zero,
      piPow_zero, mul_one]
  · simp only [RingHom.comp_apply, RingHom.id_apply, polyScale_single, hw, one_mul,
      piPow_mul, add_neg_cancel, piPow_zero]

/-- The substitution is injective on polynomials. -/
theorem polyScale_injective (w : ι → ℤ) : Function.Injective (polyScale (D := D) w) := by
  intro p q h
  have := congrArg (polyScale (-w)) h
  rwa [← RingHom.comp_apply, polyScale_neg_comp, ← RingHom.comp_apply, polyScale_neg_comp]
    at this

/-- **The substitution `X_i ↦ π^{w_i} X_i`** as a ring endomorphism of `𝔅(𝖦, π)`, realized as the
central fractions over `𝔅(π) = Laur D`. -/
def fracScale (w : ι → ℤ) : Frac (Laur D) ι →+* Frac (Laur D) ι :=
  lift (ofPoly.comp (polyScale w)) fun _ hp => isUnit_iff_ne_zero.2
    ((map_ne_zero_iff (ofPoly.comp (polyScale w))
      (ofPoly_injective.comp (polyScale_injective w))).2 hp)

/-- The substitution on polynomials. -/
theorem fracScale_ofPoly (w : ι → ℤ) (p : Polys (Laur D) ι) :
    fracScale w (ofPoly p) = ofPoly (polyScale w p) :=
  lift_ofPoly _ _ _

/-- **The substitution is an automorphism**: `X_i ↦ π^{-w_i} X_i` is its inverse. -/
theorem fracScale_neg_comp (w : ι → ℤ) :
    (fracScale (D := D) (-w)).comp (fracScale w) = RingHom.id _ := by
  apply foldedFraction_hom_ext
  intro p
  rw [RingHom.comp_apply, fracScale_ofPoly, fracScale_ofPoly,
    ← RingHom.comp_apply (polyScale (-w)), polyScale_neg_comp, RingHom.id_apply, RingHom.id_apply]

/-- The substitution fixes `𝔅(π)` pointwise. -/
theorem fracScale_const (w : ι → ℤ) (c : Laur D) :
    fracScale w (foldedFractionConst c) = foldedFractionConst (ι := ι) c := by
  change fracScale w (ofPoly (AddMonoidAlgebra.single 0 c)) = ofPoly (AddMonoidAlgebra.single 0 c)
  rw [fracScale, lift_ofPoly, RingHom.comp_apply, polyScale_single, expWeight_zero, piPow_zero,
    mul_one]

/-- The substitution multiplies the indeterminate `X_i` by `π^{w_i}`. -/
theorem fracScale_var (w : ι → ℤ) (i : ι) :
    fracScale w (ofPoly (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : Laur D))) =
      foldedFractionConst (piPow (w i)) *
        ofPoly (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : Laur D)) := by
  change _ = ofPoly (AddMonoidAlgebra.single 0 _) * _
  rw [fracScale, lift_ofPoly, RingHom.comp_apply, polyScale_single, expWeight_single, ← map_mul,
    AddMonoidAlgebra.single_mul_single, zero_add, one_mul, mul_one]

end Scale

section Embed

private theorem var_comm_const (α : ι →₀ ℕ) (d : D) :
    Commute (ofPoly (AddMonoidAlgebra.single α (1 : D))) (foldedFractionConst (ι := ι) d) := by
  change ofPoly (AddMonoidAlgebra.single α (1 : D)) * ofPoly (AddMonoidAlgebra.single 0 d) =
    ofPoly (AddMonoidAlgebra.single 0 d) * ofPoly (AddMonoidAlgebra.single α 1)
  rw [← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, zero_add, add_zero, one_mul, mul_one]

/-- The monomials of `𝔅(𝖦)` as constant Laurent series. -/
def embedMon : Multiplicative (ι →₀ ℕ) →* Laur (Frac D ι) :=
  (MNSeries.C : Frac D ι →+* Laur (Frac D ι)).toMonoidHom.comp
    ((ofPoly : Polys D ι →+* Frac D ι).toMonoidHom.comp (AddMonoidAlgebra.of D (ι →₀ ℕ)))

/-- The monomial `X^α` as a constant series. -/
theorem embedMon_apply (x : Multiplicative (ι →₀ ℕ)) :
    embedMon (D := D) x = MNSeries.C (ofPoly (AddMonoidAlgebra.single x.toAdd (1 : D))) := rfl

/-- The constant series `mapL foldedFractionConst c` commute with the monomials `embedMon x`. -/
theorem embedMon_comm (c : Laur D) (x : Multiplicative (ι →₀ ℕ)) :
    Commute (mapL foldedFractionConst c) (embedMon (D := D) (ι := ι) x) := by
  rw [embedMon_apply]
  refine laur_ext fun k => ?_
  rw [coeffL_mul_C, coeffL_C_mul, coeffL_mapL]
  exact (var_comm_const x.toAdd (coeffL c k)).symm.eq

/-- Polynomials over `𝔅(π)` in the central indeterminates, mapped into `𝔅(𝖦)((π))`. -/
def polyEmbed : Polys (Laur D) ι →+* Laur (Frac D ι) :=
  AddMonoidAlgebra.liftNCRingHom (mapL foldedFractionConst) embedMon embedMon_comm

/-- The image of a monomial `c X^α`. -/
theorem polyEmbed_single (α : ι →₀ ℕ) (c : Laur D) :
    polyEmbed (AddMonoidAlgebra.single α c) =
      mapL foldedFractionConst c * MNSeries.C (ofPoly (AddMonoidAlgebra.single α (1 : D))) := by
  rw [polyEmbed, AddMonoidAlgebra.liftNCRingHom_single, embedMon_apply]
  rfl

/-- The coefficient of `π^n` of a polynomial over `Laur D`, a polynomial over `D`. -/
def polyCoeffAt (n : ℤ) : Polys (Laur D) ι →+ Polys D ι :=
  (AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom).comp
    ((Finsupp.mapRange.addMonoidHom (MNSeries.coeffHom (Multiplicative.ofAdd n))).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

omit [Fintype ι] in
/-- The coefficients of `polyCoeffAt n p` are the coefficients of `π^n` of those of `p`. -/
theorem polyCoeffAt_coeff (n : ℤ) (p : Polys (Laur D) ι) (α : ι →₀ ℕ) :
    (polyCoeffAt n p).coeff α = coeffL (p.coeff α) n := rfl

omit [Fintype ι] in
/-- The coefficient of `π^n` of a monomial. -/
theorem polyCoeffAt_single (n : ℤ) (α : ι →₀ ℕ) (c : Laur D) :
    polyCoeffAt n (AddMonoidAlgebra.single α c) = AddMonoidAlgebra.single α (coeffL c n) := by
  apply AddMonoidAlgebra.coeff_injective
  ext β
  rw [polyCoeffAt_coeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  classical
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> rfl

/-- The coefficient of `π^n` of the image of a polynomial is the image of its coefficient. -/
theorem coeffL_polyEmbed (n : ℤ) (p : Polys (Laur D) ι) :
    coeffL (polyEmbed p) n = ofPoly (polyCoeffAt n p) := by
  let f : Polys (Laur D) ι →+ Frac D ι :=
    (MNSeries.coeffHom (Multiplicative.ofAdd n)).comp (polyEmbed (D := D) (ι := ι)).toAddMonoidHom
  let g : Polys (Laur D) ι →+ Frac D ι :=
    (ofPoly : Polys D ι →+* Frac D ι).toAddMonoidHom.comp (polyCoeffAt n)
  have hfg : f = g := by
    refine AddMonoidAlgebra.addMonoidHom_ext fun α c => ?_
    change coeffL (polyEmbed (AddMonoidAlgebra.single α c)) n =
      ofPoly (polyCoeffAt n (AddMonoidAlgebra.single α c))
    rw [polyEmbed_single, coeffL_mul_C, coeffL_mapL, polyCoeffAt_single]
    change ofPoly (AddMonoidAlgebra.single 0 _) * _ = _
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  exact DFunLike.congr_fun hfg p

/-- A nonzero polynomial over `𝔅(π)` has a nonzero image in `𝔅(𝖦)((π))`. -/
theorem polyEmbed_ne_zero {p : Polys (Laur D) ι} (hp : p ≠ 0) : polyEmbed p ≠ 0 := by
  intro h0
  apply hp
  apply AddMonoidAlgebra.coeff_injective
  refine Finsupp.ext fun α => laur_ext fun n => ?_
  have h := coeffL_polyEmbed n p
  rw [h0, coeffL_zero, eq_comm, map_eq_zero_iff (ofPoly : Polys D ι →+* Frac D ι)
    ofPoly_injective] at h
  have hα := congrArg (fun q : Polys D ι => q.coeff α) h
  simp only [polyCoeffAt_coeff] at hα
  rw [hα]
  rfl

/-- **The embedding `𝔅(𝖦, π) → 𝔅(𝖦)((π))`**, the identity on `𝔅(π)` and on the central
indeterminates. -/
def fracEmbed : Frac (Laur D) ι →+* Laur (Frac D ι) :=
  lift polyEmbed fun _ hp => isUnit_iff_ne_zero.2 (polyEmbed_ne_zero hp)

/-- The embedding is the coefficientwise inclusion on `𝔅(π)`. -/
theorem fracEmbed_const (c : Laur D) :
    fracEmbed (foldedFractionConst (ι := ι) c) = mapL foldedFractionConst c := by
  change fracEmbed (ofPoly (AddMonoidAlgebra.single 0 c)) = _
  rw [fracEmbed, lift_ofPoly, polyEmbed_single, ← AddMonoidAlgebra.one_def, map_one, map_one,
    mul_one]

/-- The embedding fixes the central indeterminates. -/
theorem fracEmbed_var (α : ι →₀ ℕ) :
    fracEmbed (ofPoly (AddMonoidAlgebra.single α (1 : Laur D))) =
      MNSeries.C (ofPoly (AddMonoidAlgebra.single α (1 : D))) := by
  rw [fracEmbed, lift_ofPoly, polyEmbed_single, map_one, one_mul]

end Embed

end

end Counting.BitStep
