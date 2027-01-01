module

public import SchubertCounting.Paper.CountingFormulaEquations
public import SchubertCounting.Paper.CountingFormulaNormal
public import SchubertCounting.Paper.CountingFormulaTorus

/-!
# The normalized equations of a label (proof of Theorem 1.5)

Substitute `q_i = s^{W_i} r_i`, with `r_i` units, and divide the equation at `e` by
`s^{ω_e}`. With `g̃_e = s^{-ω_e} g_e` (units of the valuation ring) the equation of the label at
`e` becomes `labelPoly e (r) = 0` for an integral polynomial (`labelEquation_scaled`)
```
g̃_e Δ̃(r) - ∑_f s^{κ_{ef}} g̃_{j_f} D̃_{ef}(r),   κ_{ef} = ν D_{ef} + ω_{j_f} - ν det M_J - ω_e,
```
where `Δ̃, D̃` are the normalized polynomials. For a consistent label `κ ≥ 0`, with equality
exactly at the anchor of `e`; the reduction is then `g⁰_e c_Δ r^β - g⁰_{j(e)} c_D r^γ`
(`map_residue_labelPoly`), the reduced equation `g⁰_e = c_e g⁰_{j(e)} r^{α_e}`.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}
  {T : Matrix (Fin n) (Fin n) (IterPuiseux b)}

/-- The normalized target entry `s^{-ω_e} g_e` is a unit of the valuation ring. -/
theorem exists_targetNorm (hT : ∀ e : LowerPos n, T e.row e.col ≠ 0 ∧
    valVec b (T e.row e.col) = ω e) (e : LowerPos n) :
    ∃ h : IterPuiseux.monomial b (-ω e) * T e.row e.col ∈ integers b, residue b ⟨_, h⟩ ≠ 0 :=
  ne_zero_valVec_eq_zero_iff.1 ⟨mul_ne_zero (monomial_ne_zero b _) (hT e).1, by
    rw [valVec_mul b (monomial_ne_zero b _) (hT e).1, valVec_monomial, (hT e).2,
      neg_add_cancel]⟩

/-- **The normalized target entry** `g̃_e = s^{-ω_e} g_e`. -/
noncomputable def targetNorm (hT : ∀ e : LowerPos n, T e.row e.col ≠ 0 ∧
    valVec b (T e.row e.col) = ω e) (e : LowerPos n) : integers b :=
  ⟨_, (exists_targetNorm hT e).fst⟩

variable (hT : ∀ e : LowerPos n, T e.row e.col ≠ 0 ∧ valVec b (T e.row e.col) = ω e)

/-- `g_e = s^{ω_e} g̃_e`. -/
theorem target_eq (e : LowerPos n) :
    T e.row e.col = IterPuiseux.monomial b (ω e) * (targetNorm hT e : IterPuiseux b) := by
  rw [targetNorm, ← mul_assoc, ← monomial_add, add_neg_cancel, monomial_zero, one_mul]

/-- The residue `g⁰_e` of `g̃_e` is nonzero. -/
theorem residue_targetNorm_ne (e : LowerPos n) : residue b (targetNorm hT e) ≠ 0 :=
  (exists_targetNorm hT e).snd

variable (L : Label n (numParams a a' z)) (W : Fin (numParams a a' z) → Fin b → ℚ)

variable (ω) in
/-- The exponent `κ_{ef} = ν D_{ef} + ω_{j_f} - ν det M_J - ω_e`. -/
noncomputable def labelShift (e : LowerPos n) (f : AllowedPos z) : Fin b → ℚ :=
  polyVec W (cramerNum a a' z L e f) + ω (anchorRows z L f) -
    polyVec W (anchorDet a a' z L) - ω e

open Classical in
/-- The coefficient `s^{κ_{ef}} g̃_{j_f}` (zero where `D_{ef} = 0`). -/
noncomputable def labelCoeff (e : LowerPos n) (f : AllowedPos z) : integers b :=
  if h : cramerNum a a' z L e f ≠ 0 ∧
      toLex (0 : Fin b → ℚ) ≤ toLex (labelShift ω L W e f) then
    ⟨IterPuiseux.monomial b (labelShift ω L W e f), puiseuxMonomial_mem h.2⟩ *
      targetNorm hT (anchorRows z L f)
  else 0

/-- **The normalized equation of the label at `e`.** -/
noncomputable def labelPoly (e : LowerPos n) : MvPolynomial (Fin (numParams a a' z)) (integers b) :=
  MvPolynomial.C (targetNorm hT e) * normPoly W (anchorDet a a' z L) -
    ∑ f, MvPolynomial.C (labelCoeff hT L W e f) * normPoly W (cramerNum a a' z L e f)

/-- **The equation at `e` after the substitution `q = s^W r`**: it holds iff the normalized
equation does, when `κ_{ef} ≥ 0` wherever `D_{ef} ≠ 0`. -/
theorem labelEquation_scaled
    (hκ : ∀ f, cramerNum a a' z L e f ≠ 0 →
      toLex (0 : Fin b → ℚ) ≤ toLex (labelShift ω L W e f))
    (r : Fin (numParams a a' z) → integers b) :
    LabelEquation a a' z L T (fun i => IterPuiseux.monomial b (W i) * (r i : IterPuiseux b)) e ↔
      MvPolynomial.eval r (labelPoly hT L W e) = 0 := by
  have key : MvPolynomial.aeval (fun i => IterPuiseux.monomial b (W i) * (r i : IterPuiseux b))
      (anchorDet a a' z L) * T e.row e.col -
      ∑ f, MvPolynomial.aeval (fun i => IterPuiseux.monomial b (W i) * (r i : IterPuiseux b))
        (cramerNum a a' z L e f) * T (anchorRows z L f).row (anchorRows z L f).col =
      IterPuiseux.monomial b (polyVec W (anchorDet a a' z L) + ω e) *
        ((MvPolynomial.eval r (labelPoly hT L W e) : integers b) : IterPuiseux b) := by
    simp only [labelPoly, map_sub, map_mul, map_sum, MvPolynomial.eval_C]
    push_cast
    rw [mul_sub, Finset.mul_sum, aeval_scaled, target_eq hT e, monomial_add]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hN : cramerNum a a' z L e f = 0
      · have h0 : labelCoeff hT L W e f = 0 := by simp [labelCoeff, hN]
        rw [hN, map_zero, zero_mul, h0]
        simp
      · have h1 : (labelCoeff hT L W e f : IterPuiseux b) =
            IterPuiseux.monomial b (labelShift ω L W e f) *
              (targetNorm hT (anchorRows z L f) : IterPuiseux b) := by
          simp only [labelCoeff, hN, ne_eq, not_false_eq_true, hκ f hN, and_self, ↓reduceDIte]
          rfl
        have h2 : IterPuiseux.monomial b (polyVec W (anchorDet a a' z L)) *
            IterPuiseux.monomial b (ω e) * IterPuiseux.monomial b (labelShift ω L W e f) =
            IterPuiseux.monomial b (polyVec W (cramerNum a a' z L e f)) *
              IterPuiseux.monomial b (ω (anchorRows z L f)) := by
          have hexp : polyVec W (anchorDet a a' z L) + ω e + labelShift ω L W e f =
              polyVec W (cramerNum a a' z L e f) + ω (anchorRows z L f) := by
            rw [labelShift]; abel
          rw [← monomial_add, ← monomial_add, ← monomial_add, hexp]
        rw [aeval_scaled, target_eq hT (anchorRows z L f), h1]
        linear_combination (-(↑(MvPolynomial.eval r (normPoly W (cramerNum a a' z L e f))) *
          (targetNorm hT (anchorRows z L f) : IterPuiseux b))) * h2
  rw [LabelEquation, ← sub_eq_zero, key, mul_eq_zero, or_iff_right (monomial_ne_zero b _)]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

/-- **The reduced equation**: for independent `W`, when `κ_{ef} = 0` at the column of
the anchor of `e` and `κ_{ef} > 0` at every other column with `D_{ef} ≠ 0`, the normalized equation
at `e` reduces to `g⁰_e c_Δ r^β - g⁰_{j(e)} c_D r^γ`, with `c_Δ r^β`, `c_D r^γ` the lowest terms of
`det M_J` and `D_{e j(e)}`. -/
theorem map_residue_labelPoly (hW : LinearIndependent ℚ W) (hΔ : anchorDet a a' z L ≠ 0)
    {e : LowerPos n} {col : AllowedPos z} (hcol : anchorRows z L col = L.anchor e)
    (hN : cramerNum a a' z L e col ≠ 0) (hκ0 : labelShift ω L W e col = 0)
    (hκ : ∀ f, f ≠ col → cramerNum a a' z L e f ≠ 0 →
      toLex (0 : Fin b → ℚ) < toLex (labelShift ω L W e f)) :
    (labelPoly hT L W e).map (residue b) = torusPoly
      (residue b (targetNorm hT e) *
        (anchorDet a a' z L).coeff (lowExp W (anchorDet a a' z L)))
      (residue b (targetNorm hT (L.anchor e)) *
        (cramerNum a a' z L e col).coeff (lowExp W (cramerNum a a' z L e col)))
      (lowExp W (anchorDet a a' z L)) (lowExp W (cramerNum a a' z L e col)) := by
  have hcoef : labelCoeff hT L W e col = targetNorm hT (L.anchor e) := by
    have h : cramerNum a a' z L e col ≠ 0 ∧
        toLex (0 : Fin b → ℚ) ≤ toLex (labelShift ω L W e col) := ⟨hN, by rw [hκ0]⟩
    unfold labelCoeff
    split_ifs
    apply Subtype.ext
    show IterPuiseux.monomial b (labelShift ω L W e col) *
      (targetNorm hT (anchorRows z L col) : IterPuiseux b) = _
    rw [hκ0, monomial_zero, one_mul, hcol]
  have hzero : ∀ f, f ≠ col → residue b (labelCoeff hT L W e f) = 0 := by
    intro f hf
    by_cases hNf : cramerNum a a' z L e f = 0
    · simp [labelCoeff, hNf]
    · have hpos := hκ f hf hNf
      have h : cramerNum a a' z L e f ≠ 0 ∧
          toLex (0 : Fin b → ℚ) ≤ toLex (labelShift ω L W e f) := ⟨hNf, hpos.le⟩
      unfold labelCoeff
      split_ifs
      rw [map_mul, residue_puiseuxMonomial_pos hpos, zero_mul]
  simp only [labelPoly, map_sub, map_mul, map_sum, MvPolynomial.map_C]
  rw [Finset.sum_eq_single col, map_residue_normPoly hW hΔ, map_residue_normPoly hW hN, hcoef,
    MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, torusPoly]
  · intro f _ hf
    rw [hzero f hf, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ col) h

end Counting
