module

public import SchubertCounting.Paper.CountingMinorCancellationConsistency
public import SchubertCounting.Paper.CountingFormula

/-!
# Consistency of a label from a monomial incidence matrix

Suppose that at the parameters `q = s^Q` of a label `L` (`Q = Q_{ω,L}`, (2.37)) every entry of
`Inc(q)` is an integer times a monomial, `Inc(q)_{p,f} = s^{V_p Q} M_{p,f} s^{-V_f Q}`, and that
`𝓔_p = V_p - V_{a(p)}`. Then `Inc^(q)_{p,a} = C_{p,a} s^{(V_p - V_a) Q}`, where `C = M M_𝒜⁻¹` is
a rational matrix. With the residual values `R_p = ω_p - V_p Q`, the criterion of Lemma 2.42
becomes the finite test that `R_p < R_a` for every anchor `a ≠ a(p)` with `C_{p,a} ≠ 0`.
`isConsistent_of_monomialCert` proves consistency from this test, with `C` given by an integral
matrix `N` and a nonzero scalar `δ` such that `M N = δ C` on the anchor rows.
-/

@[expose] public section

namespace Counting.RankSeven

open Matrix SeriesFields IterPuiseux

variable {n b : ℕ}

/-- `s^{-γ}` is the inverse of `s^γ`. -/
theorem monomial_neg (γ : Fin b → ℚ) : monomial b (-γ) = (monomial b γ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← monomial_add, add_neg_cancel, monomial_zero]

/-- The value of a nonzero rational constant times a monomial is the exponent. -/
theorem val_ratCast_mul_monomial {c : ℚ} (hc : c ≠ 0) (γ : Fin b → ℚ) :
    val b ((c : IterPuiseux b) * monomial b γ) = ((toLex γ : Lex (Fin b → ℚ)) : WithTop _) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hcast : (c : IterPuiseux b) = algebraMap ℂ (IterPuiseux b) (c : ℂ) :=
    (map_ratCast (algebraMap ℂ (IterPuiseux b)) c).symm
  have hne : algebraMap ℂ (IterPuiseux b) (c : ℂ) ≠ 0 := (map_ne_zero _).mpr hc'
  rw [hcast, (val b).map_mul, val_of_ne_zero b hne, valVec_algebraMap b hc', val_monomial]
  rw [toLex_zero, WithTop.coe_zero, zero_add]

/-- `rowVal` is additive in the row. -/
theorem rowVal_add {d : ℕ} (W : Fin d → Fin b → ℚ) (α β : Fin d → ℤ) :
    rowVal W (α + β) = rowVal W α + rowVal W β := by
  simp only [rowVal, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

variable {a a' z : Equiv.Perm (Fin n)}

/-- **Consistency from a monomial certificate.** The incidence matrix at `q = s^Q` has the
monomial form `hM` with exponent rows `V`, the label rows are the differences `V_p - V_{a(p)}`,
`N` inverts the anchor rows of the integral matrix up to the factor `δ`, and the residual
values `R` pass the test of Lemma 2.42 on the support of `M N`. Then `L` is consistent. -/
theorem isConsistent_of_monomialCert {L : Label n (numParams a a' z)} (hL : L.IsLabel z)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω)
    (V : LowerPos n → Fin (numParams a a' z) → ℤ) (M₁ : LowerPos n → AllowedPos z → ℤ)
    (hM : ∀ e f, paramMatrix a a' z (fun i => monomial b (L.values ω i)) e f =
      monomial b (rowVal (L.values ω) (V e)) * (M₁ e f : IterPuiseux b) *
        monomial b (-rowVal (L.values ω) (V f.1)))
    (hRow : ∀ e, L.row e = V e - V (L.anchor e))
    (N : LowerPos n → AllowedPos z → ℤ) (δ : ℤ) (hδ : δ ≠ 0)
    (hInv : ∀ x y, L.anchor x = x → L.anchor y = y →
      ∑ f, M₁ y f * N x f = if y = x then δ else 0)
    (R : LowerPos n → Fin b → ℚ) (hR : ∀ p, R p = ω p - rowVal (L.values ω) (V p))
    (hRoot : ∀ e, ∑ f, M₁ e f * N (L.anchor e) f ≠ 0)
    (hMin : ∀ e x, L.anchor x = x → x ≠ L.anchor e → ∑ f, M₁ e f * N x f ≠ 0 →
      toLex (R e) < toLex (R x)) :
    IsConsistent a a' z ω L := by
  classical
  let q (i : Fin (numParams a a' z)) : (IterPuiseux b) := monomial b (L.values ω i)
  let Δ (p : LowerPos n) : (IterPuiseux b) := monomial b (rowVal (L.values ω) (V p))
  have hΔ (p : LowerPos n) : Δ p ≠ 0 := monomial_ne_zero b _
  let C (e x : LowerPos n) : ℤ := ∑ f, M₁ e f * N x f
  let J := anchorRows z L
  have hJ (j : AllowedPos z) : L.anchor (J j) = J j := anchor_anchorRows hL.card_anchor j
  have hJinj : Function.Injective J := anchorRows_injective hL.card_anchor
  let M := paramMatrix a a' z q
  let B := M.submatrix J id
  let B' : Matrix (AllowedPos z) (AllowedPos z) (IterPuiseux b) := fun f j =>
    Δ f.1 * ((N (J j) f : (IterPuiseux b)) * (δ : (IterPuiseux b))⁻¹) * (Δ (J j))⁻¹
  have hδK : (δ : (IterPuiseux b)) ≠ 0 := by exact_mod_cast hδ
  have hMB (e : LowerPos n) (j : AllowedPos z) :
      (M * B') e j =
        Δ e * (Δ (J j))⁻¹ * ((C e (J j) : (IterPuiseux b)) * (δ : (IterPuiseux b))⁻¹) := by
    rw [Matrix.mul_apply]
    have hterm (f : AllowedPos z) : M e f * B' f j =
        Δ e * (Δ (J j))⁻¹ * (δ : (IterPuiseux b))⁻¹ *
          ((M₁ e f * N (J j) f : ℤ) : (IterPuiseux b)) := by
      change paramMatrix a a' z q e f * B' f j = _
      rw [hM e f, monomial_neg]
      change Δ e * (M₁ e f : (IterPuiseux b)) * (Δ f.1)⁻¹ *
        (Δ f.1 * ((N (J j) f : (IterPuiseux b)) * (δ : (IterPuiseux b))⁻¹) *
          (Δ (J j))⁻¹) = _
      have h1 : (Δ f.1)⁻¹ * Δ f.1 = 1 := inv_mul_cancel₀ (hΔ f.1)
      push_cast
      linear_combination (Δ e * (M₁ e f : (IterPuiseux b)) *
        ((N (J j) f : (IterPuiseux b)) * (δ : (IterPuiseux b))⁻¹) * (Δ (J j))⁻¹) * h1
    rw [Finset.sum_congr rfl fun f _ => hterm f, ← Finset.mul_sum]
    change _ = Δ e * (Δ (J j))⁻¹ *
      (((∑ f, M₁ e f * N (J j) f : ℤ) : (IterPuiseux b)) * (δ : (IterPuiseux b))⁻¹)
    push_cast
    ring
  have hBB : B * B' = 1 := by
    ext j' j
    change (M * B') (J j') j = _
    rw [hMB, Matrix.one_apply]
    simp only [C]
    rw [hInv (J j) (J j') (hJ j) (hJ j')]
    by_cases hjj : j' = j
    · subst hjj
      simp only [ite_true]
      rw [mul_inv_cancel₀ (hΔ _), mul_inv_cancel₀ hδK, one_mul]
    · have hne : J j' ≠ J j := fun h => hjj (hJinj h)
      simp only [hne, hjj, ite_false, Int.cast_zero, zero_mul, mul_zero]
  have hRanchor (e : LowerPos n) : R (L.anchor e) = R e := by
    by_cases he : L.anchor e = e
    · rw [he]
    · have hsplit : rowVal (L.values ω) (V e) =
          rowVal (L.values ω) (L.row e) + rowVal (L.values ω) (V (L.anchor e)) := by
        rw [← rowVal_add, hRow e, sub_add_cancel]
      rw [hR, hR, hsplit, Label.rowVal_values hL ω he]
      abel
  have hT (p : LowerPos n) : valuedTarget ω p.row p.col = monomial b (ω p) := by
    simp only [valuedTarget, p.col_le_row, ↓reduceDIte]
    rfl
  refine isConsistent_of_puiseux_anchorGraph hL ω hω (valuedTarget ω)
    (isValuedTarget_valuedTarget ω) q (fun i => monomial_ne_zero b _)
    (fun i => valVec_monomial b _) ?_
  intro M₀ J₀ B₀ t
  have hB : IsUnit B₀.det := isUnit_det_of_right_inverse hBB
  refine ⟨hB, fun e => ?_⟩
  change val b (((M * B⁻¹) *ᵥ fun j => valuedTarget ω (J j).row (J j).col) e) =
    val b (valuedTarget ω e.row e.col)
  rw [inv_eq_right_inv hBB, hT e, val_monomial]
  let x (j : AllowedPos z) : Fin b → ℚ := (ω e - R e) + R (J j)
  let c (j : AllowedPos z) : ℚ := (C e (J j) : ℚ) / (δ : ℚ)
  have hEntry (j : AllowedPos z) :
      (M * B') e j * valuedTarget ω (J j).row (J j).col =
        (c j : (IterPuiseux b)) * monomial b (x j) := by
    rw [hMB, hT]
    have hx : x j = rowVal (L.values ω) (V e) + -rowVal (L.values ω) (V (J j)) + ω (J j) := by
      simp only [x, hR]
      abel
    rw [hx, monomial_add, monomial_add, monomial_neg]
    simp only [c, Δ]
    push_cast
    ring
  change val b (∑ j, (M * B') e j * valuedTarget ω (J j).row (J j).col) = _
  simp only [hEntry]
  obtain ⟨j₀, hj₀⟩ := exists_anchorRows hL.card_anchor (hL.anchor_anchor e)
  have hc₀ : c j₀ ≠ 0 := by
    change ((∑ f, M₁ e f * N (anchorRows z L j₀) f : ℤ) : ℚ) / (δ : ℚ) ≠ 0
    rw [hj₀]
    exact div_ne_zero (by exact_mod_cast hRoot e) (by exact_mod_cast hδ)
  have hx₀ : x j₀ = ω e := by
    change ω e - R e + R (anchorRows z L j₀) = ω e
    rw [hj₀, hRanchor]
    abel
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hLead : val b ((c j₀ : (IterPuiseux b)) * monomial b (x j₀)) =
      ((toLex (ω e) : Lex (Fin b → ℚ)) : WithTop _) := by
    rw [val_ratCast_mul_monomial hc₀, hx₀]
  rw [(val b).map_add_eq_of_lt_left, hLead]
  rw [hLead]
  refine (val b).map_lt_sum WithTop.coe_ne_top fun j hj => ?_
  have hjne : j ≠ j₀ := Finset.ne_of_mem_erase hj
  by_cases hcj : c j = 0
  · rw [hcj, Rat.cast_zero, zero_mul, (val b).map_zero]
    exact WithTop.coe_lt_top _
  rw [val_ratCast_mul_monomial hcj, WithTop.coe_lt_coe]
  have hC : C e (J j) ≠ 0 := by
    intro h
    apply hcj
    simp only [c, h, Int.cast_zero, zero_div]
  have hxne : J j ≠ L.anchor e := fun h => hjne (hJinj (h.trans hj₀.symm))
  have hlt := hMin e (J j) (hJ j) hxne hC
  have h₁ : toLex (ω e) = toLex (ω e - R e) + toLex (R e) := by
    rw [← toLex_add, sub_add_cancel]
  change toLex (ω e) < toLex (ω e - R e) + toLex (R (J j))
  rw [h₁]
  exact (add_lt_add_iff_left _).2 hlt

end Counting.RankSeven
