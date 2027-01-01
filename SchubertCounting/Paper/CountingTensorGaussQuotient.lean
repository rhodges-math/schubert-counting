module

public import SchubertCounting.Paper.CountingTensorGaussLeading

/-! # A full leading coefficient for a cleared fraction

If the numerator and denominator both have full first coefficient matrices, a
cleared identity determines the lower value and first coefficient of their
right quotient.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix Multiplicative

noncomputable section

variable {Γ K n : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field K] [Fintype n] [DecidableEq n]

local notation "L" => MNSeries (Multiplicative Γ) K

omit [Fintype n] [DecidableEq n] in
private theorem coeff_mul_at_lower {f g : L} {p q : Γ}
    (hf : (p : WithTop Γ) ≤ leadingVal f) (hg : (q : WithTop Γ) ≤ leadingVal g) :
    (f * g).coeff (ofAdd (p + q)) = f.coeff (ofAdd p) * g.coeff (ofAdd q) := by
  rw [coeff_mul, finsum_eq_single _ (ofAdd p)]
  · have he : (ofAdd p)⁻¹ * ofAdd (p + q) = ofAdd q := by
      change ofAdd (-p + (p + q)) = ofAdd q
      rw [← add_assoc, neg_add_cancel, zero_add]
    rw [he]
  · intro j hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h' : j.toAdd < p := hlt
      rw [coeff_vanish_below hf h', zero_mul]
    · have h' : (j⁻¹ * ofAdd (p + q)).toAdd < q := by
        have h : p < j.toAdd := hgt
        change -j.toAdd + (p + q) < q
        have hp := add_lt_add_right (neg_lt_neg h) p
        rw [add_neg_cancel] at hp
        calc
          -j.toAdd + (p + q) = q + (p + -j.toAdd) := by ac_rfl
          _ < q + 0 := add_lt_add_right hp q
          _ = q := add_zero _
      rw [coeff_vanish_below hg h', mul_zero]

omit [DecidableEq n] in
private theorem coeff_matrix_mul_lower (A B : Matrix n n L) {p q : Γ}
    (hA : ∀ i j, (p : WithTop Γ) ≤ leadingVal (A i j))
    (hB : ∀ i j, (q : WithTop Γ) ≤ leadingVal (B i j)) :
    (A * B).map (fun f : L => f.coeff (ofAdd (p + q))) =
      A.map (fun f : L => f.coeff (ofAdd p)) * B.map (fun f : L => f.coeff (ofAdd q)) := by
  refine Matrix.ext fun i j => ?_
  change MNSeries.coeffHom (ofAdd (p + q)) (∑ l, A i l * B l j) =
    ∑ l, (A i l).coeff (ofAdd p) * (B l j).coeff (ofAdd q)
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => coeff_mul_at_lower (hA i l) (hB l j)

/-- A cleared right fraction with full first coefficients has a full first coefficient at the
difference of the numerator and denominator values. -/
theorem fullCoeff_of_mul_eq (A B C : Matrix n n L) (h : C * B = A) (p q : Γ)
    (hA : ∀ i j, (p : WithTop Γ) ≤ leadingVal (A i j))
    (hB : ∀ i j, (q : WithTop Γ) ≤ leadingVal (B i j))
    (hA₀ : IsUnit (A.map (fun f : L => f.coeff (ofAdd p))))
    (hB₀ : IsUnit (B.map (fun f : L => f.coeff (ofAdd q)))) :
    (∀ i j, ((p - q : Γ) : WithTop Γ) ≤ leadingVal (C i j)) ∧
      IsUnit (C.map (fun f : L => f.coeff (ofAdd (p - q)))) := by
  classical
  obtain ⟨U, hU⟩ := hB₀
  have hC : ∀ i j, ((p - q : Γ) : WithTop Γ) ≤ leadingVal (C i j) := by
    by_contra! hn
    obtain ⟨i, j, hij⟩ := hn
    let F := fun x : n × n => leadingVal (C x.1 x.2)
    obtain ⟨x, hx, hmin⟩ := (Finset.univ : Finset (n × n)).exists_min_image F ⟨(i, j), by simp⟩
    have hlt : F x < ((p - q : Γ) : WithTop Γ) := (hmin (i, j) (Finset.mem_univ _)).trans_lt hij
    have hCne : C x.1 x.2 ≠ 0 := by
      intro h0
      exact (not_lt_of_ge le_top) (by simpa only [F, h0, leadingVal.map_zero] using hlt)
    let δ := (C x.1 x.2).order.toAdd
    have hδ : F x = (δ : WithTop Γ) := leadingVal_apply_of_ne hCne
    have hδC (i' j' : n) : (δ : WithTop Γ) ≤ leadingVal (C i' j') :=
      hδ.symm.trans_le (hmin (i', j') (Finset.mem_univ _))
    have hδp : δ + q < p := lt_sub_iff_add_lt.mp (WithTop.coe_lt_coe.mp (hδ.symm ▸ hlt))
    have heq := coeff_matrix_mul_lower C B hδC hB
    have hAz : A.map (fun f : L => f.coeff (ofAdd (δ + q))) = 0 :=
      Matrix.ext fun i' j' => coeff_vanish_below (hA i' j') hδp
    rw [h, hAz, ← hU] at heq
    have hCz : C.map (fun f : L => f.coeff (ofAdd δ)) = 0 := by
      have he := congrArg (fun M : Matrix n n K => M * (↑(U⁻¹) : Matrix n n K)) heq.symm
      simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.zero_mul] using he
    exact order_mem_support hCne (congrFun (congrFun hCz x.1) x.2)
  have heq := coeff_matrix_mul_lower C B hC hB
  rw [h, sub_add_cancel, ← hU] at heq
  have hC₀ : C.map (fun f : L => f.coeff (ofAdd (p - q))) =
      A.map (fun f : L => f.coeff (ofAdd p)) * (↑(U⁻¹) : Matrix n n K) := by
    have he := congrArg (fun M : Matrix n n K => M * (↑(U⁻¹) : Matrix n n K)) heq.symm
    simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using he
  exact ⟨hC, hC₀.symm ▸ hA₀.mul (U⁻¹).isUnit⟩

/-- The determinant value of a cleared right fraction is its size times the difference of the
numerator and denominator first values, when their first coefficient matrices are full. -/
theorem leadingVal_det_of_mul_eq (A B C : Matrix n n L) (h : C * B = A) (p q : Γ)
    (hA : ∀ i j, (p : WithTop Γ) ≤ leadingVal (A i j))
    (hB : ∀ i j, (q : WithTop Γ) ≤ leadingVal (B i j))
    (hA₀ : IsUnit (A.map (fun f : L => f.coeff (ofAdd p))))
    (hB₀ : IsUnit (B.map (fun f : L => f.coeff (ofAdd q)))) :
    leadingVal (centralSeriesDet C) = (Fintype.card n • (p - q) : Γ) := by
  obtain ⟨h₁, h₂⟩ := fullCoeff_of_mul_eq A B C h p q hA hB hA₀ hB₀
  exact leadingVal_centralSeriesDet_of_full C (p - q) h₁ h₂

end

end Counting.GaussSeries
