module

public import SchubertCounting.Paper.CountingTangentChart

/-!
# The tensor of a chart

For a chart `g = factorProd w ch q` with invertible parameters, at every selected letter of which
the shear fixes the suffix flag (`SelStable`), the flag tensor `π_F κ = r₀(g κ) g` pairs with
covectors at `g` as the form `piForm` of its rows, evaluated on the pullbacks `dΦ*`
(`btr_rzero_factorProd`). The proof follows the paper: induction from the right, prepending one
factor at a time with the multiplication formula (`altForm_mul_flag`).

* An omitted letter is the adjacent shear `g = I + E_{cp}(q)`, `c = p + 1`. Its tensor is
  `π_g = S ρ L* - L ρ* S*` (`altForm_shear_eq`). The diagonal directions `L` act on the suffix
  through its rows (`factorProd_mul_apply_diag`), which adds the blocks `ρ ρ_j*` and their
  negative adjoints (`btr_altForm_shear_step`).
* A selected letter contributes `π_{P_{s_i}}`, which pairs to zero because the simple upper
  block space fixes the suffix flag (`btr_altForm_adjSwap`); the rest of the
  tensor is transported with the diagonal indices relabeled by the exchange.
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {n h : ℕ}

/-- Pairing the diagonal blocks of `M` with a list supported at two positions. -/
theorem sum_trace_diag_single_sub (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (c p : Fin n) (a b : Matrix (Fin h) (Fin h) R) :
    ∑ k, (M k k * (Pi.single c a - Pi.single p b : Fin n → Matrix (Fin h) (Fin h) R) k).trace =
      (M c c * a).trace - (M p p * b).trace := by
  simp only [Pi.sub_apply, Matrix.mul_sub, Matrix.trace_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single c (fun k _ hk => by simp [hk]) (by simp)]
    simp
  · rw [Finset.sum_eq_single p (fun k _ hk => by simp [hk]) (by simp)]
    simp

/-- **The prepended shear** for the tensor of a chart: for `g = I + E_{cp}(q)` with
`c = p + 1`, if the diagonal blocks of `η g, η' g` are read from lists `L, L'` (relabeled by
`σ`), then `tr (η' π_g η) = tr (φ'₀ ρ(L)) - tr (φ₀ ρ(L'))` with `φ₀ = q η_{pc}`,
`φ'₀ = q η'_{pc}` and `ρ(l) = l_{σ c} - Ad_q (l_{σ p})`. -/
theorem btr_altForm_shear_step {c p : Fin n} (hadj : (c : ℕ) = p + 1)
    (q : (Matrix (Fin h) (Fin h) R)ˣ) (σ : Equiv.Perm (Fin n))
    (η η' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (L L' : Fin n → Matrix (Fin h) (Fin h) R)
    (hL : ∀ k, (η * shear c p (q : Matrix (Fin h) (Fin h) R)) k k = L (σ k))
    (hL' : ∀ k, (η' * shear c p (q : Matrix (Fin h) (Fin h) R)) k k = L' (σ k)) :
    btr (η' * altForm (shear c p (q : Matrix (Fin h) (Fin h) R)) η) =
      ((q : Matrix (Fin h) (Fin h) R) * η' p c * (L (σ c) - adConj q (L (σ p)))).trace -
        ((q : Matrix (Fin h) (Fin h) R) * η p c * (L' (σ c) - adConj q (L' (σ p)))).trace := by
  have hcp : c ≠ p := fun e => by rw [e] at hadj; omega
  set Q : Matrix (Fin h) (Fin h) R := (q : Matrix (Fin h) (Fin h) R)
  set Q' : Matrix (Fin h) (Fin h) R := (↑q⁻¹ : Matrix (Fin h) (Fin h) R)
  have hQ : Q' * Q = 1 := Units.inv_mul q
  have hL0 := hL
  have hL0' := hL'
  simp only [shear] at hL0 hL0'
  rw [shear, altForm_shear_eq hadj hQ η, hL0, hL0, mul_sub, btr_sub, btr_mul_single,
    ← Matrix.mul_assoc η', btr_mul_diagonal]
  rw [sum_trace_diag_single_sub]
  rw [hL0' c, hL0' p, adConj_apply, adConj_apply]
  have e1 : Q' * (Q * η p c) * Q = η p c * Q := by
    rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
  rw [e1]
  simp only [Matrix.mul_sub, Matrix.trace_sub]
  have t1 : (η' p c * (L (σ c) * Q)).trace = (Q * η' p c * L (σ c)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have t2 : (η' p c * (Q * L (σ p) * Q' * Q)).trace = (Q * η' p c * (Q * L (σ p) * Q')).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have t3 : (L' (σ c) * (Q * η p c)).trace = (Q * η p c * L' (σ c)).trace :=
    Matrix.trace_mul_comm _ _
  have t4 : (L' (σ p) * (η p c * Q)).trace = (Q * η p c * (Q * L' (σ p) * Q')).trace :=
    calc (L' (σ p) * (η p c * Q)).trace = (η p c * Q * L' (σ p)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Q' * Q * (η p c * Q * L' (σ p))).trace := by rw [hQ, Matrix.one_mul]
      _ = (Q * (η p c * Q * L' (σ p)) * Q').trace := by
          rw [Matrix.mul_assoc Q', Matrix.trace_mul_comm Q']
      _ = (Q * η p c * (Q * L' (σ p) * Q')).trace := by simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, t1, t2, t3, t4]

/-- Shifting the parameters of a chart. -/
theorem unitVals_shift (u : ℕ → (Matrix (Fin h) (Fin h) R)ˣ) :
    unitVals (fun j => u (j + 1)) = fun j => unitVals u (j + 1) := rfl

/-- The multiplication formula at a prepended factor `f`:
`r₀(f g κ)(f g) = π_f (g κ) g + f r₀(g κ f) g`. -/
theorem rzero_mul_split (f g κ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    rzero (f * g * κ) * (f * g) = altForm f (g * κ) * g + f * (rzero (g * (κ * f)) * g) := by
  rw [altForm_mul_flag]; abel

/-- **The tensor of a chart** (general form). Let `g = factorProd w ch q` be a chart in forward
product order with invertible parameters `u`, such that the shear at every selected letter fixes the
suffix flag. Then for covectors `κ, κ'` at the flag `g E•`, the flag tensor
`⟨κ', π_F κ⟩ = tr (κ' r₀(g κ) g)` is the tensor with zero diagonal blocks, upper blocks `ρ_i ρ_j*`
(`i < j`) and their negative adjoints, evaluated on the pullbacks `dΦ* κ'` and `dΦ* κ` in right
logarithmic coordinates. The rows may be relabeled by any `σ`. -/
theorem btr_rzero_factorProd (σ : Equiv.Perm (Fin n)) (w : List (Fin (n - 1)))
    (ch : List Bool) (u : ℕ → (Matrix (Fin h) (Fin h) R)ˣ)
    (hstab : SelStable w ch (unitVals u))
    (κ κ' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (hκ : IsStrictUpperTri (κ * factorProd w ch (unitVals u)))
    (hκ' : IsStrictUpperTri (κ' * factorProd w ch (unitVals u))) :
    btr (κ' * (rzero (factorProd w ch (unitVals u) * κ) * factorProd w ch (unitVals u))) =
      piForm (chartRows σ w ch u) (chartPull w ch (unitVals u) κ')
        (chartPull w ch (unitVals u) κ) := by
  induction w generalizing σ ch u κ κ' with
  | nil =>
    simp only [factorProd, Matrix.mul_one, Matrix.one_mul] at hκ hκ' ⊢
    exact btr_rzero_coord hκ hκ'
  | cons i w ih =>
    cases ch with
    | nil =>
      simp only [factorProd, Matrix.mul_one, Matrix.one_mul] at hκ hκ' ⊢
      exact btr_rzero_coord hκ hκ'
    | cons b ch =>
      cases b with
      | true =>
        simp only [factorProd, chartRows, chartPull, SelStable] at hstab hκ hκ' ⊢
        obtain ⟨hst, hstab⟩ := hstab
        rw [rzero_mul_split, mul_add, btr_add, ← Matrix.mul_assoc κ' (permBlock _),
          ih (σ * adjSwap i) ch u hstab _ _ (by rw [Matrix.mul_assoc]; exact hκ)
            (by rw [Matrix.mul_assoc]; exact hκ'), add_eq_right,
          ← Matrix.mul_assoc, btr_mul_comm, ← Matrix.mul_assoc]
        refine btr_altForm_adjSwap i ?_ ?_
        · rw [Matrix.mul_assoc]
          exact mul_apply_eq_zero_of_stable hst (by rw [Matrix.mul_assoc]; exact hκ)
        · rw [Matrix.mul_assoc]
          exact mul_apply_eq_zero_of_stable hst (by rw [Matrix.mul_assoc]; exact hκ')
      | false =>
        simp only [factorProd, chartRows, chartPull, SelStable, piForm, consSeq_zero,
          consSeq_succ_fun] at hstab hκ hκ' ⊢
        set g := factorProd w ch fun j => unitVals u (j + 1)
        set t := shear (letterRight i) (letterLeft i) (unitVals u 0)
        have hκt : IsStrictUpperTri (κ * t * g) := by rw [Matrix.mul_assoc]; exact hκ
        have hκt' : IsStrictUpperTri (κ' * t * g) := by rw [Matrix.mul_assoc]; exact hκ'
        have e := ih σ ch (fun j => u (j + 1)) hstab _ _ hκt hκt'
        rw [unitVals_shift] at e
        have e2 : btr (g * κ' * altForm t (g * κ)) = _ :=
          btr_altForm_shear_step (by simp [letterLeft, letterRight]) (u 0) σ (g * κ) (g * κ')
            _ _ (fun k => by
              rw [Matrix.mul_assoc]
              exact factorProd_mul_apply_diag σ w ch (fun j => u (j + 1)) _ hκt k)
            (fun k => by
              rw [Matrix.mul_assoc]
              exact factorProd_mul_apply_diag σ w ch (fun j => u (j + 1)) _ hκt' k)
        rw [unitVals_shift] at e2
        rw [rzero_mul_split, mul_add, btr_add, ← Matrix.mul_assoc κ' t, e,
          ← Matrix.mul_assoc, btr_mul_comm, ← Matrix.mul_assoc, e2]
        simp only [rowAct, unitVals]
        abel

end Counting
