module

public import SchubertCounting.Paper.CountingTensorExpressionIdentity
public import SchubertCounting.Paper.CountingTensorPencilRepeat

/-! # Common divisible sizes for rational evaluations

Keep the defining squares of all inverse nodes full at each componentwise
multiple. Including the inverse of a nonzero scalar expression guarantees
that its output is an invertible matrix at the same sizes.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {k : Type} [Field k] [Finite k] {g r : ℕ} {J : Type} [Fintype J]

/-- A fixed finite family is defined at every generic size divisible by a common pair. -/
theorem exists_twoGroup_defined_multiples (e : J → RatExpr k (Fin g ⊕ Fin r))
    (he : ∀ j, ∃ x, (e j).Eval TwoGroupField.const TwoGroupField.letter x) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ u v : ℕ,
      ∀ j, ∃ y, (e j).Eval (algebraMap k _)
        (tensorGenericLetters k (Fin g) (Fin r) (a * u) (b * v)) y := by
  classical
  let D := TwoGroupField k (Fin g) (Fin r)
  let _ : Algebra k D := TwoGroupField.algebra
  let f : (Σ j, Fin (invNodes (e j)).length) → RatExpr k (Fin g ⊕ Fin r) :=
    fun p => (invNodes (e p.1)).get p.2
  let C := fun p => RatExpr.pen (.inv (f p))
  have hC : ∀ p, IsUnit (evalDivisionPencil TwoGroupField.const (C p) TwoGroupField.letter) := by
    intro p
    obtain ⟨x, hx⟩ := he p.1
    change IsUnit ((RatExpr.inv (f p)).sysMat (TwoGroupField.letter : _ → D))
    exact isUnit_sysMat_of_eval _ hx (f p) (List.get_mem _ _)
  obtain ⟨a, b, ha, hb, hB⟩ := exists_full_twoGroupTensor_multiples C hC
  refine ⟨a, b, ha, hb, fun u v j => exists_evalR_of_invNodes kerCrit_indexMatrix _ fun l hl => ?_⟩
  obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hl
  exact (hB u v ⟨j, t⟩).map (Matrix.compRingEquiv _ _ _).symm.toRingHom

/-- A finite list of coefficients has common divisible generic sizes preserving zero coefficients
and mapping every nonzero coefficient to a unit. -/
theorem exists_twoGroup_coeff_multiples
    (x : J → TwoGroupField k (Fin g) (Fin r)) :
    ∃ (e : J → RatExpr k (Fin g ⊕ Fin r)) (a b : ℕ),
      (∀ j, (e j).Eval TwoGroupField.const TwoGroupField.letter (x j)) ∧
      0 < a ∧ 0 < b ∧ ∀ u v : ℕ, ∀ j, ∃ y,
        (e j).Eval (algebraMap k _) (tensorGenericLetters k (Fin g) (Fin r) (a * u) (b * v)) y ∧
        (x j = 0 → y = 0) ∧ (x j ≠ 0 → IsUnit y) := by
  classical
  choose e he using fun j => twoGroup_exists_rational (x j)
  let test := fun j => if x j = 0 then e j else (e j).inv
  have hTest (j : J) : ∃ t, (test j).Eval TwoGroupField.const TwoGroupField.letter t := by
    by_cases h : x j = 0
    · exact ⟨x j, by simpa only [test, ite_eq_left h] using he j⟩
    · exact ⟨(x j)⁻¹, by
        simpa only [test, ite_eq_right h] using (he j).inv (mul_inv_cancel₀ h) (inv_mul_cancel₀ h)⟩
  obtain ⟨a, b, ha, hb, hPoint⟩ := exists_twoGroup_defined_multiples test hTest
  refine ⟨e, a, b, he, ha, hb, fun u v j => ?_⟩
  obtain ⟨y, hy⟩ := hPoint u v j
  by_cases h : x j = 0
  · simp only [test, ite_eq_left h] at hy
    have he' := he j
    rw [h] at he'
    let K := TensorGenField k (Fin g) (Fin r) (a * u) (b * v)
    let U := fun i => (tensorPolyFirst k (Fin g) (Fin r) (a * u) (b * v) i).map (algebraMap _ K)
    let V := fun i => (tensorPolySecond k (Fin g) (Fin r) (a * u) (b * v) i).map (algebraMap _ K)
    have hz : (.const (0 : k) : RatExpr k (Fin g ⊕ Fin r)).Eval
        (algebraMap k _) (tensorLetters U V) 0 := by
      simpa only [map_zero] using
        RatExpr.Eval.const (c := algebraMap k _) (X := tensorLetters U V) (0 : k)
    let D : Type := TwoGroupField k (Fin g) (Fin r)
    let φ : k →+* D := TwoGroupField.const
    let Z : Fin g ⊕ Fin r → D := TwoGroupField.letter
    have h₀ : RatExpr.Eval φ Z (.const (0 : k)) (0 : D) :=
      φ.map_zero ▸ RatExpr.Eval.const (c := φ) (X := Z) 0
    exact ⟨y, hy, fun _ => twoGroup_rational_identity he' h₀ U V hy hz, fun hn => (hn h).elim⟩
  · simp only [test, ite_eq_right h] at hy
    cases hy with
    | inv hY h₁ h₂ =>
      exact ⟨_, hY, fun hz => (h hz).elim, fun _ => ⟨⟨_, _, h₁, h₂⟩, rfl⟩⟩

end

end Counting
