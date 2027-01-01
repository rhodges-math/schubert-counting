module

public import SchubertCounting.Paper.CountingGenericDeodharCover

/-! # Upper triangular factors along every prefix of a distinguished word -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- Reading an upper representative along its word gives simultaneous upper
factors at every prefix, starting with the original matrix. -/
theorem exists_deodhar_chart_prefixes (word : List (Fin (n - 1))) (σ : Equiv.Perm (Fin n))
    {A : Matrix (Fin n) (Fin n) K} (hA : InUpperBorel A) :
    ∃ (steps : List DeodharStep) (q : ℕ → K) (B : ℕ → Matrix (Fin n) (Fin n) K),
      steps.length = word.length ∧ DeodharValid σ word steps ∧ DeodharStayNonzero steps q ∧
      B 0 = A ∧ ∀ j, InUpperBorel (B j) ∧
        A * permBlock (wordPerm (word.take j)) =
          deodharProd (word.take j) (steps.take j) q * B j := by
  induction word generalizing σ A with
  | nil =>
    refine ⟨[], fun _ => 1, fun _ => A, rfl, trivial, trivial, rfl, fun j => ⟨hA, ?_⟩⟩
    simp [wordPerm, deodharProd, permBlock_one]
  | cons i word ih =>
    obtain ⟨t, A₁, hA₁, he⟩ := exists_shear_perm_upper i hA
    have hSplit (j : ℕ) : A * permBlock (wordPerm ((i :: word).take (j+1))) =
        shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) *
          (A₁ * permBlock (wordPerm (word.take j))) := by
      rw [List.take_succ_cons, wordPerm_cons, ← permBlock_mul, ← Matrix.mul_assoc, he]
      simp only [Matrix.mul_assoc]
    have hne : σ (letterLeft i) ≠ σ (letterRight i) :=
      fun h => letterLeft_ne_letterRight i (σ.injective h)
    rcases lt_or_gt_of_ne hne with hAsc | hDesc

    · by_cases ht : t = 0
      · obtain ⟨st, q, B, hl, hv, hStay, -, hB⟩ := ih (σ * adjSwap i) hA₁
        refine ⟨.up :: st, q, fun j => if j = 0 then A else B (j-1),
          by simp [hl], ⟨hAsc, hv⟩, hStay, by simp, fun j => ?_⟩
        cases j with
        | zero => simp [hA, wordPerm, deodharProd, permBlock_one]
        | succ j =>
          refine ⟨by simpa using (hB j).1, ?_⟩
          rw [hSplit j, (hB j).2, ht, shear_zero, Matrix.one_mul]
          simp [deodharProd, Matrix.mul_assoc]
      · obtain ⟨D, hD, hDe⟩ := shear_perm_eq_lower_upper i ht
        obtain ⟨st, q, B, hl, hv, hStay, -, hB⟩ := ih σ (hD.mul hA₁)
        have hStay' : DeodharStayNonzero (.stay :: st) (consParam t⁻¹ q) := by
          simpa [DeodharStayNonzero, consParam] using And.intro (inv_ne_zero ht) hStay
        refine ⟨.stay :: st, consParam t⁻¹ q, fun j => if j = 0 then A else B (j-1),
          by simp [hl], ⟨hAsc,hv⟩, hStay', by simp, fun j => ?_⟩
        cases j with
        | zero => simp [hA, wordPerm, deodharProd, permBlock_one]
        | succ j =>
          refine ⟨by simpa using (hB j).1, ?_⟩
          rw [hSplit j, hDe, Matrix.mul_assoc, ← Matrix.mul_assoc D, (hB j).2]
          simp [deodharProd, consParam, Matrix.mul_assoc]
    · obtain ⟨st, q, B, hl, hv, hStay, -, hB⟩ := ih (σ * adjSwap i) hA₁
      have hStay' : DeodharStayNonzero (.down :: st) (consParam t q) := by
        simpa [DeodharStayNonzero, consParam] using hStay
      refine ⟨.down :: st, consParam t q, fun j => if j = 0 then A else B (j-1),
        by simp [hl], ⟨hDesc,hv⟩, hStay', by simp, fun j => ?_⟩
      cases j with
      | zero => simp [hA, wordPerm, deodharProd, permBlock_one]
      | succ j =>
        refine ⟨by simpa using (hB j).1, ?_⟩
        rw [hSplit j, (hB j).2]
        simp [deodharProd, consParam, Matrix.mul_assoc]

private theorem deodharValid_take {word : List (Fin (n - 1))} {steps : List DeodharStep}
    {σ : Equiv.Perm (Fin n)} (h : DeodharValid σ word steps) (j : ℕ) :
    DeodharValid σ (word.take j) (steps.take j) := by
  induction j generalizing σ word steps with
  | zero => trivial
  | succ j ih =>
    cases word with
    | nil => cases steps <;> simp [DeodharValid] at h ⊢
    | cons i w =>
      cases steps with
      | nil => simp [DeodharValid]
      | cons s st =>
        cases s <;> exact ⟨h.1, ih h.2⟩

end Counting
