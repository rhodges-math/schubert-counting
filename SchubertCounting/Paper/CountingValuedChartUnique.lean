module

public import SchubertCounting.Paper.CountingValuedChartUniqueHead

/-! # Uniqueness of a distinguished chart path over a division ring -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [DivisionRing K]

private def stepCount : DeodharStep → ℕ
  | .up => 0
  | .stay | .down => 1

private def stepFactor (i : Fin (n - 1)) (s : DeodharStep) (q : K) :
    Matrix (Fin n) (Fin n) K :=
  match s with
  | .up => permBlock (adjSwap i)
  | .stay => shear (letterRight i) (letterLeft i) q
  | .down => shear (letterLeft i) (letterRight i) q * permBlock (adjSwap i)

private def upperParameter (s : DeodharStep) (q : K) : K :=
  match s with
  | .up => 0
  | .stay => q⁻¹
  | .down => q

private def stepPivot (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (s : DeodharStep) :
    Equiv.Perm (Fin n) :=
  match s with
  | .stay => σ
  | .up | .down => σ * adjSwap i

private theorem deodharProd_cons (i : Fin (n - 1)) (word : List (Fin (n - 1)))
    (step : DeodharStep) (steps : List DeodharStep) (q : ℕ → K) :
    deodharProd (i :: word) (step :: steps) q =
      stepFactor i step (q 0) * deodharProd word steps (fun j => q (j + stepCount step)) := by
  cases step <;> rfl

private theorem deodharCount_cons (s : DeodharStep) (steps : List DeodharStep) :
    deodharCount (s :: steps) = stepCount s + deodharCount steps := by
  cases s <;> simp [deodharCount, stepCount, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

private theorem stepFactor_decomposition (i : Fin (n - 1)) (step : DeodharStep) (t : K)
    (hStay : step = .stay → t ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin n) K, InUpperBorel B ∧
      stepFactor i step t =
        shear (letterLeft i) (letterRight i) (upperParameter step t) *
          permBlock (adjSwap i) * B := by
  cases step with
  | up => exact ⟨1, inUpperBorel_one, by simp [stepFactor, upperParameter, shear_zero]⟩
  | stay =>
    have hu := (hStay rfl).isUnit
    let D := permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) (-t⁻¹) *
      shear (letterRight i) (letterLeft i) t
    have hD : InUpperBorel D := by
      simpa only [D, Units.val_inv_eq_inv_val, IsUnit.unit_spec] using inUpperBorel_swap_shears i hu
    refine ⟨D, hD, ?_⟩
    symm
    simp only [D, stepFactor, upperParameter, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (shear _ _ _) (permBlock _) (permBlock _),
      permBlock_adjSwap_mul_self, Matrix.mul_one, shear_mul_shear (letterLeft_ne_letterRight i),
      add_neg_cancel, shear_zero, Matrix.one_mul]
  | down => exact ⟨1, inUpperBorel_one, by simp [stepFactor, upperParameter]⟩

private theorem stepFactor_hasLeftInverse (i : Fin (n - 1)) (s : DeodharStep) (t : K) :
    ∃ F : Matrix (Fin n) (Fin n) K, F * stepFactor i s t = 1 := by
  cases s with
  | up => exact ⟨permBlock (adjSwap i), permBlock_adjSwap_mul_self i⟩
  | stay =>
    refine ⟨shear (letterRight i) (letterLeft i) (-t), ?_⟩
    rw [stepFactor, shear_mul_shear (letterLeft_ne_letterRight i).symm, neg_add_cancel, shear_zero]
  | down =>
    refine ⟨permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) (-t), ?_⟩
    rw [stepFactor, ← Matrix.mul_assoc, Matrix.mul_assoc (permBlock _),
      shear_mul_shear (letterLeft_ne_letterRight i), neg_add_cancel, shear_zero, Matrix.mul_one,
      permBlock_adjSwap_mul_self]

private theorem step_eq_of_upperParameter {σ : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    {word : List (Fin (n - 1))} {s s' : DeodharStep} {steps steps' : List DeodharStep}
    {t t' : K} (hs : DeodharValid σ (i :: word) (s :: steps))
    (hs' : DeodharValid σ (i :: word) (s' :: steps'))
    (hn : s = .stay → t ≠ 0) (hn' : s' = .stay → t' ≠ 0)
    (he : upperParameter s t = upperParameter s' t') :
    s = s' ∧ (stepCount s = 1 → t = t') := by
  cases s <;> cases s'
  · exact ⟨rfl, fun h => (Nat.zero_ne_one h).elim⟩
  · exact ((inv_ne_zero (hn' rfl)) he.symm).elim
  · exact (lt_asymm hs.1 hs'.1).elim
  · exact ((inv_ne_zero (hn rfl)) he).elim
  · exact ⟨rfl, fun _ => inv_injective he⟩
  · exact (lt_asymm hs.1 hs'.1).elim
  · exact (lt_asymm hs.1 hs'.1).elim
  · exact (lt_asymm hs.1 hs'.1).elim
  · exact ⟨rfl, fun _ => he⟩

/-- Two distinguished paths starting at the same lower pivot and giving the same flag
have the same steps and all the same coefficients used in the product. -/
theorem deodharProd_path_unique (word : List (Fin (n - 1))) (hasc : LeftAscents word)
    (σ : Equiv.Perm (Fin n)) {steps steps' : List DeodharStep} {q q' : ℕ → K}
    (hlen : steps.length = word.length) (hlen' : steps'.length = word.length)
    (hValid : DeodharValid σ word steps) (hValid' : DeodharValid σ word steps')
    (hStay : DeodharStayNonzero steps q) (hStay' : DeodharStayNonzero steps' q')
    {C : Matrix (Fin n) (Fin n) K} (hC : InUpperBorel C)
    (he : deodharProd word steps q * C = deodharProd word steps' q') :
    steps = steps' ∧ ∀ j < deodharCount steps, q j = q' j := by
  induction word generalizing σ steps steps' q q' with
  | nil =>
    have hs : steps = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    have ht : steps' = [] := List.length_eq_zero_iff.mp (by simpa using hlen')
    subst steps steps'
    exact ⟨rfl, fun _ hj => by simp [deodharCount] at hj⟩
  | cons i word ih =>
    obtain ⟨hτ, hAsc⟩ := hasc
    cases steps with
    | nil => simp at hlen
    | cons s steps =>
      cases steps' with
      | nil => simp at hlen'
      | cons s' steps' =>
        have hlen₁ : steps.length = word.length := by simpa using hlen
        have hlen₂ : steps'.length = word.length := by simpa using hlen'
        let Q (j : ℕ) := q (j + stepCount s)
        let Q' (j : ℕ) := q' (j + stepCount s')
        have h1 : DeodharStayNonzero steps Q := by
          cases s with
          | up | down => exact hStay
          | stay => exact hStay.2
        have h2 : DeodharStayNonzero steps' Q' := by
          cases s' with
          | up | down => exact hStay'
          | stay => exact hStay'.2
        have hN (hs : s = .stay) : q 0 ≠ 0 := by subst s; exact hStay.1
        have hN' (hs : s' = .stay) : q' 0 ≠ 0 := by subst s'; exact hStay'.1
        let Y := deodharProd word steps Q
        let Y' := deodharProd word steps' Q'
        have hY : InUpperOrbit (wordPerm word) Y := inUpperOrbit_deodharProd hlen₁ h1 hAsc
        have hY' : InUpperOrbit (wordPerm word) Y' := inUpperOrbit_deodharProd hlen₂ h2 hAsc
        have he' : stepFactor i s (q 0) * Y * C = stepFactor i s' (q' 0) * Y' := by
          simpa only [Y, Y', Q, Q', deodharProd_cons] using he
        obtain ⟨B, hB, hBf⟩ := stepFactor_decomposition i s (q 0) hN
        obtain ⟨B', hB', hBf'⟩ := stepFactor_decomposition i s' (q' 0) hN'
        have ht := firstShearParameter_eq i hτ (hY.upper_mul_left hB) (hY'.upper_mul_left hB')
          hC (by simpa only [hBf, hBf', Matrix.mul_assoc] using he')
        obtain ⟨hs, hcoeff⟩ := step_eq_of_upperParameter hValid hValid' hN hN' ht
        subst s'
        have hfactor : stepFactor i s (q 0) = stepFactor i s (q' 0) := by
          cases s
          · rfl
          · rw [hcoeff rfl]
          · rw [hcoeff rfl]
        have hTail : Y * C = Y' := by
          rw [← hfactor] at he'
          obtain ⟨Z, hZ⟩ := stepFactor_hasLeftInverse i s (q 0)
          have hCancel (M : Matrix (Fin n) (Fin n) K) : Z * (stepFactor i s (q 0) * M) = M := by
            rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
          calc
            Y * C = Z * (stepFactor i s (q 0) * Y * C) := by rw [← Matrix.mul_assoc, hCancel]
            _ = Z * (stepFactor i s (q 0) * Y') := by rw [he']
            _ = Y' := hCancel Y'
        have hv₁ : DeodharValid (stepPivot σ i s) word steps := by cases s <;> exact hValid.2
        have hv₂ : DeodharValid (stepPivot σ i s) word steps' := by cases s <;> exact hValid'.2
        obtain ⟨hsteps, hparams⟩ := ih hAsc (stepPivot σ i s) hlen₁ hlen₂ hv₁ hv₂ h1 h2 hTail
        refine ⟨congrArg (List.cons s) hsteps, fun j hj => ?_⟩
        rw [deodharCount_cons] at hj
        by_cases h : j < stepCount s
        · have hLe : stepCount s ≤ 1 := by cases s <;> decide
          have h0 : j = 0 := by omega
          rw [h0]
          exact hcoeff (by omega)
        · have hlt : j - stepCount s < deodharCount steps := by omega
          have hh := hparams _ hlt
          change q ((j - stepCount s) + stepCount s) = q' ((j - stepCount s) + stepCount s) at hh
          rwa [Nat.sub_add_cancel (Nat.le_of_not_gt h)] at hh

/-- A flag determines all the steps and all the used coefficients of its distinguished path. -/
theorem DeodharPath.params_eq {a z : Equiv.Perm (Fin n)} (p p' : DeodharPath K a z)
    {C : Matrix (Fin n) (Fin n) K} (hC : InUpperBorel C) (he : p.repr * C = p'.repr) :
    p.steps = p'.steps ∧ ∀ j < deodharCount p.steps, p.coeff j = p'.coeff j :=
  deodharProd_path_unique (insertionWord a) (leftAscents_of_isReduced (isReduced_insertionWord a))
    1 p.steps_length p'.steps_length p.valid p'.valid p.staysNe p'.staysNe hC he

end Counting
