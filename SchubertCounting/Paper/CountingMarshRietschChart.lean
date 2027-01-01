module

public import SchubertCounting.Paper.CountingMarshRietschFactors

/-! # The Marsh–Rietsch parametrization of an open Richardson variety (Lemma 4.38(i))

Over a division ring `D`, complete flags are represented by invertible matrices modulo right
multiplication by `B⁺` (`MatrixFlag`). For a reduced word `τ = s_{i_1} ⋯ s_{i_ℓ}`, the flags
`G_ℓ E•` given by the distinguished subexpressions for `γ`, with parameters in `Dˣ` at the
omissions and in `D` at the descents, are exactly the flags of `R°_{γ,τ}`, each once
(`marshRietsch_chart_bijOn`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA MarshRietsch

variable {n : ℕ} {D : Type*} [DivisionRing D] {word : List (Fin (n - 1))}
local notation "cs" => permutationCoxeterSystem n

/-- Two matrices represent the same flag: `Y = X B` with `B ∈ B⁺`. -/
def SameFlag (X Y : Matrix (Fin n) (Fin n) D) : Prop := ∃ B, InUpperBorel B ∧ Y = X * B

/-- Representing the same flag is an equivalence relation. -/
def matrixFlagSetoid (n : ℕ) (D : Type*) [DivisionRing D] :
    Setoid (Matrix (Fin n) (Fin n) D) where
  r := SameFlag
  iseqv := by
    refine ⟨fun X => ⟨1, inUpperBorel_one, (Matrix.mul_one X).symm⟩, ?_, ?_⟩
    · rintro X Y ⟨B, hB, rfl⟩
      obtain ⟨C, hC, -, hBC⟩ := hB.exists_inv
      exact ⟨C, hC, by rw [Matrix.mul_assoc, hBC, Matrix.mul_one]⟩
    · rintro X Y Z ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩
      exact ⟨B * C, hB.mul hC, Matrix.mul_assoc _ _ _⟩

/-- Complete flags over `D`, represented by matrices `X` (the flag `X E•`) modulo `B⁺`. -/
abbrev MatrixFlag (n : ℕ) (D : Type*) [DivisionRing D] := Quotient (matrixFlagSetoid n D)

/-- The flags of the open Richardson variety `R°_{γ,τ} = B⁻P_γE• ∩ B⁺P_τE•`. -/
def richardsonFlagSet (τ γ : Equiv.Perm (Fin n)) : Set (MatrixFlag n D) :=
  {F | ∃ X, InRichardson τ γ X ∧ Quotient.mk _ X = F}

/-- The choices of Lemma 4.38: a distinguished subexpression of the word for `γ`, a parameter
in `Dˣ` at each omission and a parameter in `D` at each descent. -/
def MarshRietschData (D : Type*) [DivisionRing D] (word : List (Fin (n - 1)))
    (γ : Equiv.Perm (Fin n)) :=
  Σ e : {e : Subexpression word // IsDistinguished cs e ∧ e.prefixProd cs word.length = γ},
    (subexprOmissions e.1 → Dˣ) × (subexprDescents e.1 → D)

namespace MarshRietsch

/-- Positional parameters that are nonzero at the `stay` positions give listed parameters
that are nonzero at the omissions. -/
theorem stayNonzero_compressParams {steps : List DeodharStep} {p : ℕ → D}
    (h : ∀ k (hk : k < steps.length), steps[k] = .stay → p k ≠ 0) :
    DeodharStayNonzero steps (compressParams steps p) := by
  induction steps generalizing p with
  | nil => trivial
  | cons s steps ih =>
    have h' : ∀ k (hk : k < steps.length), steps[k] = .stay → p (k + 1) ≠ 0 :=
      fun k hk hs => h (k + 1) (by simpa using hk) hs
    cases s with
    | up => exact ih h'
    | stay =>
      refine ⟨by simpa [compressParams] using h 0 (by simp) rfl, ?_⟩
      simpa [compressParams] using ih h'
    | down => simpa [DeodharStayNonzero, compressParams] using ih h'

/-- Listed parameters that are nonzero at the omissions place nonzero parameters at the
`stay` positions. -/
theorem expandParams_ne_zero {steps : List DeodharStep} {q : ℕ → D}
    (h : DeodharStayNonzero steps q) (k : ℕ) (hk : k < steps.length)
    (hs : steps[k] = .stay) : expandParams steps q k ≠ 0 := by
  induction steps generalizing q k with
  | nil => simp at hk
  | cons s steps ih =>
    cases k with
    | zero =>
      cases s with
      | up => simp at hs
      | stay => simpa [expandParams] using h.1
      | down => simp at hs
    | succ k =>
      have hk' : k < steps.length := by simpa using hk
      cases s with
      | up => simpa [expandParams] using ih h k hk' hs
      | stay => simpa [expandParams] using ih h.2 k hk' hs
      | down => simpa [expandParams] using ih h k hk' hs

/-- A positional product depends only on the parameters away from the `up` positions. -/
theorem positionProd_congr (word : List (Fin (n - 1))) {steps : List DeodharStep}
    {p p' : ℕ → D} (h : ∀ k (hk : k < steps.length), steps[k] ≠ .up → p k = p' k) :
    positionProd word steps p = positionProd word steps p' := by
  induction word generalizing steps p p' with
  | nil => rfl
  | cons i word ih =>
    cases steps with
    | nil => rfl
    | cons s steps =>
      have h' : ∀ k (hk : k < steps.length), steps[k] ≠ .up → p (k + 1) = p' (k + 1) :=
        fun k hk hs => h (k + 1) (by simpa using hk) hs
      rw [positionProd, positionProd, ih h']
      cases s with
      | up => rfl
      | stay => rw [h 0 (by simp) (by simp)]
      | down => rw [h 0 (by simp) (by simp)]

end MarshRietsch

/-- At an omission the step is `stay` and the parameter is `q_j`. -/
theorem marshRietsch_at_omission (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) {j : Fin word.length} (h : j ∈ subexprOmissions e) :
    (subexprSteps e)[j.val]'(by rw [length_subexprSteps]; exact j.isLt) = .stay ∧
      marshRietschParams e q c j.val = q ⟨j, h⟩ := by
  refine ⟨by rw [getElem_subexprSteps]; simp [h], ?_⟩
  have hj : (⟨j.val, j.isLt⟩ : Fin word.length) = j := rfl
  simp only [marshRietschParams, j.isLt, hj, h, ↓reduceDIte]

/-- At a descent of a distinguished subexpression the step is `down` and the parameter is
`c_j`. -/
theorem marshRietsch_at_descent (e : Subexpression word) (hd : IsDistinguished cs e)
    (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) {j : Fin word.length}
    (h : j ∈ subexprDescents e) :
    (subexprSteps e)[j.val]'(by rw [length_subexprSteps]; exact j.isLt) = .down ∧
      marshRietschParams e q c j.val = c ⟨j, h⟩ := by
  have hs := (isDistinguished_iff_selects_descents e).mp hd j h
  have hno : j ∉ subexprOmissions e := by simp [subexprOmissions, hs]
  have hneg := mem_negativeSteps_of_descent e hd h
  refine ⟨by rw [getElem_subexprSteps]; simp [hno, hneg], ?_⟩
  have hj : (⟨j.val, j.isLt⟩ : Fin word.length) = j := rfl
  simp only [marshRietschParams, j.isLt, hj, hno, h, ↓reduceDIte]

/-- The steps of a distinguished subexpression with positional parameters nonzero at the
omissions satisfy the hypotheses of the Deodhar product lemmas. -/
theorem marshRietsch_stayNonzero (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) :
    DeodharStayNonzero (subexprSteps e)
      (compressParams (subexprSteps e) (marshRietschParams e q c)) := by
  refine stayNonzero_compressParams fun k hk hs => ?_
  have hk' : k < word.length := by rwa [length_subexprSteps] at hk
  have hom : (⟨k, hk'⟩ : Fin word.length) ∈ subexprOmissions e := by
    have h := getElem_subexprSteps e ⟨k, hk'⟩
    change (subexprSteps e)[k] = _ at h
    rw [hs] at h
    by_contra hno
    simp only [hno, ↓reduceIte] at h
    split_ifs at h
  rw [(marshRietsch_at_omission e q c hom).2]
  exact Units.ne_zero _

/-- The full prefix product is the Deodhar product along the steps of the subexpression. -/
theorem marshRietschPrefix_length (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) :
    marshRietschPrefix e q c word.length = deodharProd word (subexprSteps e)
      (compressParams (subexprSteps e) (marshRietschParams e q c)) := by
  rw [marshRietschPrefix_eq_deodharProd, List.take_length,
    List.take_of_length_le (le_of_eq (length_subexprSteps e))]

/-- Each prefix product is `L_j P_{γ_(j)}` with `L_j` lower unitriangular. -/
theorem marshRietschPrefix_lower (e : Subexpression word) (hd : IsDistinguished cs e)
    (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) (j : ℕ) :
    ∃ L, IsLowerUni L ∧ marshRietschPrefix e q c j = L * permBlock (e.prefixProd cs j) := by
  set Q := compressParams (subexprSteps e) (marshRietschParams e q c)
  have hv := (isDistinguished_iff_deodharValid e).mp hd
  have h := permBlock_mul_deodharProd (Q := D) 1 (word.take j) ((subexprSteps e).take j) Q
  rw [permBlock_one, Matrix.one_mul, one_mul, deodharPerm_take_stepsFrom] at h
  exact ⟨_, isLowerUni_deodharLower (deodharValid_take hv j) Q,
    (marshRietschPrefix_eq_deodharProd e q c j).trans h⟩

/-- The flag `G_ℓ E•` of a distinguished subexpression lies in `R°_{γ_(ℓ),τ}`. -/
theorem inRichardson_marshRietschPrefix (hred : (cs).IsReduced word) (e : Subexpression word)
    (hd : IsDistinguished cs e) (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) :
    InRichardson (wordPerm word) (e.prefixProd cs word.length)
      (marshRietschPrefix e q c word.length) := by
  refine ⟨?_, ?_⟩
  · rw [marshRietschPrefix_length]
    exact inUpperOrbit_deodharProd (length_subexprSteps e) (marshRietsch_stayNonzero e q c)
      (leftAscents_of_isReduced hred)
  · obtain ⟨L, hL, h⟩ := marshRietschPrefix_lower e hd q c word.length
    exact ⟨L, 1, hL, inUpperBorel_one, by rw [h, Matrix.mul_one]⟩

end Counting
