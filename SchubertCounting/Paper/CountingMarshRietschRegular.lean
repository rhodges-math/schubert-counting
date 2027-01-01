module

public import SchubertCounting.Paper.CountingMarshRietschDeodhar

/-! # The Marsh–Rietsch map is polynomial with a regular inverse (Construction 2.22)

Construction 2.22 identifies `(𝕜^×)^{J°} × 𝕜^{J⁻}` with the Deodhar component. Besides the
bijection on points (`marshRietsch_deodharComponent`), this file shows both directions are
given by formulas:
* the entries of `G_ℓ = g_1 ⋯ g_ℓ` are fixed polynomials in the parameters
  (`marshRietschPolyMatrix`): over a field `K`, `G_ℓ` is the evaluation of the product of the
  factors with the parameters replaced by variables;
* conversely, write a flag of the component as `A P_τ E•` with `A ∈ B⁺`. Put `B_0 = A` and
  `B_{j+1} = g_j⁻¹ B_j P_{s_{i_j}}`, where `g_j` has the parameter read from `B_j`:
  `q_j = (B_j)_{i_j+1,i_j+1} (B_j)_{i_j,i_j+1}⁻¹` at an omission and
  `c_j = (B_j)_{i_j,i_j+1} (B_j)_{i_j+1,i_j+1}⁻¹` at a descent (Lemma 4.38(ii)). These are
  rational expressions in the entries of `A` whose denominators do not vanish on the component
  (`recoverParam`, `marshRietsch_recover`), for every choice of `A`.

Positions `j` and letters are counted from `0`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA MarshRietsch

variable {n : ℕ} {word : List (Fin (n - 1))}
local notation "cs" => permutationCoxeterSystem n

namespace MarshRietsch

section Ring

variable {R : Type*} [Ring R]

/-- The factor `g_j` of a step with parameter `t` in any ring: `P_{s_i}`, `y_i(t)` or
`x_i(t) P_{s_i}`. -/
def ringStepMatrix (i : Fin (n - 1)) (s : DeodharStep) (t : R) : Matrix (Fin n) (Fin n) R :=
  match s with
  | .up => permBlock (adjSwap i)
  | .stay => shear (letterRight i) (letterLeft i) t
  | .down => shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i)

variable {S : Type*} [Ring S]

private theorem permBlock_map (f : R →+* S) (σ : Equiv.Perm (Fin n)) :
    (permBlock σ : Matrix (Fin n) (Fin n) R).map f = permBlock σ := by
  ext a b
  simp only [Matrix.map_apply, permBlock_apply]
  split_ifs <;> simp

private theorem shear_map (f : R →+* S) (a b : Fin n) (t : R) :
    (shear a b t).map f = shear a b (f t) := by
  ext x y
  simp only [Matrix.map_apply, shear, Matrix.add_apply, Matrix.one_apply, single_apply]
  split_ifs <;> simp

/-- The factors are compatible with ring homomorphisms. -/
theorem ringStepMatrix_map (f : R →+* S) (i : Fin (n - 1)) (s : DeodharStep) (t : R) :
    (ringStepMatrix i s t).map f = ringStepMatrix i s (f t) := by
  cases s with
  | up => exact permBlock_map f _
  | stay => exact shear_map f _ _ t
  | down =>
    change (f.mapMatrix (shear _ _ t * permBlock _)) = _
    rw [map_mul]
    exact congrArg₂ (· * ·) (shear_map f _ _ t) (permBlock_map f _)

end Ring

variable {D : Type*} [DivisionRing D]

/-- Over a division ring, the factors are the factors `g_j` of Construction 2.22. -/
theorem ringStepMatrix_eq (i : Fin (n - 1)) (s : DeodharStep) (t : D) :
    ringStepMatrix i s t = stepMatrix i s t := by
  cases s <;> rfl

/-- The inverse `g_j⁻¹` of a factor with parameter `t`: `P_{s_i}`, `y_i(-t)` or
`P_{s_i} x_i(-t)`. -/
def stepInverse (i : Fin (n - 1)) (s : DeodharStep) (t : D) : Matrix (Fin n) (Fin n) D :=
  match s with
  | .up => permBlock (adjSwap i)
  | .stay => shear (letterRight i) (letterLeft i) (-t)
  | .down => permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) (-t)

/-- `g_j⁻¹ g_j = I`. -/
theorem stepInverse_mul_stepMatrix (i : Fin (n - 1)) (s : DeodharStep) (t : D) :
    stepInverse i s t * stepMatrix i s t = 1 := by
  have hlr := letterLeft_ne_letterRight i
  cases s with
  | up => exact permBlock_adjSwap_mul_self i
  | stay =>
    change shear _ _ (-t) * shear _ _ t = 1
    rw [shear_mul_shear hlr.symm, neg_add_cancel, shear_zero]
  | down =>
    change permBlock _ * shear _ _ (-t) * (shear _ _ t * permBlock _) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (shear _ _ (-t)), shear_mul_shear hlr,
      neg_add_cancel, shear_zero, Matrix.one_mul, permBlock_adjSwap_mul_self]

/-- The parameter read from the upper triangular factor `B` before a step:
`B_{i+1,i+1} B_{i,i+1}⁻¹` at an omission and `B_{i,i+1} B_{i+1,i+1}⁻¹` otherwise. -/
def stepParam (i : Fin (n - 1)) (s : DeodharStep) (B : Matrix (Fin n) (Fin n) D) : D :=
  match s with
  | .stay => B (letterRight i) (letterRight i) * (B (letterLeft i) (letterRight i))⁻¹
  | _ => B (letterLeft i) (letterRight i) * (B (letterRight i) (letterRight i))⁻¹

end MarshRietsch

section Field

variable {K : Type*} [Field K]

/-- The matrix `G_ℓ` of Construction 2.22 with the parameter of position `j` replaced by the
variable `X_j`: a matrix of polynomials over `K`. -/
noncomputable def marshRietschPolyMatrix (e : Subexpression word) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin word.length) K) :=
  (List.ofFn fun j : Fin word.length => ringStepMatrix word[j.val]
    ((subexprSteps e)[j.val]'(by rw [length_subexprSteps]; exact j.isLt))
    (MvPolynomial.X j)).prod

/-- **Construction 2.22, the map is polynomial.** The entries of `G_ℓ` are the polynomials
`marshRietschPolyMatrix e` evaluated at the parameters `q_j` (omissions) and `c_j` (descents). -/
theorem marshRietschPrefix_eq_eval (e : Subexpression word) (q : subexprOmissions e → Kˣ)
    (c : subexprDescents e → K) :
    marshRietschPrefix e q c word.length = (marshRietschPolyMatrix e).map
      (MvPolynomial.eval fun j : Fin word.length => marshRietschParams e q c j.val) := by
  set f := MvPolynomial.eval fun j : Fin word.length => marshRietschParams e q c j.val
  rw [marshRietschPrefix, List.take_of_length_le (by simp), marshRietschPolyMatrix]
  change _ = f.mapMatrix _
  rw [map_list_prod, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.mpr (funext fun j => ?_)
  change _ = (ringStepMatrix _ _ (MvPolynomial.X j)).map f
  rw [ringStepMatrix_map, MvPolynomial.eval_X, ringStepMatrix_eq, marshRietschFactor_eq]

end Field

variable {D : Type*} [DivisionRing D]

/-- The upper triangular factors recovered from `A`: `B_0 = A` and
`B_{j+1} = g_j⁻¹ B_j P_{s_{i_j}}`, with the parameter of `g_j` read from `B_j`. -/
noncomputable def recoverUpper (e : Subexpression word) (A : Matrix (Fin n) (Fin n) D) :
    ℕ → Matrix (Fin n) (Fin n) D
  | 0 => A
  | j + 1 =>
    if h : j < word.length then
      let s := (subexprSteps e)[j]'(by rw [length_subexprSteps]; exact h)
      stepInverse word[j] s (stepParam word[j] s (recoverUpper e A j)) *
        recoverUpper e A j * permBlock (adjSwap word[j])
    else recoverUpper e A j

/-- The parameter at position `j` recovered from `A`, read from `B_j = recoverUpper e A j`. -/
noncomputable def recoverParam (e : Subexpression word) (A : Matrix (Fin n) (Fin n) D)
    (j : Fin word.length) : D :=
  stepParam word[j.val] ((subexprSteps e)[j.val]'(by rw [length_subexprSteps]; exact j.isLt))
    (recoverUpper e A j.val)

/-- **Construction 2.22, the inverse is regular.** Let `G_ℓ E• = A P_τ E•` with `A ∈ B⁺`, along
a reduced word. The recovered matrices `B_j` are invertible upper triangular, the denominators
`(B_j)_{i_j,i_j+1}` at the omitted positions do not vanish, and the recovered parameters are
`q_j` at the omissions and `c_j` at the descents, whatever the choice of `A`. -/
theorem marshRietsch_recover (hred : (cs).IsReduced word) (e : Subexpression word)
    (hd : IsDistinguished cs e) (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D)
    {A : Matrix (Fin n) (Fin n) D} (hA : InUpperBorel A)
    (hAG : SameFlag (marshRietschPrefix e q c word.length) (A * permBlock (wordPerm word))) :
    (∀ j, j ≤ word.length → InUpperBorel (recoverUpper e A j)) ∧
    (∀ (j : Fin word.length) (hj : j ∈ subexprOmissions e),
      recoverUpper e A j.val (letterLeft word[j.val]) (letterRight word[j.val]) ≠ 0 ∧
      recoverParam e A j = q ⟨j, hj⟩) ∧
    ∀ (j : Fin word.length) (hj : j ∈ subexprDescents e), recoverParam e A j = c ⟨j, hj⟩ := by
  obtain ⟨B, hB0, hB, hpre, hstep⟩ := exists_marshRietsch_chart hred e hd q c hA hAG
  have hent (j : Fin word.length) :=
    marshRietsch_step_entries e hd q c j (hB j.val) (hB (j.val + 1)) (hstep j)
  have hparam (j : Fin word.length) : stepParam word[j.val]
      ((subexprSteps e)[j.val]'(by rw [length_subexprSteps]; exact j.isLt)) (B j.val) =
        marshRietschParams e q c j.val ∨
      (subexprSteps e)[j.val]'(by rw [length_subexprSteps]; exact j.isLt) = .up := by
    obtain ⟨-, hq, hc, -⟩ := hent j
    by_cases h₁ : j ∈ subexprOmissions e
    · obtain ⟨hs, hv⟩ := marshRietsch_at_omission e q c h₁
      left
      rw [hs, hv, hq h₁]
      rfl
    · by_cases h₂ : j ∈ subexprDescents e
      · obtain ⟨hs, hv⟩ := marshRietsch_at_descent e hd q c h₂
        left
        rw [hs, hv, hc h₂]
        rfl
      · right
        have hneg : j ∉ negativeSteps cs e := fun h => h₂ (mem_subexprDescents_of_negative e h)
        rw [getElem_subexprSteps]
        simp only [h₁, hneg, ↓reduceIte]
  have heq : ∀ j, j ≤ word.length → recoverUpper e A j = B j := by
    intro j
    induction j with
    | zero => intro _; rw [hB0]; rfl
    | succ j ih =>
      intro hj
      have hjl : j < word.length := hj
      have ih' := ih hjl.le
      set jf : Fin word.length := ⟨j, hjl⟩
      have hinv : stepInverse word[j] ((subexprSteps e)[j]'(by rw [length_subexprSteps]; exact hjl))
          (stepParam word[j] ((subexprSteps e)[j]'(by rw [length_subexprSteps]; exact hjl))
            (B j)) * marshRietschFactor e q c jf = 1 := by
        rw [marshRietschFactor_eq]
        rcases hparam jf with h | h
        · rw [h]
          exact stepInverse_mul_stepMatrix _ _ _
        · simp only [jf] at h
          rw [h]
          exact permBlock_adjSwap_mul_self _
      have hs : B j * permBlock (adjSwap word[j]) = marshRietschFactor e q c jf * B (j + 1) :=
        hstep jf
      simp only [recoverUpper, dite_eq_left hjl]
      rw [ih', Matrix.mul_assoc, hs, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  refine ⟨fun j hj => heq j hj ▸ hB j, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨hcrit, hq, -, -⟩ := hent j
    rw [recoverParam, heq j.val j.isLt.le, (marshRietsch_at_omission e q c hj).1]
    exact ⟨(hcrit.mp hj).2, (hq hj).symm⟩
  · obtain ⟨-, -, hc, -⟩ := hent j
    rw [recoverParam, heq j.val j.isLt.le, (marshRietsch_at_descent e hd q c hj).1]
    exact (hc hj).symm

/-- Every flag of the Deodhar component is `A P_τ E•` with `A ∈ B⁺`. -/
theorem exists_upper_of_mem_deodharComponent {e : Subexpression word} {F : MatrixFlag n D}
    (hF : F ∈ deodharComponentFlags e) :
    ∃ A, InUpperBorel A ∧ Quotient.mk _ (A * permBlock (wordPerm word)) = F := by
  obtain ⟨X, rfl, ⟨⟨b₁, b₂, hb₁, hb₂, rfl⟩, -⟩, -⟩ := hF
  exact ⟨b₁, hb₁, Quotient.sound ⟨b₂, hb₂, rfl⟩⟩

/-- **Construction 2.22** over a field `K`, in every characteristic: the Marsh–Rietsch map is a
bijection from `(Kˣ)^{J°} × K^{J⁻}` onto the Deodhar component whose map and inverse are
polynomial and regular. The entries of `G_ℓ` are fixed polynomials in the parameters; every flag
of the component is `A P_τ E•` with `A ∈ B⁺`; and for every such `A` the parameters of the flag
are the rational expressions `recoverParam e A j` in the entries of `A`, whose denominators
(diagonal entries of the invertible upper triangular `B_j`, and `(B_j)_{i_j,i_j+1}` at the
omissions) do not vanish. -/
theorem marshRietsch_deodharComponent_regular {K : Type*} [Field K]
    (hred : (cs).IsReduced word) (e : Subexpression word) (hd : IsDistinguished cs e) :
    Set.BijOn (fun x : (subexprOmissions e → Kˣ) × (subexprDescents e → K) =>
        (Quotient.mk _ (marshRietschPrefix e x.1 x.2 word.length) : MatrixFlag n K))
      Set.univ (deodharComponentFlags e) ∧
    (∀ (q : subexprOmissions e → Kˣ) (c : subexprDescents e → K),
      marshRietschPrefix e q c word.length = (marshRietschPolyMatrix e).map
        (MvPolynomial.eval fun j : Fin word.length => marshRietschParams e q c j.val)) ∧
    (∀ F ∈ deodharComponentFlags e,
      ∃ A : Matrix (Fin n) (Fin n) K, InUpperBorel A ∧
        Quotient.mk _ (A * permBlock (wordPerm word)) = F) ∧
    ∀ (q : subexprOmissions e → Kˣ) (c : subexprDescents e → K) (A : Matrix (Fin n) (Fin n) K),
      InUpperBorel A →
      (Quotient.mk _ (marshRietschPrefix e q c word.length) : MatrixFlag n K) =
        Quotient.mk _ (A * permBlock (wordPerm word)) →
      (∀ j, j ≤ word.length → InUpperBorel (recoverUpper e A j)) ∧
      (∀ (j : Fin word.length) (hj : j ∈ subexprOmissions e),
        recoverUpper e A j.val (letterLeft word[j.val]) (letterRight word[j.val]) ≠ 0 ∧
        recoverParam e A j = q ⟨j, hj⟩) ∧
      ∀ (j : Fin word.length) (hj : j ∈ subexprDescents e), recoverParam e A j = c ⟨j, hj⟩ :=
  ⟨(marshRietsch_deodharComponent hred e hd).1, marshRietschPrefix_eq_eval e,
    fun _ hF => exists_upper_of_mem_deodharComponent hF,
    fun q c _ hA h => marshRietsch_recover hred e hd q c hA (Quotient.exact h)⟩

end Counting
