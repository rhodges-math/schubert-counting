module

public import SchubertCounting.Paper.CountingMarshRietschDeodhar
public import SchubertCounting.Paper.CountingFlagSubspaces
public import SchubertCounting.Paper.CountingDeodharExample

/-! # The Marsh–Rietsch parametrization in `S_3` and the example of `2143 ≤ 2413`

For the reduced word `s_1 s_2 s_1` of the longest permutation of `S_3` and `γ = 1`, the
distinguished subexpressions are `1 1 1` and `s_1 1 s_1` (Example 2.21), with the
parametrizations `y_1(q_1) y_2(q_2) y_1(q_3) E•` and `P_{s_1} y_2(q_2) x_1(c_3) P_{s_1} E•`
(Example 2.23). Letters are counted from `0`, so `s_1, s_2` are the letters `0, 1`, and
positions `1, 2, 3` of the text are `0, 1, 2`. The last result is the identity of Example 2.27.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

local notation "cs3" => permutationCoxeterSystem 3

/-- The longest permutation `321` of `S_3`. -/
def exLongestS3 : Equiv.Perm (Fin 3) :=
  ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩

/-- The reduced word `s_1 s_2 s_1` for the longest permutation of `S_3`. -/
def exWordS3 : List (Fin (3 - 1)) := [0, 1, 0]

/-- The subexpression `1 1 1` of `s_1 s_2 s_1`. -/
def exSubexprOmitAll : Subexpression exWordS3 := ⟨[false, false, false], rfl⟩

/-- The subexpression `s_1 1 s_1` of `s_1 s_2 s_1`. -/
def exSubexprOuter : Subexpression exWordS3 := ⟨[true, false, true], rfl⟩

/-- `s_1 s_2 s_1` is the word of Construction 2.26 for the longest permutation, hence a reduced
word for it. -/
theorem exWordS3_reduced :
    insertionWord exLongestS3 = exWordS3 ∧ (cs3).IsReduced exWordS3 ∧
      wordPerm exWordS3 = exLongestS3 := by
  have h : insertionWord exLongestS3 = exWordS3 := by decide
  refine ⟨h, h ▸ isReduced_insertionWord _, ?_⟩
  simp only [exWordS3, wordPerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  decide

private theorem prefixProd_eq (e : Subexpression exWordS3) (k : ℕ) :
    e.prefixProd cs3 k = (((exWordS3.zip e.choices).map fun f =>
      if f.2 then adjSwap f.1 else 1).take k).prod := by
  simp only [Subexpression.prefixProd, Subexpression.factors, simple_eq_adjSwap]

private theorem choices_of_prod (ch : List Bool) (hl : ch.length = 3)
    (h : (((exWordS3.zip ch).map fun f => if f.2 then adjSwap f.1 else 1).take 3).prod = 1) :
    ch = [false, false, false] ∨ ch = [true, false, true] := by
  match ch, hl with
  | [a, b, c], _ =>
    revert h
    cases a <;> cases b <;> cases c <;> decide

/-- **Example 2.21**, subexpressions. The subexpressions of `s_1 s_2 s_1` for the identity are
`1 1 1` and `s_1 1 s_1`, and both are distinguished. -/
theorem ex_intermediate_subexpressions :
    (∀ e : Subexpression exWordS3, e.prefixProd cs3 exWordS3.length = 1 →
      e = exSubexprOmitAll ∨ e = exSubexprOuter) ∧
    IsDistinguished cs3 exSubexprOmitAll ∧ IsDistinguished cs3 exSubexprOuter ∧
    exSubexprOmitAll.prefixProd cs3 exWordS3.length = 1 ∧
    exSubexprOuter.prefixProd cs3 exWordS3.length = 1 := by
  refine ⟨fun e he => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ch, hl⟩ := e
    rw [prefixProd_eq] at he
    rcases choices_of_prod ch hl he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [isDistinguished_iff_selects_descents]
    intro j hj
    exfalso
    change (cs3).IsRightDescent _ _ at hj
    rw [prefixProd_eq, isRightDescent_iff_letters] at hj
    revert hj
    fin_cases j <;> decide
  · rw [isDistinguished_iff_selects_descents]
    intro j hj
    change (cs3).IsRightDescent _ _ at hj
    rw [prefixProd_eq, isRightDescent_iff_letters] at hj
    revert hj
    fin_cases j <;> decide
  · rw [prefixProd_eq]; decide
  · rw [prefixProd_eq]; decide

/-- The omitted positions and descents of `1 1 1` and `s_1 1 s_1`. -/
theorem ex_intermediate_positions :
    subexprOmissions exSubexprOmitAll = Set.univ ∧ subexprDescents exSubexprOmitAll = ∅ ∧
    subexprOmissions exSubexprOuter = {⟨1, by decide⟩} ∧
      subexprDescents exSubexprOuter = {⟨2, by decide⟩} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;>
    simp only [subexprOmissions, subexprDescents, Set.mem_ofPred_eq, Set.mem_univ,
      Set.mem_empty_iff_false, Set.mem_singleton_iff, prefixProd_eq,
      isRightDescent_iff_letters] <;> decide

variable {D : Type*} [DivisionRing D]

private theorem flagSubspace_first (X : Matrix (Fin 3) (Fin 3) D) :
    flagSubspace X 1 = Submodule.span Dᵐᵒᵖ {fun a => X a 0} := by
  rw [flagSubspace]
  congr 1
  ext v
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain rfl : c = 0 := Fin.ext (by omega)
    rfl
  · rintro rfl
    exact ⟨0, by decide, rfl⟩

/-- Every position of `s_1 s_2 s_1` is omitted in the subexpression `1 1 1`. -/
theorem omitAll_mem (j : Fin exWordS3.length) : j ∈ subexprOmissions exSubexprOmitAll := by
  rw [ex_intermediate_positions.1]
  trivial

/-- The last position is a descent of the subexpression `s_1 1 s_1`. -/
theorem outer_mem_descents :
    (⟨2, by decide⟩ : Fin exWordS3.length) ∈ subexprDescents exSubexprOuter := by
  rw [ex_intermediate_positions.2.2.2]
  rfl

private theorem marshRietschPrefix_three {e : Subexpression exWordS3}
    (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) :
    marshRietschPrefix e q c 3 = marshRietschFactor e q c ⟨0, by decide⟩ *
      marshRietschFactor e q c ⟨1, by decide⟩ * marshRietschFactor e q c ⟨2, by decide⟩ := by
  simp only [marshRietschPrefix, exWordS3, List.ofFn_succ, List.ofFn_zero, List.take_succ_cons,
    List.take_zero, List.prod_cons, List.prod_nil, mul_one, Matrix.mul_assoc]
  rfl

/-- **Example 2.23.** The parametrizations of the two Deodhar components of `R°_{1,w_0}` in
`S_3`: `(q_1, q_2, q_3) ↦ y_1(q_1) y_2(q_2) y_1(q_3) E•` for `1 1 1` and
`(q_2, c_3) ↦ P_{s_1} y_2(q_2) x_1(c_3) P_{s_1} E•` for `s_1 1 s_1` (positions counted from
`0`). The first factor gives the line `D(e_1 + q_1 e_2)`, respectively `D e_2`, as the line of
the first intermediate flag, which is `E_2 ∩ F_2` (Example 2.21). By Construction 2.22 the
components are in bijection with `(Dˣ)^3` and `Dˣ × D`. -/
theorem ex_intermediate_parameters (q : subexprOmissions exSubexprOmitAll → Dˣ)
    (c : subexprDescents exSubexprOmitAll → D) (q' : subexprOmissions exSubexprOuter → Dˣ)
    (c' : subexprDescents exSubexprOuter → D) :
    marshRietschPrefix exSubexprOmitAll q c 3 =
      shear (letterRight 0) (letterLeft 0) (q ⟨⟨0, by decide⟩, omitAll_mem _⟩ : D) *
        shear (letterRight 1) (letterLeft 1) (q ⟨⟨1, by decide⟩, omitAll_mem _⟩ : D) *
        shear (letterRight 0) (letterLeft 0) (q ⟨⟨2, by decide⟩, omitAll_mem _⟩ : D) ∧
    marshRietschPrefix exSubexprOuter q' c' 3 =
      permBlock (adjSwap 0) * shear (letterRight 1) (letterLeft 1) (q' ⟨⟨1, by decide⟩, rfl⟩ : D) *
        shear (letterLeft 0) (letterRight 0) (c' ⟨⟨2, by decide⟩, outer_mem_descents⟩) *
        permBlock (adjSwap 0) ∧
    flagSubspace (marshRietschPrefix exSubexprOmitAll q c 1) 1 =
      Submodule.span Dᵐᵒᵖ {![1, (q ⟨⟨0, by decide⟩, omitAll_mem _⟩ : D), 0]} ∧
    flagSubspace (marshRietschPrefix exSubexprOuter q' c' 1) 1 =
      Submodule.span Dᵐᵒᵖ {![0, 1, 0]} := by
  have hd := ex_intermediate_subexpressions.2.2.1
  have hpre (e : Subexpression exWordS3) (k : ℕ) := prefixProd_eq e k
  have h0 : marshRietschFactor exSubexprOmitAll q c ⟨0, by decide⟩ =
      shear (letterRight 0) (letterLeft 0) (q ⟨⟨0, by decide⟩, omitAll_mem _⟩ : D) := by
    rw [marshRietschFactor, dite_eq_left (by rw [hpre, hpre]; decide)]
    rfl
  have h1 : marshRietschFactor exSubexprOmitAll q c ⟨1, by decide⟩ =
      shear (letterRight 1) (letterLeft 1) (q ⟨⟨1, by decide⟩, omitAll_mem _⟩ : D) := by
    rw [marshRietschFactor, dite_eq_left (by rw [hpre, hpre]; decide)]
    rfl
  have h2 : marshRietschFactor exSubexprOmitAll q c ⟨2, by decide⟩ =
      shear (letterRight 0) (letterLeft 0) (q ⟨⟨2, by decide⟩, omitAll_mem _⟩ : D) := by
    rw [marshRietschFactor, dite_eq_left (by rw [hpre, hpre]; decide)]
    rfl
  have hneg0 : (⟨0, by decide⟩ : Fin exWordS3.length) ∉ negativeSteps cs3 exSubexprOuter :=
    fun h => by
      have := mem_subexprDescents_of_negative exSubexprOuter h
      rw [ex_intermediate_positions.2.2.2] at this
      exact absurd this (by decide)
  have g0 : marshRietschFactor exSubexprOuter q' c' ⟨0, by decide⟩ = permBlock (adjSwap 0) := by
    rw [marshRietschFactor, dite_eq_right (by rw [hpre, hpre]; decide), dite_eq_right hneg0]
    rfl
  have g1 : marshRietschFactor exSubexprOuter q' c' ⟨1, by decide⟩ =
      shear (letterRight 1) (letterLeft 1) (q' ⟨⟨1, by decide⟩, rfl⟩ : D) := by
    rw [marshRietschFactor, dite_eq_left (by rw [hpre, hpre]; decide)]
    rfl
  have g2 : marshRietschFactor exSubexprOuter q' c' ⟨2, by decide⟩ =
      shear (letterLeft 0) (letterRight 0) (c' ⟨⟨2, by decide⟩, outer_mem_descents⟩) *
        permBlock (adjSwap 0) := by
    rw [marshRietschFactor, dite_eq_right (by rw [hpre, hpre]; decide),
      dite_eq_left (mem_negativeSteps_of_descent exSubexprOuter hd outer_mem_descents)]
    rfl
  have hG1 {e : Subexpression exWordS3} (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) :
      marshRietschPrefix e q c 1 = marshRietschFactor e q c ⟨0, by decide⟩ := by
    simp only [marshRietschPrefix, exWordS3, List.ofFn_succ, List.take_succ_cons,
      List.take_zero, List.prod_cons, List.prod_nil, mul_one]
    rfl
  refine ⟨by rw [marshRietschPrefix_three, h0, h1, h2],
    by rw [marshRietschPrefix_three, g0, g1, g2, Matrix.mul_assoc _ _ (permBlock _)], ?_, ?_⟩
  · rw [hG1, h0, flagSubspace_first]
    congr 2
    funext a
    fin_cases a <;> simp [shear, letterLeft, letterRight]
  · rw [hG1, g0, flagSubspace_first]
    congr 2
    funext a
    fin_cases a <;> simp [permBlock_apply, adjSwap, letterLeft, letterRight]

/-- **Example 2.27**, last display: `P_{s_1} P_{s_3} y_2(q_3) = (I + q_3 E_{41}) P_{s_1} P_{s_3}`
in `GL_4` (letters and indices counted from `0`). -/
theorem ex_deodhar_conjugation (q : D) :
    permBlock (adjSwap (0 : Fin 3)) * permBlock (adjSwap 2) *
        shear (letterRight (1 : Fin (4 - 1))) (letterLeft 1) q =
      (shear 3 0 q * permBlock (adjSwap (0 : Fin 3)) * permBlock (adjSwap 2) :
        Matrix (Fin 4) (Fin 4) D) := by
  have h1 : (adjSwap (0 : Fin 3) * adjSwap 2 : Equiv.Perm (Fin 4)) (letterRight 1) = 3 := by
    decide
  have h2 : (adjSwap (0 : Fin 3) * adjSwap 2 : Equiv.Perm (Fin 4)) (letterLeft 1) = 0 := by
    decide
  rw [permBlock_mul, permBlock_mul_shear, h1, h2, Matrix.mul_assoc, permBlock_mul]


end Counting
