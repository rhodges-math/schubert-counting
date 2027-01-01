module

public import SchubertCounting.Paper.CountingMarshRietschDeodhar
public import SchubertCounting.Paper.CountingWordsRoots
public import SchubertCounting.Paper.CountingPerturbCompareShear

/-! # The positive Deodhar component (Lemma 2.24, points)

For a positive distinguished subexpression there are no descents, so the Marsh–Rietsch factors
are permutation matrices and the matrices `y_{i_j}(q_j)` at the omitted positions. Moving the
permutation matrices to the right with `P_{γ_(j-1)} y_{i_j}(q_j) = (I + q_j E_{a_j b_j})
P_{γ_(j-1)}`, where `a_j = γ_(j-1)(i_j+1) > b_j = γ_(j-1)(i_j)`, gives (2.25). For the positive
distinguished subexpression `scanSubexpr word γ` this is the ordered shear product
`shearProd ((shearRoots word γ).map Prod.swap)` of the torus chart `deodharWordTorusMorphism`,
whose image is open and dense (`deodharWordTorusMorphism_denseRange`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA MarshRietsch

variable {n : ℕ} {D : Type*} [DivisionRing D] {word : List (Fin (n - 1))}
local notation "cs" => permutationCoxeterSystem n

open Classical in
/-- The factor `I + q_j E_{a_j b_j}` of (2.25) at an omitted position `j`, with
`a_j = γ_(j-1)(i_j + 1)` and `b_j = γ_(j-1)(i_j)`, and the identity at the other positions
(positions counted from `0`). -/
noncomputable def deodharShearFactor (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (j : Fin word.length) : Matrix (Fin n) (Fin n) D :=
  if h : j ∈ subexprOmissions e then
    shear (e.prefixProd cs j.val (letterRight word[j.val]))
      (e.prefixProd cs j.val (letterLeft word[j.val])) (q ⟨j, h⟩ : D)
  else 1

/-- At an omitted position of a distinguished subexpression, `b_j < a_j`. -/
theorem lt_of_mem_subexprOmissions (e : Subexpression word) (hd : IsDistinguished cs e)
    {j : Fin word.length} (hj : j ∈ subexprOmissions e) :
    e.prefixProd cs j.val (letterLeft word[j.val]) <
      e.prefixProd cs j.val (letterRight word[j.val]) := by
  have hnd : j ∉ subexprDescents e := fun h => by
    simp [subexprOmissions, (isDistinguished_iff_selects_descents e).mp hd j h] at hj
  have hne : e.prefixProd cs j.val (letterLeft word[j.val]) ≠
      e.prefixProd cs j.val (letterRight word[j.val]) :=
    fun h => letterLeft_ne_letterRight _ ((e.prefixProd cs j.val).injective h)
  refine lt_of_le_of_ne (not_lt.mp fun hlt => hnd ?_) hne
  exact (isRightDescent_iff_letters _ _).mpr hlt

private theorem prod_take_ofFn_succ {m : ℕ} (f : Fin m → Matrix (Fin n) (Fin n) D) (j : Fin m) :
    ((List.ofFn f).take (j.val + 1)).prod = ((List.ofFn f).take j.val).prod * f j := by
  rw [List.take_add_one, List.prod_append, List.getElem?_eq_getElem (by simp), List.getElem_ofFn,
    Option.toList_some, List.prod_singleton]

/-- For a positive distinguished subexpression, `G_k = (∏_{j < k, j ∈ J°} (I + q_j E_{a_j b_j}))
P_{γ_(k)}`, the factors in increasing order of `j`. -/
theorem marshRietschPrefix_positive (e : Subexpression word) (hpos : IsPositive cs e)
    (hd : IsDistinguished cs e) (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) :
    ∀ k, k ≤ word.length → marshRietschPrefix e q c k =
      ((List.ofFn (deodharShearFactor e q)).take k).prod * permBlock (e.prefixProd cs k) := by
  have hneg (j : Fin word.length) : j ∉ negativeSteps cs e := fun h => by
    have := mem_subexprDescents_of_negative e h
    rw [(noDescents_iff_isPositive e hd).mpr hpos] at this
    exact this
  intro k hk
  induction k with
  | zero => simp [marshRietschPrefix, Subexpression.prefixProd_zero, permBlock_one]
  | succ k ih =>
    set j : Fin word.length := ⟨k, hk⟩
    have ih' := ih (Nat.le_of_succ_le hk)
    rw [show k + 1 = j.val + 1 from rfl, marshRietschPrefix_succ, prod_take_ofFn_succ]
    change marshRietschPrefix e q c j.val * _ = _ at *
    rw [ih']
    by_cases h₁ : j ∈ subexprOmissions e
    · have heq := (mem_subexprOmissions_iff e j).mp h₁
      rw [marshRietschFactor, dite_eq_left heq, deodharShearFactor, dite_eq_left h₁, ← heq,
        Matrix.mul_assoc, permBlock_mul_shear, Matrix.mul_assoc]
    · have hne : ¬e.prefixProd cs j.val = e.prefixProd cs (j.val + 1) :=
        fun h => h₁ ((mem_subexprOmissions_iff e j).mpr h)
      have hch : e.choices[j.val]'(by rw [e.length_choices]; exact j.isLt) = true := by
        simpa [subexprOmissions, Subexpression.choiceAt] using h₁
      have hsucc := e.prefixProd_succ cs j
      simp only [hch, ↓reduceIte, simple_eq_adjSwap] at hsucc
      rw [marshRietschFactor, dite_eq_right hne, dite_eq_right (hneg j), deodharShearFactor,
        dite_eq_right h₁, hsucc, Matrix.mul_one, Matrix.mul_assoc, permBlock_mul]

private theorem prod_map_ite_eq {α : Type*} (p : α → Prop) [DecidablePred p]
    (g : α → Matrix (Fin n) (Fin n) D) (l : List α) :
    (l.map fun x => if p x then g x else 1).prod =
      ((l.filter fun x => decide (p x)).map g).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : p x
    · simp [hx, ih]
    · simp [hx, ih]

/-- An omitted position of the scan from `γ` is an omitted position of the scanned
subexpression. -/
theorem mem_omissions_of_mem {γ : Equiv.Perm (Fin n)} {x : Fin word.length}
    (hx : x ∈ omittedPositions word γ) : x ∈ subexprOmissions (scanSubexpr word γ) := by
  have h := (List.mem_filter.mp hx).2
  change (scanSubexpr word γ).choiceAt x = false
  simpa [isSelected] using h

private theorem filter_omissions_eq (γ : Equiv.Perm (Fin n)) [DecidablePred
    fun x : Fin word.length => x ∈ subexprOmissions (scanSubexpr word γ)] :
    (List.finRange word.length).filter
      (fun x => decide (x ∈ subexprOmissions (scanSubexpr word γ))) =
      omittedPositions word γ := by
  rw [omittedPositions]
  refine List.filter_congr fun x _ => ?_
  have hiff : x ∈ subexprOmissions (scanSubexpr word γ) ↔
      (scanSubexpr word γ).choiceAt x = false := Iff.rfl
  rw [isSelected]
  cases hb : (scanSubexpr word γ).choiceAt x
  · rw [decide_eq_true (hiff.mpr hb)]
    rfl
  · have hx : x ∉ subexprOmissions (scanSubexpr word γ) := fun h => by
      rw [hiff, hb] at h
      exact Bool.noConfusion h
    rw [decide_eq_false hx]
    rfl

/-- **Lemma 2.24, (2.25).** For the positive distinguished subexpression `scanSubexpr word γ` of
a reduced word for `γ ≤ τ`, the Marsh–Rietsch product equals the ordered product of the shears
`I + q_j E_{a_j b_j}` over the omitted positions in increasing order, followed by `P_γ`: the
`r`th factor of `shearProd ((shearRoots word γ).map Prod.swap)` carries the parameter of the
`r`th omitted position. -/
theorem marshRietschPrefix_scan_eq (hred : (cs).IsReduced word) {γ : Equiv.Perm (Fin n)}
    (hγ : (cs).BruhatLE γ ((cs).wordProd word)) (q : subexprOmissions (scanSubexpr word γ) → Dˣ)
    (c : subexprDescents (scanSubexpr word γ) → D) :
    marshRietschPrefix (scanSubexpr word γ) q c word.length =
      shearProd ((shearRoots word γ).map Prod.swap) (fun r =>
        if h : r < (omittedPositions word γ).length then
          (q ⟨(omittedPositions word γ)[r], mem_omissions_of_mem (List.getElem_mem h)⟩ : D)
        else 0) * permBlock γ := by
  obtain ⟨hz, hd, hpos, -⟩ := scanSubexpr_eq hred hγ
  rw [marshRietschPrefix_positive _ hpos hd q c _ le_rfl, hz]
  congr 1
  rw [List.take_of_length_le (by simp), shearProd]
  classical
  have hF : deodharShearFactor (scanSubexpr word γ) q = fun j =>
      if j ∈ subexprOmissions (scanSubexpr word γ) then
        (if h : j ∈ subexprOmissions (scanSubexpr word γ) then
          shear ((scanSubexpr word γ).prefixProd cs j.val (letterRight word[j.val]))
            ((scanSubexpr word γ).prefixProd cs j.val (letterLeft word[j.val])) (q ⟨j, h⟩ : D)
        else 1)
      else 1 := by
    funext j
    by_cases h : j ∈ subexprOmissions (scanSubexpr word γ) <;> simp [deodharShearFactor, h]
  rw [hF, List.ofFn_eq_map, prod_map_ite_eq, filter_omissions_eq]
  congr 1
  apply List.ext_getElem
  · simp [shearRoots]
  · intro r h₁ h₂
    have hr : r < (omittedPositions word γ).length := by
      simpa using h₁
    have hmem := mem_omissions_of_mem (List.getElem_mem hr)
    simp only [List.getElem_map, List.getElem_ofFn, dite_eq_left hmem, dite_eq_left hr,
      Fin.getElem_fin, shearRoots]
    rfl

/-- **Lemma 2.24**, points. For the positive distinguished subexpression `γ` of a reduced word,
the map `q ↦ (∏_{j ∈ J°} (I + q_j E_{a_j b_j})) P_γ E•`, with `b_j < a_j` and the factors in
increasing order of `j`, is a bijection from `(Dˣ)^{J°}` onto the Deodhar component of `γ`. -/
theorem deodhar_open_bijOn (hred : (cs).IsReduced word) (e : Subexpression word)
    (hd : IsDistinguished cs e) (hpos : IsPositive cs e) :
    (∀ j ∈ subexprOmissions e, e.prefixProd cs j.val (letterLeft word[j.val]) <
      e.prefixProd cs j.val (letterRight word[j.val])) ∧
    Set.BijOn (fun q : subexprOmissions e → Dˣ =>
        (Quotient.mk _ ((List.ofFn (deodharShearFactor e q)).prod *
          permBlock (e.prefixProd cs word.length)) : MatrixFlag n D))
      Set.univ (deodharComponentFlags e) := by
  have hempty := (noDescents_iff_isPositive e hd).mpr hpos
  have hG (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) :
      marshRietschPrefix e q c word.length =
        (List.ofFn (deodharShearFactor e q)).prod * permBlock (e.prefixProd cs word.length) := by
    rw [marshRietschPrefix_positive e hpos hd q c _ le_rfl, List.take_of_length_le (by simp)]
  obtain ⟨hmaps, hinj, hsurj⟩ := (marshRietsch_deodharComponent (D := D) hred e hd).1
  refine ⟨fun j hj => lt_of_mem_subexprOmissions e hd hj, fun q _ => ?_, fun q _ q' _ h => ?_,
    fun F hF => ?_⟩
  · have := hmaps (Set.mem_univ (q, fun _ => 0))
    simpa only [hG] using this
  · have := hinj (Set.mem_univ (q, fun _ => 0)) (Set.mem_univ (q', fun _ => 0))
      (by simpa only [hG] using h)
    exact congrArg Prod.fst this
  · obtain ⟨⟨q, c⟩, -, hqc⟩ := hsurj hF
    exact ⟨q, Set.mem_univ _, by simpa only [hG] using hqc⟩

end Counting
