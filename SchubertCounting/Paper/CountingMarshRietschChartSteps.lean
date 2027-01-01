module

public import SchubertCounting.Paper.CountingMarshRietschBijection

/-! # Lemma 4.38(ii)–(iii): the chart and the column exchanges

Let `G_ℓ E• = A P_τ E•` with `A` invertible upper triangular. Exchanging columns `i_j, i_j + 1`
of `A P_{τ_(j-1)}` and restoring Bruhat normal form gives `B_{j-1} P_{s_{i_j}} = g_j B_j`
(4.39), and `A P_{τ_(j)} = G_j B_j = L_j P_{γ_(j)} B_j` (4.40). The omission case of the column
exchange (Lemma 4.23(i): `ρ(i_j) < ρ(i_j + 1)` and `(B_{j-1})_{i_j,i_j+1} ≠ 0`) applies precisely
at the omitted positions, with `t₋ = (B_{j-1})_{i_j+1,i_j+1}(B_{j-1})_{i_j,i_j+1}⁻¹ = q_j`; at a
descent `t₊ = (B_{j-1})_{i_j,i_j+1}(B_{j-1})_{i_j+1,i_j+1}⁻¹ = c_j`, and at an increasing step
`t₊ = 0`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA MarshRietsch

variable {n : ℕ} {D : Type*} [DivisionRing D] {word : List (Fin (n - 1))}
local notation "cs" => permutationCoxeterSystem n

/-- The equation `B P_{s_{i_j}} = g_j B'` with `B, B'` invertible upper triangular determines
which case of the column exchange occurs, and its parameter. -/
theorem marshRietsch_step_entries (e : Subexpression word) (hd : IsDistinguished cs e)
    (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) (j : Fin word.length)
    {B B' : Matrix (Fin n) (Fin n) D} (hB : InUpperBorel B) (hB' : InUpperBorel B')
    (h : B * permBlock (adjSwap word[j.val]) = marshRietschFactor e q c j * B') :
    (j ∈ subexprOmissions e ↔
      (e.prefixProd cs j.val) (letterLeft word[j.val]) <
        (e.prefixProd cs j.val) (letterRight word[j.val]) ∧
      B (letterLeft word[j.val]) (letterRight word[j.val]) ≠ 0) ∧
    (∀ hj : j ∈ subexprOmissions e, (q ⟨j, hj⟩ : D) =
      B (letterRight word[j.val]) (letterRight word[j.val]) *
        (B (letterLeft word[j.val]) (letterRight word[j.val]))⁻¹) ∧
    (∀ hj : j ∈ subexprDescents e, c ⟨j, hj⟩ =
      B (letterLeft word[j.val]) (letterRight word[j.val]) *
        (B (letterRight word[j.val]) (letterRight word[j.val]))⁻¹) ∧
    (j ∉ subexprOmissions e → j ∉ subexprDescents e →
      B (letterLeft word[j.val]) (letterRight word[j.val]) = 0) := by
  set i := word[j.val]
  set l := letterLeft i
  set r := letterRight i
  set ρ := e.prefixProd cs j.val
  have hlr : l < r := letterLeft_lt_letterRight i
  have hsl : adjSwap i l = r := Equiv.swap_apply_left l r
  have hsr : adjSwap i r = l := Equiv.swap_apply_right l r
  have hsymm : (adjSwap i).symm = adjSwap i := Equiv.symm_swap l r
  have hBP (a b : Fin n) :
      (B * permBlock (adjSwap i) : Matrix (Fin n) (Fin n) D) a b = B a (adjSwap i b) :=
    mul_permBlock_apply _ _ a b
  have hPB (a b : Fin n) :
      (permBlock (adjSwap i) * B' : Matrix (Fin n) (Fin n) D) a b = B' (adjSwap i a) b := by
    rw [permBlock_mul_apply, hsymm]
  have hB'rl : B' r l = 0 := hB'.1 r l hlr
  have hll : B' l l ≠ 0 := (hB'.2 l).ne_zero
  have hrr : B r r ≠ 0 := (hB.2 r).ne_zero
  have hdesc (hj : j ∈ subexprDescents e) : ρ r < ρ l :=
    (isRightDescent_iff_letters ρ i).mp hj
  rw [marshRietschFactor_eq, getElem_subexprSteps] at h
  by_cases h₁ : j ∈ subexprOmissions e
  · simp only [h₁, ↓reduceIte, stepMatrix] at h
    rw [(marshRietsch_at_omission e q c h₁).2] at h
    set t : D := (q ⟨j, h₁⟩ : D)
    have e1 := congrFun (congrFun h l) l
    have e2 := congrFun (congrFun h r) l
    rw [hBP, hsl, shear_mul_apply, ite_eq_right hlr.ne] at e1
    rw [hBP, hsl, shear_mul_apply, ite_eq_left rfl, hB'rl, zero_add] at e2
    have hnd : j ∉ subexprDescents e := fun hj =>
      by simp [subexprOmissions, (isDistinguished_iff_selects_descents e).mp hd j hj] at h₁
    have hasc : ρ l < ρ r := by
      have hne : ρ l ≠ ρ r := fun hh => (letterLeft_ne_letterRight i) (ρ.injective hh)
      refine lt_of_le_of_ne (not_lt.mp fun hlt => hnd ?_) hne
      exact (isRightDescent_iff_letters ρ i).mpr hlt
    refine ⟨iff_of_true h₁ ⟨hasc, by rw [add_zero] at e1; rw [e1]; exact hll⟩, fun _ => ?_,
      fun hj => (hnd hj).elim, fun hno => (hno h₁).elim⟩
    rw [add_zero] at e1
    rw [e1, e2, mul_assoc, mul_inv_cancel₀ hll, mul_one]
  · by_cases h₂ : j ∈ negativeSteps cs e
    · simp only [h₁, h₂, ↓reduceIte, stepMatrix] at h
      have h₃ := mem_subexprDescents_of_negative e h₂
      rw [(marshRietsch_at_descent e hd q c h₃).2, Matrix.mul_assoc] at h
      have e1 := congrFun (congrFun h l) l
      have e2 := congrFun (congrFun h r) l
      rw [hBP, hsl, shear_mul_apply, ite_eq_left rfl, hPB, hPB, hsl, hsr, hB'rl, zero_add] at e1
      rw [hBP, hsl, shear_mul_apply, ite_eq_right hlr.ne', add_zero, hPB, hsr] at e2
      refine ⟨iff_of_false h₁ fun hh => lt_asymm hh.1 (hdesc h₃), fun hj => (h₁ hj).elim,
        fun _ => ?_, fun _ hnd => (hnd h₃).elim⟩
      rw [e1, e2, mul_assoc, mul_inv_cancel₀ hll, mul_one]
    · simp only [h₁, h₂, ↓reduceIte, stepMatrix] at h
      have e1 := congrFun (congrFun h l) l
      rw [hBP, hsl, hPB, hsl, hB'rl] at e1
      refine ⟨iff_of_false h₁ fun hh => hh.2 e1, fun hj => (h₁ hj).elim,
        fun hj => (h₂ (mem_negativeSteps_of_descent e hd hj)).elim, fun _ _ => e1⟩

private theorem wordPerm_take_succ (j : Fin word.length) :
    wordPerm (word.take (j.val + 1)) = wordPerm (word.take j.val) * adjSwap word[j.val] := by
  rw [List.take_add_one, List.getElem?_eq_getElem j.isLt, Option.toList_some, wordPerm_append,
    wordPerm_singleton]

/-- The flags `G_j E•` and `G_{j+1} E•` differ only in dimension `i_j + 1`, and `G_j E•` lies in
`B⁺P_{τ_(j)}E•`: `G_j E•` is a predecessor of `G_{j+1} E•`. -/
private theorem isPredecessor_marshRietschPrefix (hred : (cs).IsReduced word)
    (e : Subexpression word) (hd : IsDistinguished cs e) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) (j : Fin word.length) {Z : Matrix (Fin n) (Fin n) D}
    (hZ : InUpperOrbit (wordPerm (word.take (j.val + 1))) Z)
    (hS : SameFlag (marshRietschPrefix e q c (j.val + 1)) Z) :
    IsPredecessor word j (marshRietschPrefix e q c j.val) Z := by
  have hH := inUpperOrbit_marshRietschPrefix hred e hd q c j.isLt.le
  have hnz := (chartPrefixValid_subexpr e hd q c).2 j.val j.isLt
  rw [subexprStepAt_eq e j.isLt] at hnz
  have h1 := sameFlag_shear_perm_stepMatrix (marshRietschPrefix e q c j.val) word[j.val]
    _ _ hnz
  rw [← marshRietschFactor_eq, ← marshRietschPrefix_succ] at h1
  exact ⟨hH, hZ, (differsOnlyIn_shear_perm _ hH.isUnit _
    ((matrixFlagSetoid n D).iseqv.trans h1 hS)).symm⟩

/-- **The final flag determines the intermediate flags** (Lemma 4.37(ii)): if
`G_ℓ E• = A P_τ E•` with `A ∈ B⁺`, then `G_j E• = A P_{τ_(j)} E•` for every `j`. -/
theorem sameFlag_marshRietschPrefix (hred : (cs).IsReduced word) (e : Subexpression word)
    (hd : IsDistinguished cs e) (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D)
    {A : Matrix (Fin n) (Fin n) D} (hA : InUpperBorel A)
    (hAG : SameFlag (marshRietschPrefix e q c word.length) (A * permBlock (wordPerm word)))
    (j : ℕ) : SameFlag (marshRietschPrefix e q c j) (A * permBlock (wordPerm (word.take j))) := by
  have hdown (k : ℕ) (hk : k ≤ word.length) : SameFlag (marshRietschPrefix e q c
      (word.length - k)) (A * permBlock (wordPerm (word.take (word.length - k)))) := by
    induction k with
    | zero => rwa [Nat.sub_zero, List.take_length]
    | succ k ih =>
      have hlt : word.length - (k + 1) < word.length := by omega
      have hsucc : word.length - (k + 1) + 1 = word.length - k := by omega
      have h := ih (by omega)
      rw [← hsucc] at h
      have hZ : InUpperOrbit (wordPerm (word.take (word.length - (k + 1) + 1)))
          (A * permBlock (wordPerm (word.take (word.length - (k + 1) + 1)))) :=
        ⟨A, 1, hA, inUpperBorel_one, by rw [Matrix.mul_one]⟩
      exact (matrixFlagSetoid n D).iseqv.symm ((predecessor_unique hred ⟨_, hlt⟩ hA).2 _
        (isPredecessor_marshRietschPrefix hred e hd q c ⟨_, hlt⟩ hZ h))
  rcases le_or_gt j word.length with hj | hj
  · have h := hdown (word.length - j) (by omega)
    rwa [Nat.sub_sub_self hj] at h
  · have hp : marshRietschPrefix e q c j = marshRietschPrefix e q c word.length := by
      rw [marshRietschPrefix, marshRietschPrefix, List.take_of_length_le (by simp; omega),
        List.take_of_length_le (by simp)]
    rw [hp, List.take_of_length_le hj.le]
    simpa using hdown 0 (Nat.zero_le _)

/-- For `G_ℓ E• = A P_τ E•`, the upper triangular factors `B_j` of all the prefixes exist,
starting with `B_0 = A`, and satisfy (4.39) and the first equality of (4.40). -/
theorem exists_marshRietsch_chart (hred : (cs).IsReduced word) (e : Subexpression word)
    (hd : IsDistinguished cs e) (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D)
    {A : Matrix (Fin n) (Fin n) D} (hA : InUpperBorel A)
    (hAG : SameFlag (marshRietschPrefix e q c word.length) (A * permBlock (wordPerm word))) :
    ∃ B : ℕ → Matrix (Fin n) (Fin n) D, B 0 = A ∧ (∀ j, InUpperBorel (B j)) ∧
      (∀ j, A * permBlock (wordPerm (word.take j)) = marshRietschPrefix e q c j * B j) ∧
      ∀ j : Fin word.length,
        B j.val * permBlock (adjSwap word[j.val]) = marshRietschFactor e q c j * B (j.val + 1) := by
  have hS := sameFlag_marshRietschPrefix hred e hd q c hA hAG
  choose B hB hpre using hS
  have hB0 : B 0 = A := by
    have h := hpre 0
    rw [marshRietschPrefix_zero, Matrix.one_mul, List.take_zero] at h
    rw [← h]
    simp [wordPerm, permBlock_one]
  refine ⟨B, hB0, hB, hpre, fun j => ?_⟩
  obtain ⟨F, hF⟩ := exists_positionProd_leftInv (word.take j.val)
    ((subexprSteps e).take j.val) (marshRietschParams e q c)
  rw [← marshRietschPrefix_eq_positionProd] at hF
  have h1 := hpre (j.val + 1)
  rw [marshRietschPrefix_succ, wordPerm_take_succ, ← permBlock_mul, ← Matrix.mul_assoc,
    hpre j.val] at h1
  calc B j.val * permBlock (adjSwap word[j.val])
      = F * (marshRietschPrefix e q c j.val * B j.val * permBlock (adjSwap word[j.val])) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc F, hF, Matrix.one_mul]
    _ = F * (marshRietschPrefix e q c j.val * marshRietschFactor e q c j * B (j.val + 1)) := by
        rw [h1]
    _ = marshRietschFactor e q c j * B (j.val + 1) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc F, hF, Matrix.one_mul]

/-- **Lemma 4.38(ii)–(iii), with (4.39) and (4.40).** Let `G_ℓ E• = A P_τ E•` with `A`
invertible upper triangular and put `B_0 = A`. There are invertible upper triangular `B_j`
with `B_{j-1} P_{s_{i_j}} = g_j B_j` (4.39), obtained by the column exchange of Lemma 4.23: its
omission case `ρ(i_j) < ρ(i_j+1)`, `(B_{j-1})_{i_j,i_j+1} ≠ 0`, where `ρ = γ_(j-1)`, applies
precisely at the omitted positions, with `t₋ = q_j`, and otherwise `t₊ = c_j` at a descent and
`t₊ = 0` at an increasing step. Moreover `A P_{τ_(j)} = G_j B_j = L_j P_{γ_(j)} B_j` with `L_j`
lower unitriangular (4.40). Positions `j` are counted from `0`. -/
theorem marshRietsch_chart_compatibility (hred : (cs).IsReduced word) (e : Subexpression word)
    (hd : IsDistinguished cs e) (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D)
    {A : Matrix (Fin n) (Fin n) D} (hA : InUpperBorel A)
    (hAG : SameFlag (marshRietschPrefix e q c word.length) (A * permBlock (wordPerm word))) :
    ∃ B : ℕ → Matrix (Fin n) (Fin n) D, B 0 = A ∧ (∀ j, InUpperBorel (B j)) ∧
      (∀ j : Fin word.length,
        B j.val * permBlock (adjSwap word[j.val]) = marshRietschFactor e q c j * B (j.val + 1) ∧
        (j ∈ subexprOmissions e ↔
          (e.prefixProd cs j.val) (letterLeft word[j.val]) <
            (e.prefixProd cs j.val) (letterRight word[j.val]) ∧
          B j.val (letterLeft word[j.val]) (letterRight word[j.val]) ≠ 0) ∧
        (∀ hj : j ∈ subexprOmissions e, (q ⟨j, hj⟩ : D) =
          B j.val (letterRight word[j.val]) (letterRight word[j.val]) *
            (B j.val (letterLeft word[j.val]) (letterRight word[j.val]))⁻¹) ∧
        (∀ hj : j ∈ subexprDescents e, c ⟨j, hj⟩ =
          B j.val (letterLeft word[j.val]) (letterRight word[j.val]) *
            (B j.val (letterRight word[j.val]) (letterRight word[j.val]))⁻¹) ∧
        (j ∉ subexprOmissions e → j ∉ subexprDescents e →
          B j.val (letterLeft word[j.val]) (letterRight word[j.val]) = 0)) ∧
      ∀ j, j ≤ word.length →
        A * permBlock (wordPerm (word.take j)) = marshRietschPrefix e q c j * B j ∧
        ∃ L, IsLowerUni L ∧ marshRietschPrefix e q c j = L * permBlock (e.prefixProd cs j) := by
  obtain ⟨B, hB0, hB, hpre, hstep⟩ := exists_marshRietsch_chart hred e hd q c hA hAG
  refine ⟨B, hB0, hB, fun j => ⟨hstep j,
    marshRietsch_step_entries e hd q c j (hB j.val) (hB (j.val + 1)) (hstep j)⟩,
    fun j _ => ⟨hpre j, marshRietschPrefix_lower e hd q c j⟩⟩

end Counting
