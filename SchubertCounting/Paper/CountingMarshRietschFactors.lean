module

public import SchubertCounting.Paper.CountingMarshRietschSubexpr

/-! # Distinguished subexpressions and the Marsh–Rietsch factors

Definition 2.20 is `BruhatIntervals.Subexpression` with its partial products
`Subexpression.prefixProd`, `IsDistinguished` and `IsPositive`. Here are its omitted positions
`J°` and descents `J⁻`, the equivalent descriptions of Definition 2.20, and the factors `g_j` of
Construction 2.22, with ordinary permutation matrices: `P_{s_{i_j}}` at an increasing step,
`y_{i_j}(q_j) = I + q_jE_{i_j+1,i_j}` at an omission, and
`x_{i_j}(c_j)P_{s_{i_j}} = (I + c_jE_{i_j,i_j+1})P_{s_{i_j}}` at a descent. Their prefix products
`G_j = g_1 ⋯ g_j` are prefixes of a Deodhar product (`marshRietschPrefix_eq_deodharProd`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA MarshRietsch

variable {n : ℕ} {D : Type*} [DivisionRing D] {word : List (Fin (n - 1))}
local notation "cs" => permutationCoxeterSystem n

/-- The omitted positions `J°` of a subexpression (Definition 2.20, Construction 2.22). -/
def subexprOmissions (e : Subexpression word) : Set (Fin word.length) :=
  {j | e.choiceAt j = false}

/-- The descents `J⁻` of a subexpression: the positions `j` at which right multiplication of
`γ_(j-1)` by `s_{i_j}` decreases its length (Definition 2.20). -/
def subexprDescents (e : Subexpression word) : Set (Fin word.length) :=
  {j | (cs).IsRightDescent (e.prefixProd cs j.val) word[j.val]}

/-- **Definition 2.20.** A subexpression is distinguished exactly when it selects `s_{i_j}`
at every descent. -/
theorem isDistinguished_iff_selects_descents (e : Subexpression word) :
    IsDistinguished cs e ↔ ∀ j ∈ subexprDescents e, e.choiceAt j = true :=
  isDistinguished_iff_forced cs e

/-- **Definition 2.20.** A distinguished subexpression is positive distinguished, i.e. has no
descents, exactly when `γ_(j-1) ≤ γ_(j) ≤ γ_(j-1)s_{i_j}` for all `j`. -/
theorem noDescents_iff_isPositive (e : Subexpression word) (hd : IsDistinguished cs e) :
    subexprDescents e = ∅ ↔ IsPositive cs e := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · exact fun h => ((positive_distinguished_iff cs e).mpr fun j => h j).2
  · exact fun h j => (positive_distinguished_iff cs e).mp ⟨hd, h⟩ j

/-- Equal adjacent partial products occur exactly at the omitted positions. -/
theorem mem_subexprOmissions_iff (e : Subexpression word) (j : Fin word.length) :
    j ∈ subexprOmissions e ↔ e.prefixProd cs j.val = e.prefixProd cs (j.val + 1) :=
  (Subexpression.equalSteps_iff_choiceAt cs e j).symm

/-- A decreasing step is a descent. -/
theorem mem_subexprDescents_of_negative (e : Subexpression word) {j : Fin word.length}
    (h : j ∈ negativeSteps cs e) : j ∈ subexprDescents e :=
  ((mem_negativeSteps_iff e j).mp h).2

/-- For a distinguished subexpression the descents are the decreasing steps. -/
theorem mem_negativeSteps_of_descent (e : Subexpression word) (hd : IsDistinguished cs e)
    {j : Fin word.length} (h : j ∈ subexprDescents e) : j ∈ negativeSteps cs e :=
  (mem_negativeSteps_iff e j).mpr ⟨(isDistinguished_iff_selects_descents e).mp hd j h, h⟩

open Classical in
/-- **The factor `g_j` of Construction 2.22**: `y_{i_j}(q_j)` if `γ_(j-1) = γ_(j)`,
`x_{i_j}(c_j) P_{s_{i_j}}` if `γ_(j-1) > γ_(j)`, and `P_{s_{i_j}}` if `γ_(j-1) < γ_(j)`. -/
noncomputable def marshRietschFactor (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) (j : Fin word.length) : Matrix (Fin n) (Fin n) D :=
  if h : e.prefixProd cs j.val = e.prefixProd cs (j.val + 1) then
    shear (letterRight word[j.val]) (letterLeft word[j.val])
      (q ⟨j, (mem_subexprOmissions_iff e j).mpr h⟩ : D)
  else if h' : j ∈ negativeSteps cs e then
    shear (letterLeft word[j.val]) (letterRight word[j.val])
      (c ⟨j, mem_subexprDescents_of_negative e h'⟩) * permBlock (adjSwap word[j.val])
  else permBlock (adjSwap word[j.val])

/-- **The prefix products** `G_j = g_1 ⋯ g_j` of Construction 2.22 and Lemma 4.38, with
`G_0 = I`. -/
noncomputable def marshRietschPrefix (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) (j : ℕ) : Matrix (Fin n) (Fin n) D :=
  ((List.ofFn (marshRietschFactor e q c)).take j).prod

open Classical in
/-- The parameters of Construction 2.22 placed at their positions, `0` elsewhere. -/
noncomputable def marshRietschParams (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) (j : ℕ) : D :=
  if h : j < word.length then
    if h₁ : (⟨j, h⟩ : Fin word.length) ∈ subexprOmissions e then (q ⟨_, h₁⟩ : D)
    else if h₂ : (⟨j, h⟩ : Fin word.length) ∈ subexprDescents e then c ⟨_, h₂⟩ else 0
  else 0

/-- The steps of a subexpression read from the identity. -/
abbrev subexprSteps (e : Subexpression word) : List DeodharStep := stepsFrom 1 word e.choices

/-- There is one step for each letter. -/
theorem length_subexprSteps (e : Subexpression word) :
    (subexprSteps e).length = word.length :=
  length_stepsFrom 1 word e.choices e.length_choices

open Classical in
/-- The steps of a subexpression: `stay` on omissions, `down` on decreasing steps and `up`
otherwise. -/
theorem getElem_subexprSteps (e : Subexpression word) (j : Fin word.length) :
    (subexprSteps e)[j.val]'(by rw [length_subexprSteps]; exact j.isLt) =
      if j ∈ subexprOmissions e then DeodharStep.stay
      else if j ∈ negativeSteps cs e then DeodharStep.down else DeodharStep.up := by
  rw [getElem_stepsFrom 1 e j.val j.isLt]
  have hj : (⟨j.val, j.isLt⟩ : Fin word.length) = j := rfl
  rw [hj]
  by_cases hc : e.choiceAt j = true
  · have h₁ : j ∉ subexprOmissions e := by simp [subexprOmissions, hc]
    simp only [hc, h₁, one_mul, ↓reduceIte, mem_negativeSteps_iff, true_and,
      isRightDescent_iff_letters]
  · have h₁ : j ∈ subexprOmissions e := by simpa [subexprOmissions] using hc
    simp only [hc, h₁, Bool.false_eq_true, ↓reduceIte]

/-- Each factor is the step matrix at its position with its positional parameter. -/
theorem marshRietschFactor_eq (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) (j : Fin word.length) :
    marshRietschFactor e q c j = stepMatrix word[j.val]
      ((subexprSteps e)[j.val]'(by rw [length_subexprSteps]; exact j.isLt))
      (marshRietschParams e q c j.val) := by
  rw [getElem_subexprSteps]
  have hj : (⟨j.val, j.isLt⟩ : Fin word.length) = j := rfl
  by_cases h₁ : j ∈ subexprOmissions e
  · have h := (mem_subexprOmissions_iff e j).mp h₁
    simp only [marshRietschFactor, h, h₁, marshRietschParams, j.isLt, hj, ↓reduceDIte,
      ↓reduceIte, stepMatrix]
  · have h := mt (mem_subexprOmissions_iff e j).mpr h₁
    by_cases h₂ : j ∈ negativeSteps cs e
    · have h₃ := mem_subexprDescents_of_negative e h₂
      simp only [marshRietschFactor, h, h₁, h₂, h₃, marshRietschParams, j.isLt, hj,
        ↓reduceDIte, ↓reduceIte, stepMatrix]
    · simp only [marshRietschFactor, h, h₂, h₁, ↓reduceDIte, ↓reduceIte, stepMatrix]

/-- A product of step matrices listed by positions is a positional product. -/
theorem prod_take_ofFn_eq_positionProd (word : List (Fin (n - 1))) (steps : List DeodharStep)
    (p : ℕ → D) (hlen : steps.length = word.length)
    (f : Fin word.length → Matrix (Fin n) (Fin n) D)
    (hf : ∀ j : Fin word.length,
      f j = stepMatrix word[j.val] (steps[j.val]'(by rw [hlen]; exact j.isLt)) (p j.val))
    (k : ℕ) : ((List.ofFn f).take k).prod = positionProd (word.take k) (steps.take k) p := by
  induction word generalizing steps p k with
  | nil => simp [positionProd]
  | cons i word ih =>
    cases steps with
    | nil => simp at hlen
    | cons s steps =>
      have hlen' : steps.length = word.length := by simpa using hlen
      cases k with
      | zero => simp [positionProd]
      | succ k =>
        rw [List.ofFn_succ, List.take_succ_cons, List.prod_cons, List.take_succ_cons,
          List.take_succ_cons, positionProd, hf 0,
          ih steps (fun j => p (j + 1)) hlen' (fun j => f j.succ) (fun j => hf j.succ) k]
        rfl

/-- The prefix products are positional products along the steps of the subexpression. -/
theorem marshRietschPrefix_eq_positionProd (e : Subexpression word)
    (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) (k : ℕ) :
    marshRietschPrefix e q c k =
      positionProd (word.take k) ((subexprSteps e).take k) (marshRietschParams e q c) :=
  prod_take_ofFn_eq_positionProd word (subexprSteps e) _ (length_subexprSteps e) _
    (marshRietschFactor_eq e q c) k

/-- The prefix products are prefixes of a Deodhar product along the steps of the
subexpression. -/
theorem marshRietschPrefix_eq_deodharProd (e : Subexpression word)
    (q : subexprOmissions e → Dˣ) (c : subexprDescents e → D) (k : ℕ) :
    marshRietschPrefix e q c k = deodharProd (word.take k) ((subexprSteps e).take k)
      (compressParams (subexprSteps e) (marshRietschParams e q c)) := by
  rw [marshRietschPrefix_eq_positionProd, positionProd_take_eq]

/-- `G_{j+1} = G_j g_{j+1}`. -/
theorem marshRietschPrefix_succ (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) (j : Fin word.length) :
    marshRietschPrefix e q c (j.val + 1) =
      marshRietschPrefix e q c j.val * marshRietschFactor e q c j := by
  rw [marshRietschPrefix, marshRietschPrefix, List.take_add_one, List.prod_append,
    List.getElem?_ofFn]
  simp [j.isLt]

/-- `G_0 = I`. -/
theorem marshRietschPrefix_zero (e : Subexpression word) (q : subexprOmissions e → Dˣ)
    (c : subexprDescents e → D) : marshRietschPrefix e q c 0 = 1 := by
  simp [marshRietschPrefix]

end Counting
