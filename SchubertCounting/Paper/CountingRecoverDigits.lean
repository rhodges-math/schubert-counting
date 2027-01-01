module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Aesop.Constants
public import Aesop.Exception
public import Aesop.Forward.State.ApplyGoalDiff
public import Aesop.Forward.State.Initial
public import Aesop.Script.OptimizeSyntax
public import Aesop.Script.StructureDynamic
public import Aesop.Script.StructureStatic
public import Aesop.Script.UScriptToSScript
public import Aesop.Script.Util
public import Aesop.Search.Expansion.Basic
public import Aesop.Search.Expansion.Simp
public import Aesop.Search.Queue
public import Aesop.Tree.Free
public import Aesop.Tree.Stats
public import Aesop.Util.EqualUpToIds
public import Aesop.Util.Tactic
public import Aesop.Util.Tactic.Unfold
public import Aesop.Util.UnionFind
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import ImportGraph.Lean.Syntax
public import Init.Control.Option
public import Init.Control.Reader
public import Init.Control.State
public import Init.Control.StateRef
public import Init.Core
public import Lean.Data.Json.FromToJson.Extra
public import Lean.Elab.Attributes
public import Lean.Elab.ConfigEval.Commands
public import Lean.Elab.ConfigEval.DeriveEvalExpr
public import Lean.Elab.ConfigEval.DeriveEvalTerm
public import Lean.Elab.ConfigEval.MetaInstances
public import Lean.Elab.InfoTree.Types
public import Lean.Elab.Term
public import Lean.ExtraModUses
public import Lean.Meta.CollectMVars
public import Lean.Meta.DiscrTree.Main
public import Lean.Meta.Hint
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Assert
public import Lean.Meta.Tactic.Clear
public import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Digits at distinct exponents

For digits `dᵢ < B` placed at distinct exponents `r i`, the reading `∑ᵢ dᵢ B^{r i}`
(`Counting.digitSum`) has two properties used to select a vertex by a perturbed objective:
* the digit at the largest exponent where two digit families differ decides the comparison of
  their readings (`Counting.digitSum_lt_of_first`);
* every digit is recovered by division with remainder (`Counting.digit_digitSum`), so the reading
  determines the digits (`Counting.digitSum_injective`).
-/

@[expose] public section

namespace Counting

open Finset

variable {ι : Type*} [Fintype ι] {B : ℕ} {r : ι → ℕ}

/-- The reading `∑ᵢ dᵢ B^{r i}` of the digits `dᵢ` placed at the exponents `r i`. -/
def digitSum (B : ℕ) (r : ι → ℕ) (d : ι → ℕ) : ℕ := ∑ i, d i * B ^ r i

/-- `∑_{s < t} (B - 1) B^s = B^t - 1`, in the form `∑_{s < t} (B - 1) B^s + 1 = B^t`. -/
theorem sum_range_digits (hB : 0 < B) (t : ℕ) :
    ∑ s ∈ range t, (B - 1) * B ^ s + 1 = B ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, add_right_comm, ih, pow_succ]
    have : B - 1 + 1 = B := Nat.sub_add_cancel hB
    calc B ^ t + (B - 1) * B ^ t = B ^ t * (B - 1 + 1) := by ring
      _ = B ^ t * B := by rw [this]

variable (hr : Function.Injective r) {d d' : ι → ℕ}
include hr

/-- **Low digits.** Digits below `B` at distinct exponents below `t` read to less than `B^t`. -/
theorem sum_filter_lt_pow (hB : 0 < B) (hd : ∀ i, d i < B) (t : ℕ) :
    ∑ i ∈ univ.filter (fun i => r i < t), d i * B ^ r i < B ^ t := by
  classical
  have h1 : ∑ i ∈ univ.filter (fun i => r i < t), d i * B ^ r i ≤
      ∑ i ∈ univ.filter (fun i => r i < t), (B - 1) * B ^ r i :=
    sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hd i))
  have h2 : ∑ i ∈ univ.filter (fun i => r i < t), (B - 1) * B ^ r i =
      ∑ s ∈ (univ.filter (fun i => r i < t)).image r, (B - 1) * B ^ s :=
    (sum_image (f := fun s => (B - 1) * B ^ s) fun i _ j _ h => hr h).symm
  have h3 : ∑ s ∈ (univ.filter (fun i => r i < t)).image r, (B - 1) * B ^ s ≤
      ∑ s ∈ range t, (B - 1) * B ^ s := by
    apply sum_le_sum_of_subset
    intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
    exact mem_range.2 (mem_filter.1 hi).2
  have h4 := sum_range_digits hB t
  omega

/-- The reading splits at the exponent `r j`: the digits above, the digit `j`, the digits
below. -/
theorem digitSum_split (j : ι) : digitSum B r d =
    ∑ i ∈ univ.filter (fun i => r j < r i), d i * B ^ r i + d j * B ^ r j +
      ∑ i ∈ univ.filter (fun i => r i < r j), d i * B ^ r i := by
  classical
  have hle : ∑ i ∈ univ.filter (fun i => ¬ r j < r i), d i * B ^ r i =
      d j * B ^ r j + ∑ i ∈ univ.filter (fun i => r i < r j), d i * B ^ r i := by
    have hj : j ∈ univ.filter (fun i => ¬ r j < r i) := mem_filter.2 ⟨mem_univ _, lt_irrefl _⟩
    rw [← add_sum_erase _ _ hj]
    congr 1
    apply sum_congr _ fun _ _ => rfl
    ext i
    simp only [mem_erase, mem_filter, mem_univ, true_and, not_lt]
    constructor
    · rintro ⟨hij, hle⟩
      exact lt_of_le_of_ne hle fun h => hij (hr h)
    · intro h
      exact ⟨fun hij => by rw [hij] at h; exact lt_irrefl _ h, h.le⟩
  rw [digitSum, ← sum_filter_add_sum_filter_not univ (fun i => r j < r i), hle, add_assoc]

/-- **The first differing digit decides.** If the digits agree at every exponent above `r j` and
`d j < d' j`, the reading of `d` is smaller. -/
theorem digitSum_lt_of_first (hB : 0 < B) (hd : ∀ i, d i < B) {j : ι} (hlt : d j < d' j)
    (hhi : ∀ i, r j < r i → d i = d' i) : digitSum B r d < digitSum B r d' := by
  classical
  rw [digitSum_split hr j, digitSum_split hr j (d := d')]
  have hH : ∑ i ∈ univ.filter (fun i => r j < r i), d i * B ^ r i =
      ∑ i ∈ univ.filter (fun i => r j < r i), d' i * B ^ r i :=
    sum_congr rfl fun i hi => by rw [hhi i (mem_filter.1 hi).2]
  have hL := sum_filter_lt_pow hr hB hd (r j)
  have hP : d j * B ^ r j + B ^ r j ≤ d' j * B ^ r j := by
    have := Nat.mul_le_mul_right (B ^ r j) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    exact this
  omega

/-- **Decoding.** The digit at the exponent `r j` is `⌊S / B^{r j}⌋ mod B`. -/
theorem digit_digitSum (hB : 0 < B) (hd : ∀ i, d i < B) (j : ι) :
    digitSum B r d / B ^ r j % B = d j := by
  classical
  rw [digitSum_split hr j]
  set H := ∑ i ∈ univ.filter (fun i => r j < r i), d i * B ^ r i
  set L := ∑ i ∈ univ.filter (fun i => r i < r j), d i * B ^ r i
  have hL : L < B ^ r j := sum_filter_lt_pow hr hB hd (r j)
  have hdvd : B ^ (r j + 1) ∣ H := dvd_sum fun i hi =>
    Dvd.dvd.mul_left (pow_dvd_pow B (mem_filter.1 hi).2) _
  obtain ⟨c, hc⟩ := hdvd
  have hpos : 0 < B ^ r j := pow_pos hB _
  have hsplit : H + d j * B ^ r j + L = L + B ^ r j * (B * c + d j) := by
    rw [hc, pow_succ]; ring
  rw [hsplit, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hL, zero_add,
    Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hd j)]

/-- The reading determines the digits. -/
theorem digitSum_injective (hB : 0 < B) (hd : ∀ i, d i < B) (hd' : ∀ i, d' i < B)
    (h : digitSum B r d = digitSum B r d') : d = d' := by
  funext j
  rw [← digit_digitSum hr hB hd j, ← digit_digitSum hr hB hd' j, h]

/-- The reading of digits below `B` at exponents below `t` is below `B^t`. -/
theorem digitSum_lt_pow (hB : 0 < B) (hd : ∀ i, d i < B) {t : ℕ} (ht : ∀ i, r i < t) :
    digitSum B r d < B ^ t := by
  classical
  have := sum_filter_lt_pow hr hB hd t
  rwa [filter_true_of_mem fun i _ => ht i] at this

end Counting
