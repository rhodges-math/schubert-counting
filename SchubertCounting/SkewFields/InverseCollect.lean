module

public import SchubertCounting.SkewFields.InverseStack
public import SchubertCounting.SkewFields.FullPathsWalk

/-! # The collected representation and the series of a representation

* `SkewFields.LinRep.collect R C s e`: start `s C_*`, transitions `N_ℓ C_ℓ`, terminal column `e`.
  For the iterates of the stack recursion, every walk of it expands to a walk of `R` with the
  same group product (`SkewFields.LinRep.walk_of_collect`), so positive cycles persist
  (`SkewFields.LinRep.positiveCycles_collect`).
* `SkewFields.LinRep.seriesOf R hc`: a representation with positive cycles defines the series
  with coefficient `α M_w β` at each reduced word `w`; its support is well ordered by the path
  argument (`SkewFields.goodOn_walks`), and its coefficient function is the
  reduction filter of `R` (`SkewFields.LinRep.wordCoeff_seriesOf`).
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Matrix FreeGroup Set

namespace LinRep

variable {K ι σ : Type*} [Field K] [DecidableEq ι] [Fintype ι] [Fintype σ] [DecidableEq σ]
  (R : LinRep K (ι × Bool) σ)

/-- The collected representation: start `s C_*`, transitions `N_ℓ C_ℓ`, terminal column `e`. -/
def collect (C : Option (ι × Bool) → Matrix σ σ K) (s e : σ → K) : LinRep K (ι × Bool) σ :=
  ⟨s ᵥ* C none, fun ℓ => R.trans ℓ * C (some ℓ), e⟩

/-- Every walk of the collected representation of an iterate expands to a walk of `R` with the
same group product, nonempty if the original walk is. -/
theorem walk_of_collect {t : ℕ} {s e : σ → K} {x y : σ} {w : Word ι}
    (hw : LWalk (R.collect (R.stackIter t) s e).Edge x w y) :
    ∃ W : Word ι, LWalk R.Edge x W y ∧ FreeGroup.mk W = FreeGroup.mk w ∧ (w ≠ [] → W ≠ []) := by
  induction hw with
  | nil v => exact ⟨[], .nil _, rfl, fun h => absurd rfl h⟩
  | @cons u v z ℓ s' e' _ ih =>
    obtain ⟨W, hW, hm, -⟩ := ih
    obtain ⟨m, h₁, h₂⟩ := exists_of_mul_ne_zero (A := R.trans ℓ) e'
    obtain ⟨W₁, w₁, m₁⟩ := R.ret_of_stackIter h₂
    refine ⟨ℓ :: (W₁ ++ W), .cons h₁ (w₁.append hW), ?_, fun _ => List.cons_ne_nil _ _⟩
    rw [← List.singleton_append, ← mul_mk, ← mul_mk, m₁, one_mul, hm, mul_mk]
    rfl

variable [LinearOrder ι] {a : ι → ℤ}

/-- Positive cycles persist in the collected representation of an iterate of the stack recursion. -/
theorem positiveCycles_collect (hc : R.PositiveCycles a) (t : ℕ) (s e : σ → K) :
    (R.collect (R.stackIter t) s e).PositiveCycles a := fun x w hw hwalk => by
  obtain ⟨W, hW, hm, hne⟩ := R.walk_of_collect hwalk
  rw [← hm]
  exact hc x W (hne hw) hW

/-- The edges of the transition graph. -/
def EdgeSet : Type _ := {e : σ × (ι × Bool) × σ // R.trans e.2.1 e.1 e.2.2 ≠ 0}

/-- A representation has finitely many edges. -/
instance : Finite R.EdgeSet := Subtype.finite

/-- Source, letter and target of an edge. -/
def EdgeSet.src {R : LinRep K (ι × Bool) σ} (e : R.EdgeSet) : σ := e.1.1

/-- The letter of an edge. -/
def EdgeSet.letter {R : LinRep K (ι × Bool) σ} (e : R.EdgeSet) : ι × Bool := e.1.2.1

/-- The target of an edge. -/
def EdgeSet.tgt {R : LinRep K (ι × Bool) σ} (e : R.EdgeSet) : σ := e.1.2.2

omit [LinearOrder ι] [DecidableEq ι] [Fintype ι] [Fintype σ] [DecidableEq σ] in
/-- A letter walk is spelled by a walk along edges of the transition graph. -/
theorem exists_edges {i j : σ} {w : Word ι} (h : LWalk R.Edge i w j) :
    ∃ c : List R.EdgeSet, IsWalk EdgeSet.src EdgeSet.tgt i c j ∧ c.map EdgeSet.letter = w := by
  induction h with
  | nil v => exact ⟨[], .nil v, rfl⟩
  | @cons u v z ℓ s e _ ih =>
    obtain ⟨c, hc, hm⟩ := ih
    exact ⟨⟨(u, ℓ, v), e⟩ :: c, IsWalk.cons (e := (⟨(u, ℓ, v), e⟩ : R.EdgeSet)) hc,
      by show ℓ :: c.map EdgeSet.letter = ℓ :: s; rw [hm]⟩

omit [LinearOrder ι] [DecidableEq ι] [Fintype ι] [Fintype σ] [DecidableEq σ] in
/-- A walk along edges of the transition graph is a letter walk spelling the letters of the edges.
-/
theorem walk_of_edges {i j : σ} {c : List R.EdgeSet}
    (h : IsWalk EdgeSet.src EdgeSet.tgt i c j) : LWalk R.Edge i (c.map EdgeSet.letter) j := by
  induction h with
  | nil v => exact .nil v
  | @cons e l z _ ih => exact .cons e.2 ih

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype ι] [LinearOrder ι] in
/-- The product along a walk of edges is the group element of the word it spells. -/
theorem wprod_eq (c : List R.EdgeSet) :
    wprod (fun e : R.EdgeSet => wordElt a [e.letter]) c = wordElt a (c.map EdgeSet.letter) := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    rw [wprod, List.map_cons, List.prod_cons, ← wprod, ih, List.map_cons,
      ← wordElt_append, List.singleton_append]

omit [DecidableEq ι] [DecidableEq σ] in
/-- With positive cycles, the products of the walks between two states are well ordered. -/
theorem isPWO_walks (hc : R.PositiveCycles a) (i j : σ) :
    {g | ∃ w, LWalk R.Edge i w j ∧ wordElt a w = g}.IsPWO := by
  have hg := goodOn_walks (src := EdgeSet.src) (tgt := EdgeSet.tgt)
    (lab := fun e : R.EdgeSet => wordElt a [e.letter]) (fun v c hcw hne => by
      rw [wprod_eq]
      exact hc v _ (by simpa using hne) (R.walk_of_edges hcw)) i j
  refine hg.1.mono ?_
  rintro g ⟨w, hw, rfl⟩
  obtain ⟨c, hcw, rfl⟩ := R.exists_edges hw
  exact ⟨c, hcw, R.wprod_eq c⟩

omit [Fintype ι] [Fintype σ] [DecidableEq σ] [LinearOrder ι] in
/-- The group element of the reduced word of `g` is `g`. -/
theorem wordElt_toWord (g : CostGroup ι a) : wordElt a ((costProj a).π g).toWord = g := by
  rw [wordElt, FreeGroup.mk_toWord]
  rfl

omit [LinearOrder ι] [DecidableEq ι] [Fintype ι] in
/-- A word with nonzero value has a nonzero entry of `M_w` between a nonzero start and a nonzero
terminal state. -/
theorem exists_mat_ne_zero {w : Word ι} (h : R.eval w ≠ 0) :
    ∃ i j, R.start i ≠ 0 ∧ R.term j ≠ 0 ∧ R.mat w i j ≠ 0 := by
  rw [eval, dotProduct] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [mulVec, dotProduct] at hi
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hi)
  exact ⟨i, j, left_ne_zero_of_mul hi, right_ne_zero_of_mul hj, left_ne_zero_of_mul hj⟩

/-- With positive cycles, the group elements of the words of nonzero value form a well-ordered set.
-/
theorem isPWO_support_eval (hc : R.PositiveCycles a) :
    (Function.support fun g : CostGroup ι a => R.eval ((costProj a).π g).toWord).IsPWO := by
  classical
  have key : ∀ T : Finset (σ × σ),
      (⋃ p ∈ T, {g | ∃ w, LWalk R.Edge p.1 w p.2 ∧ wordElt a w = g}).IsPWO := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (R.isPWO_walks hc p.1 p.2).union ih
  refine (key Finset.univ).mono fun g hg => ?_
  obtain ⟨i, j, -, -, hij⟩ := R.exists_mat_ne_zero hg
  exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ (i, j)))
    ⟨_, R.walk_of_mat_ne_zero hij, wordElt_toWord g⟩

/-- **The series of a representation with positive cycles**: coefficient `α M_w β` at each
reduced word `w`. -/
def seriesOf (hc : R.PositiveCycles a) : SeriesField K ι a :=
  ⟨fun g => R.eval ((costProj a).π g).toWord, R.isPWO_support_eval hc⟩

/-- The coefficient function of `seriesOf R` is the reduction filter of `R`. -/
theorem wordCoeff_seriesOf (hc : R.PositiveCycles a) :
    (CentralCoeffs.free K a).wordCoeff (R.seriesOf hc) = (filter R).eval := by
  classical
  funext w
  rw [eval_filter, wordCoeff_free]
  by_cases hw : FreeGroup.IsReduced w
  · rw [ite_eq_left hw, ite_eq_left hw]
    change R.eval ((costProj a).π ((costProj a).σ (FreeGroup.mk w))).toWord = _
    rw [(costProj a).π_σ, toWord_mk, hw.reduce_eq]
  · rw [ite_eq_right hw, ite_eq_right hw]

end LinRep

end SkewFields
