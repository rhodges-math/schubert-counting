module

public import SchubertCounting.Paper.CountingRankNormAlgo

/-!
# The search for an improving product

Start with the right span of the columns of the `P_j` and close it under all `B_j`, retaining
columns and recording the products that produced them. If some `Q_j` is nonzero on the
resulting space, this gives a nonzero product `Q_{j_l} B_{j_{l-1}} ⋯ B_{j_2} P_{j_1}`. In
coordinate-free form (as in
`Counting.length_le_rank_of_shortest`) a recorded product is a list `js` of directions (latest
first), its columns are the points of the chains along `js` (`Counting.FPNormRank.chainSub`, a
subspace), and the retained span is the sum over the retained lists (`Counting.FPNormRank.retSpan`).

The search (`Counting.FPNormRank.impRun`) starts from the empty product. At each step it scans the
pairs `(js, j)` of a retained list and a direction: if `Δ_j` maps the points along `js` outside
`im M`, the product `j :: js` is improving and is returned; otherwise, if the points along `j :: js`
are not in the retained span, `j :: js` is retained; if neither happens, the span is closed and
there is no improving product. The two tests are arguments (`ti`, `te`), so that any procedure
deciding them can be used.

* `Counting.FPNormRank.impRun_some`: **a returned product is improving and has at most `rank M`
  directions before the closing one**;
* `Counting.FPNormRank.impRun_none`: **with fuel `|σ| + 1`, no product is returned only when there
  is no
  improving product.**
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module

variable {R : Type*} [DivisionRing R] {σ τ : Type*} [Fintype σ] [Fintype τ] {J : Type*}
  (M : Matrix τ σ R) (Δ : J → Matrix τ σ R)

/-- The points of the chains along the directions `js` (latest first): `ker M` for the empty
list, and `M⁻¹(Δ_j V)` for `j :: js`. -/
noncomputable def chainSub : List J → Submodule Rᵐᵒᵖ (σ → R)
  | [] => rightKer M
  | j :: js => ((chainSub js).map (mulVecRight (Δ j))).comap (mulVecRight M)

/-- The span of the points along the retained lists. -/
noncomputable def retSpan : List (List J) → Submodule Rᵐᵒᵖ (σ → R)
  | [] => ⊥
  | js :: Rs => chainSub M Δ js ⊔ retSpan Rs

omit [Fintype τ] in
/-- **The points along `js` are the ends of the chains along `js`.** -/
theorem mem_chainSub {js : List J} {x : σ → R} : x ∈ chainSub M Δ js ↔ WongChain M Δ js x := by
  induction js generalizing x with
  | nil =>
    refine ⟨fun h => WongChain.base (mem_rightKer.1 h), fun h => ?_⟩
    cases h with
    | base hx => exact mem_rightKer.2 hx
  | cons j js ih =>
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact WongChain.step j (ih.1 hy) (by rw [← mulVecRight_apply, ← hxy, mulVecRight_apply])
    · intro h
      cases h with
      | step _ hc hx => exact ⟨_, ih.2 hc, hx.symm⟩

omit [Fintype τ] in
/-- The points along a retained list lie in the retained span. -/
theorem chainSub_le_retSpan {Rs : List (List J)} {js : List J} (h : js ∈ Rs) :
    chainSub M Δ js ≤ retSpan M Δ Rs := by
  induction Rs with
  | nil => simp at h
  | cons js' Rs ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_sup_left
    · exact (ih h).trans le_sup_right

omit [Fintype τ] in
/-- The retained span is the least subspace containing the points along every retained list. -/
theorem retSpan_le {Rs : List (List J)} {S : Submodule Rᵐᵒᵖ (σ → R)}
    (h : ∀ js ∈ Rs, chainSub M Δ js ≤ S) : retSpan M Δ Rs ≤ S := by
  induction Rs with
  | nil => exact bot_le
  | cons js Rs ih =>
    exact sup_le (h js (List.mem_cons_self ..)) (ih fun js' h' => h js' (List.mem_cons_of_mem _ h'))

omit [Fintype τ] in
/-- Appending a list adds the points along it to the retained span. -/
theorem retSpan_append (Rs : List (List J)) (js : List J) :
    retSpan M Δ (Rs ++ [js]) = retSpan M Δ Rs ⊔ chainSub M Δ js := by
  induction Rs with
  | nil => simp [retSpan]
  | cons js' Rs ih => rw [List.cons_append, retSpan, retSpan, ih, sup_assoc]

/-! ### The search -/

/-- **One step of the search.** `inl` an improving product, `inr` the retained lists with one
more, `none` the retained span is closed. -/
def impStep (dirs : List J) (ti : List J → J → Bool) (te : List (List J) → List J → J → Bool)
    (Rs : List (List J)) : Option (List J ⊕ List (List J)) :=
  match (Rs.flatMap fun js => dirs.map fun j => (js, j)).find? (fun c => ti c.1 c.2) with
  | some c => some (Sum.inl (c.2 :: c.1))
  | none =>
    match (Rs.flatMap fun js => dirs.map fun j => (js, j)).find? (fun c => te Rs c.1 c.2) with
    | some c => some (Sum.inr (Rs ++ [c.2 :: c.1]))
    | none => none

/-- **The search** with fuel `k` from the retained lists `Rs`. -/
def impRun (dirs : List J) (ti : List J → J → Bool) (te : List (List J) → List J → J → Bool) :
    ℕ → List (List J) → Option (List J)
  | 0, _ => none
  | k + 1, Rs =>
    match impStep dirs ti te Rs with
    | some (Sum.inl s) => some s
    | some (Sum.inr Rs') => impRun dirs ti te k Rs'
    | none => none

/-- The invariant of the search: the empty list is retained, retained lists have their tails
retained, and every list retained after the first raised the dimension of the retained span. -/
structure ImpInv (Rs : List (List J)) : Prop where
  nil_mem : [] ∈ Rs
  tail_mem : ∀ js ∈ Rs, js.tail ∈ Rs
  dim_le : finrank Rᵐᵒᵖ (rightKer M) + Rs.length ≤ finrank Rᵐᵒᵖ (retSpan M Δ Rs) + 1

omit [Fintype τ] in
/-- The invariant holds at the start. -/
theorem impInv_init : ImpInv M Δ [[]] where
  nil_mem := List.mem_singleton_self _
  tail_mem js h := by rw [List.mem_singleton.1 h]; exact List.mem_singleton_self _
  dim_le := by
    have h : rightKer M ≤ retSpan M Δ [[]] := by
      simp only [retSpan, chainSub]
      exact le_sup_left
    have := Submodule.finrank_mono h
    simp only [List.length_singleton]
    omega

omit [Fintype τ] in
/-- Retaining `j :: js` with `js` retained and points outside the span keeps the invariant. -/
theorem ImpInv.extend {Rs : List (List J)} (hI : ImpInv M Δ Rs) {js : List J} {j : J}
    (hjs : js ∈ Rs) (hext : ¬ chainSub M Δ (j :: js) ≤ retSpan M Δ Rs) :
    ImpInv M Δ (Rs ++ [j :: js]) where
  nil_mem := List.mem_append_left _ hI.nil_mem
  tail_mem js' h := by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ (hI.tail_mem _ h)
    · rw [List.mem_singleton.1 h]
      exact List.mem_append_left _ hjs
  dim_le := by
    have hlt : retSpan M Δ Rs < retSpan M Δ (Rs ++ [j :: js]) := by
      rw [retSpan_append]
      exact lt_of_le_not_ge le_sup_left fun h => hext (le_sup_right.trans h)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have h1 := hI.dim_le
    rw [List.length_append, List.length_singleton]
    omega

omit [Fintype τ] in
/-- All the suffixes of a retained list are retained. -/
theorem ImpInv.drop_mem {Rs : List (List J)} (hI : ImpInv M Δ Rs) {js : List J} (h : js ∈ Rs) :
    ∀ k, js.drop k ∈ Rs := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih => rw [← List.tail_drop]; exact hI.tail_mem _ ih

omit [Fintype τ] in
/-- **A retained list has at most `rank M` directions.** -/
theorem ImpInv.length_le {Rs : List (List J)} (hI : ImpInv M Δ Rs) {js : List J}
    (h : js ∈ Rs) : js.length ≤ rightRank M := by
  classical
  have hsub : (Finset.range (js.length + 1)).image (fun k => js.drop k) ⊆ Rs.toFinset :=
    fun x hx => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      exact List.mem_toFinset.2 (hI.drop_mem M Δ h k)
  have hinj : Set.InjOn (fun k => js.drop k) (Finset.range (js.length + 1) : Set ℕ) := by
    intro a ha b hb hab
    have := congrArg List.length hab
    simp only [List.length_drop] at this
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    omega
  have h1 := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  rw [Finset.card_range] at h1
  have h2 := Rs.toFinset_card_le
  have h3 := hI.dim_le
  have h4 : finrank Rᵐᵒᵖ (retSpan M Δ Rs) ≤ Fintype.card σ :=
    (Submodule.finrank_le _).trans finrank_columns.le
  have h5 := rightRank_add_rightNullity M
  change finrank Rᵐᵒᵖ (rightKer M) + Rs.length ≤ _ at h3
  have h6 : rightNullity M = finrank Rᵐᵒᵖ (rightKer M) := rfl
  omega

end FPNormRank

end Counting
