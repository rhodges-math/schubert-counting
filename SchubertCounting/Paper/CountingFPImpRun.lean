module

public import SchubertCounting.Paper.CountingFPImpSearch

/-!
# Correctness of the search for an improving product

* `Counting.FPNormRank.comap_retSpan_le`: when no direction maps the points along a retained list
  outside `im M`, the lifts of the directions applied to the retained span stay in any space
  containing `ker M` and the points along the extended lists ("close it under all `B_j`");
* `Counting.FPNormRank.impRun_spec`: **the search returns an improving product with at most `rank M`
  directions before the closing one, or `none` exactly when no product is improving**, given
  enough fuel.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module

variable {R : Type*} [DivisionRing R] {σ τ : Type*} [Fintype σ] [Fintype τ] {J : Type*}
  {M : Matrix τ σ R} {Δ : J → Matrix τ σ R}

omit [Fintype τ] in
/-- **Closing the retained span.** -/
theorem comap_retSpan_le {j : J} {S : Submodule Rᵐᵒᵖ (σ → R)} (hk : rightKer M ≤ S) :
    ∀ {Rs : List (List J)},
      (∀ js ∈ Rs, (chainSub M Δ js).map (mulVecRight (Δ j)) ≤ LinearMap.range (mulVecRight M)) →
      (∀ js ∈ Rs, chainSub M Δ (j :: js) ≤ S) →
      ((retSpan M Δ Rs).map (mulVecRight (Δ j))).comap (mulVecRight M) ≤ S
  | [], _, _ => by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hy0 : y = 0 := (Submodule.mem_bot _).1 hy
    refine hk (mem_rightKer.2 ?_)
    rw [← mulVecRight_apply, ← hxy, hy0, map_zero]
  | js :: Rs, h1, h2 => by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨x₁, hx₁⟩ := h1 js (List.mem_cons_self ..) ⟨y₁, hy₁, rfl⟩
    have hR : retSpan M Δ Rs ≤ (LinearMap.range (mulVecRight M)).comap (mulVecRight (Δ j)) :=
      retSpan_le M Δ fun js' h' => Submodule.map_le_iff_le_comap.1
        (h1 js' (List.mem_cons_of_mem _ h'))
    obtain ⟨x₂, hx₂⟩ := hR hy₂
    have hm₁ : x₁ ∈ chainSub M Δ (j :: js) := ⟨y₁, hy₁, hx₁.symm⟩
    have hm₂ : x₂ ∈ S := comap_retSpan_le hk (Rs := Rs)
      (fun js' h' => h1 js' (List.mem_cons_of_mem _ h'))
      (fun js' h' => h2 js' (List.mem_cons_of_mem _ h')) ⟨y₂, hy₂, hx₂.symm⟩
    have h0 : x - x₁ - x₂ ∈ S := hk (by
      rw [mem_rightKer, ← mulVecRight_apply, map_sub, map_sub, ← hxy, hx₁, hx₂, map_add]
      abel)
    have := S.add_mem (S.add_mem h0 (h2 js (List.mem_cons_self ..) hm₁)) hm₂
    have e : x - x₁ - x₂ + x₁ + x₂ = x := by abel
    rwa [e] at this

omit [Fintype τ] in
/-- When the span is closed, it contains the points of all chains and their images under the
directions lie in `im M`. -/
theorem closed_retSpan {Rs : List (List J)} (hnil : [] ∈ Rs)
    (h1 : ∀ js ∈ Rs, ∀ j, (chainSub M Δ js).map (mulVecRight (Δ j)) ≤
      LinearMap.range (mulVecRight M))
    (h2 : ∀ js ∈ Rs, ∀ j, chainSub M Δ (j :: js) ≤ retSpan M Δ Rs)
    (js : List J) {x : σ → R} (hc : WongChain M Δ js x) (j : J) :
    Δ j *ᵥ x ∈ LinearMap.range (mulVecRight M) := by
  have hk : rightKer M ≤ retSpan M Δ Rs := chainSub_le_retSpan M Δ hnil
  have hall : ∀ js : List J, chainSub M Δ js ≤ retSpan M Δ Rs := by
    intro js
    induction js with
    | nil => exact hk
    | cons j' js ih =>
      exact (Submodule.comap_mono (Submodule.map_mono ih)).trans
        (comap_retSpan_le hk (fun js' h' => h1 js' h' j') (fun js' h' => h2 js' h' j'))
  have hx := hall js ((mem_chainSub M Δ).2 hc)
  have hR : retSpan M Δ Rs ≤ (LinearMap.range (mulVecRight M)).comap (mulVecRight (Δ j)) :=
    retSpan_le M Δ fun js' h' => Submodule.map_le_iff_le_comap.1 (h1 js' h' j)
  exact hR hx

/-- The three outcomes of a step. -/
theorem impStep_cases (dirs : List J) (ti : List J → J → Bool)
    (te : List (List J) → List J → J → Bool) (Rs : List (List J)) :
    (∃ js ∈ Rs, ∃ j, impStep dirs ti te Rs = some (Sum.inl (j :: js)) ∧ ti js j = true) ∨
    (∃ js ∈ Rs, ∃ j, impStep dirs ti te Rs = some (Sum.inr (Rs ++ [j :: js])) ∧
      (∀ js' ∈ Rs, ∀ j' ∈ dirs, ti js' j' = false) ∧ te Rs js j = true) ∨
    (impStep dirs ti te Rs = none ∧
      ∀ js ∈ Rs, ∀ j ∈ dirs, ti js j = false ∧ te Rs js j = false) := by
  unfold impStep
  cases h1 : (Rs.flatMap fun js => dirs.map fun j => (js, j)).find? (fun c => ti c.1 c.2) with
  | some c =>
    have hm := List.mem_of_find?_eq_some h1
    obtain ⟨js, hjs, hc⟩ := List.mem_flatMap.1 hm
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
    exact Or.inl ⟨js, hjs, j, rfl, by simpa using List.find?_some h1⟩
  | none =>
    have hn : ∀ js ∈ Rs, ∀ j ∈ dirs, ti js j = false := by
      intro js hjs j hj
      have := List.find?_eq_none.1 h1 (js, j)
        (List.mem_flatMap.2 ⟨js, hjs, List.mem_map.2 ⟨j, hj, rfl⟩⟩)
      simpa using this
    cases h2 : (Rs.flatMap fun js => dirs.map fun j => (js, j)).find? (fun c => te Rs c.1 c.2) with
    | some c =>
      have hm := List.mem_of_find?_eq_some h2
      obtain ⟨js, hjs, hc⟩ := List.mem_flatMap.1 hm
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
      exact Or.inr (Or.inl ⟨js, hjs, j, rfl, hn, by simpa using List.find?_some h2⟩)
    | none =>
      have hn' := List.find?_eq_none.1 h2
      refine Or.inr (Or.inr ⟨rfl, fun js hjs j hj => ⟨hn js hjs j hj, ?_⟩⟩)
      have := hn' (js, j) (List.mem_flatMap.2 ⟨js, hjs, List.mem_map.2 ⟨j, hj, rfl⟩⟩)
      simpa using this

variable (dirs : List J) (ti : List J → J → Bool) (te : List (List J) → List J → J → Bool)

omit [Fintype τ] in
/-- **Correctness of the search.** With tests deciding "improving" and "outside the retained
span", and fuel exceeding `|σ|` minus the dimension of the retained span: a returned list
`j :: js` is improving with `|js| ≤ rank M`, and `none` means that no product is improving. -/
theorem impRun_spec (hdirs : ∀ j, j ∈ dirs)
    (hti : ∀ js j, ti js j = true ↔
      ¬ (chainSub M Δ js).map (mulVecRight (Δ j)) ≤ LinearMap.range (mulVecRight M))
    (hte : ∀ Rs, [] ∈ Rs → ∀ js ∈ Rs, ∀ j, ti js j = false →
      (te Rs js j = true ↔ ¬ chainSub M Δ (j :: js) ≤ retSpan M Δ Rs)) :
    ∀ (k : ℕ) (Rs : List (List J)), ImpInv M Δ Rs →
      Fintype.card σ < finrank Rᵐᵒᵖ (retSpan M Δ Rs) + k →
      (∀ s, impRun dirs ti te k Rs = some s → ∃ j js, s = j :: js ∧
        ¬ (chainSub M Δ js).map (mulVecRight (Δ j)) ≤ LinearMap.range (mulVecRight M) ∧
        js.length ≤ rightRank M) ∧
      (impRun dirs ti te k Rs = none → ∀ js x j, WongChain M Δ js x →
        Δ j *ᵥ x ∈ LinearMap.range (mulVecRight M)) := by
  intro k
  induction k with
  | zero =>
    intro Rs _ hk
    have : finrank Rᵐᵒᵖ (retSpan M Δ Rs) ≤ Fintype.card σ :=
      (Submodule.finrank_le _).trans finrank_columns.le
    omega
  | succ k ih =>
    intro Rs hI hk
    rcases impStep_cases dirs ti te Rs with
      ⟨js, hjs, j, hs, ht⟩ | ⟨js, hjs, j, hs, hn, ht⟩ | ⟨hs, hn⟩
    · simp only [impRun, hs, Option.some.injEq, reduceCtorEq, false_implies, and_true]
      rintro s rfl
      exact ⟨j, js, rfl, (hti js j).1 ht, hI.length_le M Δ hjs⟩
    · simp only [impRun, hs]
      have hext := (hte Rs hI.nil_mem js hjs j (hn js hjs j (hdirs j))).1 ht
      have hI' := hI.extend M Δ hjs hext
      have hlt : retSpan M Δ Rs < retSpan M Δ (Rs ++ [j :: js]) := by
        rw [retSpan_append]
        exact lt_of_le_not_ge le_sup_left fun h => hext (le_sup_right.trans h)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      exact ih _ hI' (by omega)
    · simp only [impRun, hs, reduceCtorEq, false_implies, implies_true, true_and]
      intro _ js' x j' hc
      refine closed_retSpan hI.nil_mem (fun js h j => ?_) (fun js h j => ?_) js' hc j'
      · by_contra hne
        have h' := (hti js j).2 hne
        rw [(hn js h j (hdirs j)).1] at h'
        exact Bool.false_ne_true h'
      · by_contra hne
        obtain ⟨hfin, hstep⟩ := hn js h j (hdirs j)
        have h' := (hte Rs hI.nil_mem js h j hfin).2 hne
        rw [hstep] at h'
        exact Bool.false_ne_true h'

end FPNormRank

end Counting
