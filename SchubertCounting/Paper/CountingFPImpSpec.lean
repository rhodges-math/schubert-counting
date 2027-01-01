module

public import SchubertCounting.Paper.CountingFPImpRun

/-!
# The improving-product subroutine of the normalized-rank computation from the search

The search `Counting.FPNormRank.impRun` returns a list `j :: js` of directions, latest first. As the
subroutine `NormRankOps.imp` it is returned as its length `|js|` and the sequence of directions in
the order of application (`Counting.FPNormRank.seqOf`).

* `Counting.FPNormRank.isImpSeq_of_improving`: an improving list gives an improving sequence
  (`Counting.IsImpSeq`);
* `Counting.FPNormRank.withNormImp`, `Counting.FPNormRank.withNormImp_spec`: **subroutines meeting
  `NormRankOps.Spec` keep meeting it when the improving product is found by the search**, for any
  tests deciding "improving" and "outside the retained span" and fuel `n h + 1`.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module

section Seq

variable {R : Type*} [DivisionRing R] {σ τ : Type*} [Fintype σ] [Fintype τ] {J : Type*}
  {M : Matrix τ σ R} {Δ : J → Matrix τ σ R}

omit [Fintype τ] in
/-- A chain as a sequence, with the directions read from the list (latest first). -/
theorem chain_seq (d : J) {js : List J} {x : σ → R} (h : WongChain M Δ js x) :
    ∃ xs : Fin (js.length + 1) → σ → R, M *ᵥ xs 0 = 0 ∧
      (∀ p : Fin js.length, M *ᵥ xs p.succ = Δ (js.reverse.getD p d) *ᵥ xs p.castSucc) ∧
      xs (Fin.last _) = x := by
  induction h with
  | @base x hx => exact ⟨fun _ => x, hx, fun p => p.elim0, rfl⟩
  | @step js x x' j _ hx' ih =>
    obtain ⟨xs, h0, hs, hl⟩ := ih
    simp only [List.length_cons]
    refine ⟨Fin.snoc (α := fun _ => σ → R) xs x', ?_, fun p => ?_, by simp⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact h0
    · induction p using Fin.lastCases with
      | last =>
        have hg : (j :: js).reverse.getD js.length d = j := by
          simp [List.getD_eq_getElem?_getD]
        rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hl, Fin.val_last, hg]
        exact hx'
      | cast q =>
        have hg : (j :: js).reverse.getD q d = js.reverse.getD q d := by
          simp [List.getD_eq_getElem?_getD, q.2]
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.val_castSucc, hg]
        exact hs q

/-- A list of directions (latest first) as a sequence in the order of application. -/
def seqOf {J : Type*} : List J → Option (Σ len : ℕ, Fin (len + 1) → J)
  | [] => none
  | j :: js => some ⟨js.length, fun p => (j :: js).reverse.getD p j⟩

omit [Fintype τ] in
/-- **An improving list is an improving sequence.** -/
theorem isImpSeq_of_improving {j : J} {js : List J}
    (h : ¬ (chainSub M Δ js).map (mulVecRight (Δ j)) ≤ LinearMap.range (mulVecRight M)) :
    ∃ xs, IsImpSeq M Δ xs (fun p : Fin (js.length + 1) => (j :: js).reverse.getD p j) := by
  rw [Submodule.map_le_iff_le_comap] at h
  obtain ⟨x, hx, hxn⟩ : ∃ x ∈ chainSub M Δ js,
      x ∉ (LinearMap.range (mulVecRight M)).comap (mulVecRight (Δ j)) := by
    by_contra hc
    push Not at hc
    exact h fun x hx => hc x hx
  obtain ⟨xs, h0, hs, hl⟩ := chain_seq j ((mem_chainSub M Δ).1 hx)
  refine ⟨xs, h0, fun p => ?_, ?_⟩
  · have hg : (j :: js).reverse.getD (p.castSucc : ℕ) j = js.reverse.getD p j := by
      simp [List.getD_eq_getElem?_getD, p.2]
    beta_reduce
    rw [hg]
    exact hs p
  · have hg : (j :: js).reverse.getD ((Fin.last js.length : Fin (js.length + 1)) : ℕ) j = j := by
      simp [List.getD_eq_getElem?_getD]
    beta_reduce
    rw [hg, hl]
    exact hxn

end Seq

section Ops

variable {E : Type*} [DivisionRing E] {K : Type*} [Field K] [Algebra K E]
  {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}

/-- **The improving-product subroutine from the search**, with the directions `dirs h`, the tests
`ti h Y`, `te h Y` and fuel `n h + 1`. -/
def withNormImp (n : ℕ) (B : NormRankOps K F) (dirs : (h : ℕ) → List (F × Fin h × Fin h))
    (ti : (h : ℕ) → (F → Matrix (Fin h) (Fin h) K) → List (F × Fin h × Fin h) →
      F × Fin h × Fin h → Bool)
    (te : (h : ℕ) → (F → Matrix (Fin h) (Fin h) K) → List (List (F × Fin h × Fin h)) →
      List (F × Fin h × Fin h) → F × Fin h × Fin h → Bool) : NormRankOps K F :=
  { B with imp := fun h Y => (impRun (dirs h) (ti h Y) (te h Y) (n * h + 1) [[]]).bind seqOf }

omit [DecidableEq F] in
/-- **The search meets the specification of the improving-product subroutine.** -/
theorem withNormImp_spec {C : F → Matrix (Fin n) (Fin n) E} {B : NormRankOps K F} (hB : B.Spec C)
    {dirs : (h : ℕ) → List (F × Fin h × Fin h)}
    {ti : (h : ℕ) → (F → Matrix (Fin h) (Fin h) K) → List (F × Fin h × Fin h) →
      F × Fin h × Fin h → Bool}
    {te : (h : ℕ) → (F → Matrix (Fin h) (Fin h) K) → List (List (F × Fin h × Fin h)) →
      List (F × Fin h × Fin h) → F × Fin h × Fin h → Bool}
    (hdirs : ∀ h d, d ∈ dirs h)
    (hti : ∀ h Y js j, ti h Y js j = true ↔ ¬ (chainSub (tensMat C Y) (dirMat C) js).map
      (mulVecRight (dirMat C j)) ≤ LinearMap.range (mulVecRight (tensMat C Y)))
    (hte : ∀ h Y Rs, [] ∈ Rs → ∀ js ∈ Rs, ∀ j, ti h Y js j = false →
      (te h Y Rs js j = true ↔
        ¬ chainSub (tensMat C Y) (dirMat C) (j :: js) ≤ retSpan (tensMat C Y) (dirMat C) Rs)) :
    (withNormImp n B dirs ti te).Spec C where
  nodup := hB.nodup
  rk_eq := hB.rk_eq
  imp_some h Y len ds hI := by
    change (impRun (dirs h) (ti h Y) (te h Y) (n * h + 1) [[]]).bind seqOf = _ at hI
    have hspec := impRun_spec (dirs h) (ti h Y) (te h Y) (hdirs h) (hti h Y) (hte h Y)
      (n * h + 1) [[]] (impInv_init _ _) (by
        have := Submodule.finrank_mono (show rightKer (tensMat C Y) ≤
          retSpan (tensMat C Y) (dirMat C) [[]] by simp only [retSpan, chainSub]; exact le_sup_left)
        simp only [Fintype.card_prod, Fintype.card_fin]
        omega)
    cases hr : impRun (dirs h) (ti h Y) (te h Y) (n * h + 1) [[]] with
    | none => rw [hr] at hI; cases hI
    | some s =>
      rw [hr] at hI
      obtain ⟨j, js, rfl, himp, hlen⟩ := hspec.1 s hr
      simp only [Option.bind_some, seqOf, Option.some.injEq] at hI
      cases hI
      exact ⟨isImpSeq_of_improving himp, hlen⟩
  imp_none h Y hI := by
    change (impRun (dirs h) (ti h Y) (te h Y) (n * h + 1) [[]]).bind seqOf = none at hI
    have hspec := impRun_spec (dirs h) (ti h Y) (te h Y) (hdirs h) (hti h Y) (hte h Y)
      (n * h + 1) [[]] (impInv_init _ _) (by
        have := Submodule.finrank_mono (show rightKer (tensMat C Y) ≤
          retSpan (tensMat C Y) (dirMat C) [[]] by simp only [retSpan, chainSub]; exact le_sup_left)
        simp only [Fintype.card_prod, Fintype.card_fin]
        omega)
    cases hr : impRun (dirs h) (ti h Y) (te h Y) (n * h + 1) [[]] with
    | none => exact hspec.2 hr
    | some s =>
      obtain ⟨j, js, rfl, -, -⟩ := hspec.1 s hr
      rw [hr] at hI
      simp [seqOf] at hI
  round_spec := hB.round_spec

end Ops

end FPNormRank

end Counting
