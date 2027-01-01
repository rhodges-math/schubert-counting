module

public import SchubertCounting.Paper.CountingFPImpRead
public import SchubertCounting.Paper.CountingFPImpRank

/-!
# Rank tests for extending a chain

The improving test compares the image of a chain under one direction with the image of the
extended chain under the current matrix. In the retaining test, the retained span contains the
kernel of the current matrix, so containment can be tested after mapping by the current matrix.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module

variable {R : Type*} [DivisionRing R] {σ τ : Type*} [Fintype σ] {J : Type*}
  (M : Matrix τ σ R) (Δ : J → Matrix τ σ R)

private theorem le_list_iSup {α β : Type*} [CompleteLattice β] (f : α → β) {L : List α}
    {a : α} (h : a ∈ L) : f a ≤ ⨆ x ∈ L, f x :=
  le_iSup_of_le a (le_iSup (fun _ : a ∈ L => f a) h)

private theorem iSup_list_get {α β : Type*} [CompleteLattice β] (f : α → β) (L : List α) :
    (⨆ i : Fin L.length, f (L.get i)) = ⨆ a ∈ L, f a := by
  refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun a => iSup_le fun ha => ?_)
  · exact le_list_iSup f (List.get_mem L i)
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
    exact le_iSup (fun k => f (L.get k)) i

private theorem iSup_list_append_single {α β : Type*} [CompleteLattice β]
    (f : α → β) (L : List α) (a : α) :
    (⨆ x ∈ L ++ [a], f x) = (⨆ x ∈ L, f x) ⊔ f a := by
  refine le_antisymm (iSup_le fun x => iSup_le fun hx => ?_) (sup_le ?_ ?_)
  · rcases List.mem_append.1 hx with hx | hx
    · exact (le_list_iSup f hx).trans le_sup_left
    · rw [List.mem_singleton.1 hx]
      exact le_sup_right
  · exact iSup_le fun x => iSup_le fun hx =>
      le_list_iSup f (List.mem_append_left _ hx)
  · exact le_list_iSup f (List.mem_append_right _ (List.mem_singleton_self a))

private theorem iSup_list_singleton {α β : Type*} [CompleteLattice β] (f : α → β) (a : α) :
    (⨆ x ∈ [a], f x) = f a := by
  exact le_antisymm (iSup_le fun x => iSup_le fun hx => by rw [List.mem_singleton.1 hx])
    (le_list_iSup f (List.mem_singleton_self a))

/-- The rank of the chain matrix for the list of chains and reading maps. -/
noncomputable def chainsRank (N : ℕ) (Ls : List (List J × Option J)) (rd : Bool) : ℕ :=
  rightRank (progMat M Δ N Ls.get rd)

/-- The increase in rank is the dimension of the sum of the spaces read from the chains. -/
theorem chainsRank_eq {N : ℕ} (Ls : List (List J × Option J))
    (hLs : ∀ l ∈ Ls, l.1.length < N) :
    chainsRank M Δ N Ls true = chainsRank M Δ N Ls false +
      finrank Rᵐᵒᵖ ((⨆ l ∈ Ls, (chainSub M Δ l.1).map (mulVecRight (ptMat M Δ l.2))) :
        Submodule Rᵐᵒᵖ (τ → R)) := by
  unfold chainsRank
  rw [rightRank_progMat M Δ Ls.get fun i => hLs _ (List.get_mem Ls i),
    iSup_list_get (fun l => (chainSub M Δ l.1).map (mulVecRight (ptMat M Δ l.2))) Ls]

/-- Each retained chain is read through the current matrix. -/
def retainedReads (Rs : List (List J)) : List (List J × Option J) := Rs.map fun js => (js, none)

private theorem read_retainedReads (Rs : List (List J)) :
    (⨆ l ∈ retainedReads Rs, (chainSub M Δ l.1).map (mulVecRight (ptMat M Δ l.2))) =
      (retSpan M Δ Rs).map (mulVecRight M) := by
  let S := fun l : List J × Option J => (chainSub M Δ l.1).map (mulVecRight (ptMat M Δ l.2))
  change (⨆ l ∈ retainedReads Rs, S l) = _
  induction Rs with
  | nil => simp [retainedReads, retSpan]
  | cons js Rs ih =>
    rw [retSpan, Submodule.map_sup, ← ih]
    apply le_antisymm
    · refine iSup_le fun l => iSup_le fun hl => ?_
      rcases List.mem_cons.1 hl with rfl | hm
      · change S (js, none) ≤ S (js, none) ⊔ _
        exact le_sup_left
      · exact (le_list_iSup S hm).trans le_sup_right
    · refine sup_le ?_ (iSup_le fun l => iSup_le fun hl => ?_)
      · have hm : (js, none) ∈ retainedReads (js :: Rs) := List.mem_cons_self
        exact le_list_iSup S hm
      · exact le_list_iSup S (List.mem_cons_of_mem _ hl)

private theorem map_chainSub_cons (js : List J) (j : J) :
    (chainSub M Δ (j :: js)).map (mulVecRight M) =
      (chainSub M Δ js).map (mulVecRight (Δ j)) ⊓ LinearMap.range (mulVecRight M) := by
  ext y
  simp only [Submodule.mem_inf]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, ⟨x, rfl⟩⟩
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, hy, rfl⟩

private theorem chainSub_cons_le_iff {Rs : List (List J)} (hnil : [] ∈ Rs) (js : List J)
    (j : J) (h : (chainSub M Δ js).map (mulVecRight (Δ j)) ≤ LinearMap.range (mulVecRight M)) :
    chainSub M Δ (j :: js) ≤ retSpan M Δ Rs ↔
      (chainSub M Δ js).map (mulVecRight (Δ j)) ≤ (retSpan M Δ Rs).map (mulVecRight M) := by
  rw [← inf_eq_left.2 h, ← map_chainSub_cons M Δ]
  refine ⟨Submodule.map_mono, fun himg x hx => ?_⟩
  obtain ⟨y, hy, hey⟩ := himg ⟨x, hx, rfl⟩
  have h0 : x - y ∈ rightKer M := by
    rw [mem_rightKer, ← mulVecRight_apply, map_sub, hey, sub_self]
  have hk : rightKer M ≤ retSpan M Δ Rs := chainSub_le_retSpan M Δ hnil
  simpa only [sub_add_cancel] using (retSpan M Δ Rs).add_mem (hk h0) hy

/-- **Improvement is tested by comparing the rank increments for the two endpoint images.** -/
theorem improveRanks_lt_iff {N : ℕ} {js : List J} (hN : js.length + 1 < N) (j : J) :
    chainsRank M Δ N [(j :: js, none)] true + chainsRank M Δ N [(js, some j)] false <
      chainsRank M Δ N [(js, some j)] true + chainsRank M Δ N [(j :: js, none)] false ↔
      ¬ (chainSub M Δ js).map (mulVecRight (Δ j)) ≤ LinearMap.range (mulVecRight M) := by
  let S := (chainSub M Δ js).map (mulVecRight (Δ j))
  let T := LinearMap.range (mulVecRight M)
  have ha := chainsRank_eq M Δ [(j :: js, none)] (by
    intro l hl
    rw [List.mem_singleton.1 hl]
    exact hN)
  have hb := chainsRank_eq M Δ [(js, some j)] (by
    intro l hl
    rw [List.mem_singleton.1 hl]
    exact (Nat.lt_succ_self _).trans hN)
  let read := fun l : List J × Option J =>
    (chainSub M Δ l.1).map (mulVecRight (ptMat M Δ l.2))
  rw [iSup_list_singleton read (j :: js, none)] at ha
  rw [iSup_list_singleton read (js, some j)] at hb
  change _ = _ + finrank Rᵐᵒᵖ ((chainSub M Δ (j :: js)).map (mulVecRight M)) at ha
  rw [map_chainSub_cons] at ha
  have he : (finrank Rᵐᵒᵖ (S ⊓ T : Submodule Rᵐᵒᵖ (τ → R)) < finrank Rᵐᵒᵖ S) ↔ ¬ S ≤ T := by
    constructor
    · intro h hle
      rw [inf_eq_left.2 hle] at h
      exact lt_irrefl _ h
    · intro h
      exact Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge inf_le_left fun hle => h (hle.trans inf_le_right))
  rw [← he]
  change _ = _ + finrank Rᵐᵒᵖ (S ⊓ T : Submodule Rᵐᵒᵖ (τ → R)) at ha
  change _ = _ + finrank Rᵐᵒᵖ S at hb
  omega

/-- **After the improving test fails, retaining is tested by the gain in the read dimension.** -/
theorem extendRanks_lt_iff [Fintype τ] {N : ℕ} {Rs : List (List J)} (hnil : [] ∈ Rs)
    (hRs : ∀ p ∈ Rs, p.length < N) {js : List J} (hjs : js.length < N) (j : J)
    (h : (chainSub M Δ js).map (mulVecRight (Δ j)) ≤ LinearMap.range (mulVecRight M)) :
    chainsRank M Δ N (retainedReads Rs) true +
        chainsRank M Δ N (retainedReads Rs ++ [(js, some j)]) false <
      chainsRank M Δ N (retainedReads Rs ++ [(js, some j)]) true +
        chainsRank M Δ N (retainedReads Rs) false ↔
      ¬ chainSub M Δ (j :: js) ≤ retSpan M Δ Rs := by
  have hr : ∀ l ∈ retainedReads Rs, l.1.length < N := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    exact hRs p hp
  have ha := chainsRank_eq M Δ (retainedReads Rs) hr
  have hb := chainsRank_eq M Δ (retainedReads Rs ++ [(js, some j)]) (by
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact hr l hl
    · rw [List.mem_singleton.1 hl]
      exact hjs)
  rw [read_retainedReads] at ha
  let read := fun l : List J × Option J =>
    (chainSub M Δ l.1).map (mulVecRight (ptMat M Δ l.2))
  rw [iSup_list_append_single read (retainedReads Rs) (js, some j), read_retainedReads] at hb
  change _ = _ + finrank Rᵐᵒᵖ ((retSpan M Δ Rs).map (mulVecRight M) ⊔
    (chainSub M Δ js).map (mulVecRight (Δ j)) : Submodule Rᵐᵒᵖ (τ → R)) at hb
  rw [chainSub_cons_le_iff M Δ hnil js j h, not_le_iff_finrank_lt]
  omega

end FPNormRank

end Counting
