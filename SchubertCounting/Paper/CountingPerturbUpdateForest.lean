module

public import SchubertCounting.Paper.CountingPerturbMatchingInv

/-!
# Forests of constant positions and unique least matchings

In the bipartite graph of equations and variables the constant positions form a forest. Two
matchings of any minor using the same parameter positions would differ along a cycle of
constant positions. Consequently all matchings of that minor have distinct monomials. At a center
with independent parameter values they have distinct costs.

A square `M` (rows and columns indexed by `ι`) has its nonzero entries at *constant positions*
(entries of value `0`) and at *parameter positions*, each parameter `k` at most at one position
and of value `w k` (`ParamPattern`). The constant positions form a forest in the following
explicit form (`LeafOrder`): an injective key on rows and columns such that every vertex has at
most one constant neighbour of smaller key. In every nonempty set of vertices the vertex of
largest key is then a leaf.

* `eq_of_leafOrder`: two matchings differing only at constant positions are equal (the vertex
  of largest key in the set where they differ would have two smaller neighbours).
* `setCost_eq_sum`: a matching of finite cost costs the sum of the values of the parameters it
  uses.
* `exists_uniqueLeast_par`: at independent values (`IndepVals`) every square, and every minor
  with columns fixed off a set `S`, with a matching has a unique least cost matching; hence
  `isUniqueLeast_par` and `cofUnique_par`, the hypotheses of the block matching rule.
-/

@[expose] public section

namespace Counting

open Finset Equiv LinearOrderedAddCommGroupWithTop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The constant positions form a forest**, with leaves given by a key: `key` is injective on
rows (`Sum.inl`) and columns (`Sum.inr`) together, and every row and every column has at most one
neighbour along `A` of smaller key. -/
structure LeafOrder (A : ι → ι → Prop) (key : ι ⊕ ι → ℕ) : Prop where
  inj : Function.Injective key
  row : ∀ r c c', A r c → A r c' → key (.inr c) < key (.inl r) → key (.inr c') < key (.inl r) →
    c = c'
  col : ∀ c r r', A r c → A r' c → key (.inl r) < key (.inr c) → key (.inl r') < key (.inr c) →
    r = r'

/-- **Two matchings differing only at constant positions are equal.** Matchings are permutations,
column `c` going to row `σ c`. -/
theorem eq_of_leafOrder {A : ι → ι → Prop} {key : ι ⊕ ι → ℕ} (hA : LeafOrder A key)
    {σ σ' : Perm ι} (h : ∀ c, σ c ≠ σ' c → A (σ c) c ∧ A (σ' c) c) : σ = σ' := by
  by_contra hne
  set D := univ.filter fun c => σ c ≠ σ' c
  have hD : D.Nonempty := by
    by_contra hD
    refine hne (Equiv.ext fun c => ?_)
    by_contra hc
    exact hD ⟨c, mem_filter.2 ⟨mem_univ _, hc⟩⟩
  have memD : ∀ {c}, c ∈ D ↔ σ c ≠ σ' c := by simp [D]
  -- the rows of `D` under `σ` and `σ'` agree
  have hσ' : ∀ c ∈ D, σ.symm (σ' c) ∈ D := fun c hc => by
    rw [memD] at hc ⊢
    intro e
    rw [apply_symm_apply] at e
    exact hc ((congrArg σ (σ'.injective e)).trans (apply_symm_apply σ (σ' c)))
  have hσ'' : ∀ c ∈ D, σ'.symm (σ c) ∈ D := fun c hc => by
    rw [memD] at hc ⊢
    intro e
    rw [apply_symm_apply] at e
    exact hc ((congrArg σ' (σ.injective e)).symm.trans (apply_symm_apply σ' (σ c))).symm
  set V : Finset (ι ⊕ ι) := D.image Sum.inr ∪ D.image (fun c => Sum.inl (σ c))
  have hV : V.Nonempty := by
    obtain ⟨c, hc⟩ := hD
    exact ⟨_, mem_union_left _ (mem_image_of_mem _ hc)⟩
  obtain ⟨x, hxV, hmax⟩ := exists_max_image V key hV
  have lt_of : ∀ y ∈ V, y ≠ x → key y < key x := fun y hy hyx =>
    lt_of_le_of_ne (hmax y hy) fun e => hyx (hA.inj e)
  rcases mem_union.1 hxV with hx | hx
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    have hr1 : Sum.inl (σ c) ∈ V := mem_union_right _ (mem_image_of_mem _ hc)
    have hr2 : Sum.inl (σ' c) ∈ V := by
      refine mem_union_right _ (mem_image.2 ⟨_, hσ' c hc, ?_⟩)
      rw [apply_symm_apply]
    obtain ⟨h1, h2⟩ := h c (memD.1 hc)
    exact memD.1 hc (hA.col c _ _ h1 h2 (lt_of _ hr1 Sum.inl_ne_inr)
      (lt_of _ hr2 Sum.inl_ne_inr))
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    set c' := σ'.symm (σ c)
    have hc' : c' ∈ D := hσ'' c hc
    have e' : σ' c' = σ c := apply_symm_apply _ _
    have hcc' : c ≠ c' := fun e => memD.1 hc (by
      have := e'.symm
      rw [← e] at this
      exact this)
    obtain ⟨h1, -⟩ := h c (memD.1 hc)
    obtain ⟨-, h2⟩ := h c' (memD.1 hc')
    rw [e'] at h2
    exact hcc' (hA.row _ c c' h1 h2 (lt_of _ (mem_union_left _ (mem_image_of_mem _ hc))
      Sum.inr_ne_inl) (lt_of _ (mem_union_left _ (mem_image_of_mem _ hc')) Sum.inr_ne_inl))

variable {K Γ₀ κ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} [Fintype κ] [DecidableEq κ]

variable (v) in
/-- **The parameter pattern of a square.** Each nonzero entry is at a constant position `A` of
value `0`, unless it is at the position of a parameter `k` (`par r c = some k`), of value `w k`;
each parameter is at most at one position. -/
structure ParamPattern (M : Matrix ι ι K) (A : ι → ι → Prop) (par : ι → ι → Option κ)
    (w : κ → Γ₀) : Prop where
  const : ∀ r c, M r c ≠ 0 → par r c = none → A r c ∧ v (M r c) = 0
  param : ∀ r c k, par r c = some k → v (M r c) = w k
  inj : ∀ r c r' c' k, par r c = some k → par r' c' = some k → r = r' ∧ c = c'

/-- **Independent values**: no two multisets of parameters have the same total value. -/
def IndepVals (w : κ → Γ₀) : Prop :=
  ∀ e e' : κ → ℕ, ∑ k, e k • w k = ∑ k, e' k • w k → e = e'

variable (v) in
/-- The cost of the columns in `S` of the matching `ρ` (column `c` to row `ρ c`). -/
def setCost (M : Matrix ι ι K) (S : Finset ι) (ρ : Perm ι) : Γ₀ := ∑ c ∈ S, v (M (ρ c) c)

/-- The number of columns of `S` at which `ρ` uses the parameter `k`. -/
def parCount (par : ι → ι → Option κ) (S : Finset ι) (ρ : Perm ι) (k : κ) : ℕ :=
  #{c ∈ S | par (ρ c) c = some k}

omit [Fintype ι] in
/-- The entries used by a matching of finite cost are nonzero. -/
theorem ne_zero_of_setCost {M : Matrix ι ι K} {S : Finset ι} {ρ : Perm ι}
    (hf : setCost v M S ρ ≠ ⊤) {c : ι} (hc : c ∈ S) : M (ρ c) c ≠ 0 := by
  intro h0
  refine hf ?_
  rw [setCost, ← add_sum_erase _ _ hc, h0, AddValuation.map_zero, top_add]

omit [Fintype ι] in
/-- **A matching of finite cost costs the sum of the values of the parameters it uses.** -/
theorem setCost_eq_sum {M : Matrix ι ι K} {A : ι → ι → Prop} {par : ι → ι → Option κ}
    {w : κ → Γ₀} (hP : ParamPattern v M A par w) {S : Finset ι} {ρ : Perm ι}
    (hf : setCost v M S ρ ≠ ⊤) : setCost v M S ρ = ∑ k, parCount par S ρ k • w k := by
  have hterm : ∀ c ∈ S, v (M (ρ c) c) = ∑ k, if par (ρ c) c = some k then w k else 0 := by
    intro c hc
    rcases hpc : par (ρ c) c with _ | k
    · simp only [reduceCtorEq, ite_false, sum_const_zero]
      exact (hP.const _ _ (ne_zero_of_setCost hf hc) hpc).2
    · rw [sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp only [ite_true]
      exact hP.param _ _ _ hpc
  rw [setCost, sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, sum_const, parCount]

/-- **Matchings with the same parameter count differ only at constant positions, so they are
equal**: two matchings agreeing off `S`, of finite cost and of equal cost on `S`, are equal. -/
theorem eq_of_setCost_eq {M : Matrix ι ι K} {A : ι → ι → Prop} {key : ι ⊕ ι → ℕ}
    {par : ι → ι → Option κ} {w : κ → Γ₀} (hA : LeafOrder A key) (hP : ParamPattern v M A par w)
    (hw : IndepVals w) {S : Finset ι} {ρ ρ' : Perm ι} (hag : ∀ c ∉ S, ρ c = ρ' c)
    (hf : setCost v M S ρ ≠ ⊤) (hf' : setCost v M S ρ' ≠ ⊤)
    (he : setCost v M S ρ = setCost v M S ρ') : ρ = ρ' := by
  have hcnt : parCount par S ρ = parCount par S ρ' := by
    refine hw _ _ ?_
    rw [← setCost_eq_sum hP hf, ← setCost_eq_sum hP hf', he]
  -- a parameter position used by one matching is used by the other at the same column
  have hsame : ∀ {τ τ' : Perm ι}, parCount par S τ = parCount par S τ' → ∀ c ∈ S, ∀ k,
      par (τ c) c = some k → τ c = τ' c := by
    intro τ τ' hτ c hc k hk
    have h1 : 0 < parCount par S τ k :=
      card_pos.2 ⟨c, mem_filter.2 ⟨hc, hk⟩⟩
    rw [hτ] at h1
    obtain ⟨c', hc'⟩ := card_pos.1 h1
    obtain ⟨e1, e2⟩ := hP.inj _ _ _ _ k hk (mem_filter.1 hc').2
    rw [e1, e2]
  refine eq_of_leafOrder hA fun c hne => ?_
  have hc : c ∈ S := by
    by_contra hc
    exact hne (hag c hc)
  have hnone : ∀ {τ τ' : Perm ι}, parCount par S τ = parCount par S τ' → τ c ≠ τ' c →
      setCost v M S τ ≠ ⊤ → A (τ c) c := by
    intro τ τ' hτ hne' hfin
    rcases hpc : par (τ c) c with _ | k
    · exact (hP.const _ _ (ne_zero_of_setCost hfin hc) hpc).1
    · exact absurd (hsame hτ c hc k hpc) hne'
  exact ⟨hnone hcnt hne hf, hnone hcnt.symm (Ne.symm hne) hf'⟩

/-- **Unique least matchings at independent values**, with columns off `S` fixed: among the
permutations agreeing with `ρ₀` off `S`, if one has finite cost on `S`, then one has cost
strictly below all others. -/
theorem exists_uniqueLeast_par {M : Matrix ι ι K} {A : ι → ι → Prop} {key : ι ⊕ ι → ℕ}
    {par : ι → ι → Option κ} {w : κ → Γ₀} (hA : LeafOrder A key) (hP : ParamPattern v M A par w)
    (hw : IndepVals w) (S : Finset ι) (ρ₀ : Perm ι)
    (hex : ∃ ρ : Perm ι, (∀ c ∉ S, ρ c = ρ₀ c) ∧ setCost v M S ρ ≠ ⊤) :
    ∃ ρm : Perm ι, (∀ c ∉ S, ρm c = ρ₀ c) ∧ setCost v M S ρm ≠ ⊤ ∧
      ∀ ρ : Perm ι, (∀ c ∉ S, ρ c = ρ₀ c) → ρ ≠ ρm → setCost v M S ρm < setCost v M S ρ := by
  classical
  set Cs := univ.filter fun ρ : Perm ι => ∀ c ∉ S, ρ c = ρ₀ c
  have memC : ∀ ρ : Perm ι, (∀ c ∉ S, ρ c = ρ₀ c) → ρ ∈ Cs := fun ρ h =>
    mem_filter.2 ⟨mem_univ _, h⟩
  obtain ⟨ρf, hρfC, hρf⟩ := hex
  obtain ⟨ρm, hmC, hmin⟩ := exists_min_image Cs (setCost v M S) ⟨ρf, memC _ hρfC⟩
  have hmC' : ∀ c ∉ S, ρm c = ρ₀ c := (mem_filter.1 hmC).2
  have hmfin : setCost v M S ρm ≠ ⊤ := ne_top_of_le_ne_top hρf (hmin ρf (memC _ hρfC))
  refine ⟨ρm, hmC', hmfin, fun ρ hρ hne => ?_⟩
  by_cases hfin : setCost v M S ρ = ⊤
  · rw [hfin]; exact lt_top_iff_ne_top.2 hmfin
  · refine lt_of_le_of_ne (hmin ρ (memC _ hρ)) fun e => hne ?_
    exact (eq_of_setCost_eq hA hP hw (fun c hc => (hρ c hc).trans (hmC' c hc).symm) hfin
      hmfin e.symm)

/-- **The square has a unique least cost matching** when it has a matching at all. -/
theorem isUniqueLeast_par {M : Matrix ι ι K} {A : ι → ι → Prop} {key : ι ⊕ ι → ℕ}
    {par : ι → ι → Option κ} {w : κ → Γ₀} (hA : LeafOrder A key) (hP : ParamPattern v M A par w)
    (hw : IndepVals w) (hex : ∃ σ : Perm ι, matchCost v M σ ≠ ⊤) :
    ∃ σ₀ : Perm ι, IsUniqueLeast v M σ₀ := by
  obtain ⟨σ, hσ⟩ := hex
  obtain ⟨ρm, -, hfin, hlt⟩ := exists_uniqueLeast_par hA hP hw univ 1
    ⟨σ, fun c hc => absurd (mem_univ c) hc, hσ⟩
  exact ⟨ρm, hfin, fun ρ hne => hlt ρ (fun c hc => absurd (mem_univ c) hc) hne⟩

/-- **Every cofactor with a matching has a unique least cost matching** (the hypothesis
`CofUnique` of the block matching rule). -/
theorem cofUnique_par {M : Matrix ι ι K} {A : ι → ι → Prop} {key : ι ⊕ ι → ℕ}
    {par : ι → ι → Option κ} {w : κ → Γ₀} (hA : LeafOrder A key) (hP : ParamPattern v M A par w)
    (hw : IndepVals w) (i j : ι) : CofUnique v M i j := by
  rintro ⟨ρ₀, hρ₀, hfin⟩
  have hcl : ∀ ρ : Perm ι, (∀ c ∉ univ.erase i, ρ c = ρ₀ c) ↔ ρ i = j := fun ρ => by
    constructor
    · intro h; rw [h i (by simp), hρ₀]
    · intro h c hc
      have : c = i := by simpa using hc
      rw [this, h, hρ₀]
  obtain ⟨ρm, hmC, hmfin, hlt⟩ := exists_uniqueLeast_par hA hP hw (univ.erase i) ρ₀
    ⟨ρ₀, fun _ _ => rfl, hfin⟩
  exact ⟨ρm, (hcl ρm).1 hmC, hmfin, fun ρ hρ hne => hlt ρ ((hcl ρ).2 hρ) hne⟩

end Counting
