module

public import SchubertCounting.Paper.CountingRankIncreaseCycle

/-!
# Short improving products

The columns are retained together with the products that produced them; a nonzero `Q_j` on the
resulting space gives a nonzero product `Q_{j_l} B_{j_{l-1}} ⋯ B_{j_2} P_{j_1}` with
`2 ≤ l ≤ th + 1`, since the
span has dimension at most `th` and each extension of a retained column along its recorded product
increased the dimension.

Coordinate-free form, for a matrix `M` and directions `Δ_j` over a division ring. Below the
length `l` of a shortest improving product, the spans `S_k` of the points of the chains with at
most `k` directions increase strictly with `k`; they contain `ker M`, so `l ≤ rank M`.

* `chainSpanLe M Δ k`: the span `S_k`;
* `exists_lift_of_mem`: below `l`, every `Δ_j v`, `v ∈ S_k`, is `M x` for some `x ∈ S_{k+1}`;
* `length_le_rank_of_shortest`: **a shortest improving product has at most `rank M` directions
  before the closing one**;
* `exists_short_seq`: an improving product exists iff one exists as a sequence
  `x_0 ∈ ker M`, `M x_{p+1} = Δ_{d_p} x_p`, `Δ_{d_l} x_l ∉ im M` with `l ≤ rank M` (`IsImpSeq`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {R : Type*} [DivisionRing R] {σ τ : Type*} [Fintype σ] [Fintype τ] {J : Type*}
  (M : Matrix τ σ R) (Δ : J → Matrix τ σ R)

/-- The span `S_k` of the points of the chains with at most `k` directions. -/
noncomputable def chainSpanLe (k : ℕ) : Submodule Rᵐᵒᵖ (σ → R) :=
  Submodule.span Rᵐᵒᵖ {x | ∃ js : List J, js.length ≤ k ∧ WongChain M Δ js x}

/-- No improving product with fewer than `l` directions before the closing one. -/
def NoImpBelow (l : ℕ) : Prop :=
  ∀ (js : List J) (x : σ → R) (j : J), js.length < l → WongChain M Δ js x →
    Δ j *ᵥ x ∈ LinearMap.range (mulVecRight M)

/-- An improving product as a sequence: `x_0 ∈ ker M`, `M x_{p+1} = Δ_{d_p} x_p` for `p < l`,
and `Δ_{d_l} x_l ∉ im M`. -/
def IsImpSeq {len : ℕ} (xs : Fin (len + 1) → σ → R) (ds : Fin (len + 1) → J) : Prop :=
  M *ᵥ xs 0 = 0 ∧ (∀ p : Fin len, M *ᵥ xs p.succ = Δ (ds p.castSucc) *ᵥ xs p.castSucc) ∧
    Δ (ds (Fin.last len)) *ᵥ xs (Fin.last len) ∉ LinearMap.range (mulVecRight M)

variable {M Δ}

omit [Fintype τ] in
/-- The spans `S_k` increase with `k`. -/
theorem chainSpanLe_mono {k k' : ℕ} (h : k ≤ k') : chainSpanLe M Δ k ≤ chainSpanLe M Δ k' :=
  Submodule.span_mono fun _ ⟨js, hjs, hc⟩ => ⟨js, hjs.trans h, hc⟩

omit [Fintype τ] in
/-- Every span `S_k` contains `ker M`. -/
theorem rightKer_le_chainSpanLe (k : ℕ) : rightKer M ≤ chainSpanLe M Δ k :=
  fun _ hx => Submodule.subset_span ⟨[], Nat.zero_le _, WongChain.base hx⟩

omit [Fintype τ] in
/-- **Lifting below a shortest improving product.** -/
theorem exists_lift_of_mem {l k : ℕ} (hl : NoImpBelow M Δ l) (hk : k < l) (j : J) {v : σ → R}
    (hv : v ∈ chainSpanLe M Δ k) : ∃ x ∈ chainSpanLe M Δ (k + 1), M *ᵥ x = Δ j *ᵥ v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨js, hjs, hc⟩ := hv
    obtain ⟨x, hx⟩ := hl js v j (by omega) hc
    refine ⟨x, Submodule.subset_span ⟨j :: js, by rw [List.length_cons]; omega,
      WongChain.step j hc hx⟩, hx⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨y, hy, hy'⟩ := hb
    exact ⟨x + y, add_mem hx hy, by rw [Matrix.mulVec_add, Matrix.mulVec_add, hx', hy']⟩
  | smul c a _ ha =>
    obtain ⟨x, hx, hx'⟩ := ha
    refine ⟨c • x, Submodule.smul_mem _ c hx, ?_⟩
    rw [← mulVecRight_apply, ← mulVecRight_apply, map_smul, map_smul, mulVecRight_apply,
      mulVecRight_apply, hx']

omit [Fintype τ] in
/-- If `S_{k+1} ≤ S_k` below a shortest improving product, then `S_m ≤ S_k` for every `m`. -/
theorem chainSpanLe_le_of_stable {l k : ℕ} (hl : NoImpBelow M Δ l) (hk : k < l)
    (hst : chainSpanLe M Δ (k + 1) ≤ chainSpanLe M Δ k) (m : ℕ) :
    chainSpanLe M Δ m ≤ chainSpanLe M Δ k := by
  induction m with
  | zero => exact chainSpanLe_mono (Nat.zero_le _)
  | succ m ih =>
    refine Submodule.span_le.mpr ?_
    rintro x' ⟨js, hjs, hc⟩
    cases hc with
    | base h0 => exact rightKer_le_chainSpanLe k h0
    | @step js' x x' j hc' hx' =>
      rw [List.length_cons] at hjs
      have hx : x ∈ chainSpanLe M Δ k := ih (Submodule.subset_span ⟨js', by omega, hc'⟩)
      obtain ⟨y, hy, hy'⟩ := exists_lift_of_mem hl hk j hx
      have hker : x' - y ∈ rightKer M := by
        rw [mem_rightKer, Matrix.mulVec_sub, hx', hy', sub_self]
      have := add_mem (hst hy) (rightKer_le_chainSpanLe k hker)
      rwa [add_sub_cancel] at this

omit [Fintype τ] in
/-- **The length bound.** A shortest improving product has at most `rank M` directions
before the closing one. -/
theorem length_le_rank_of_shortest {l : ℕ} (hl : NoImpBelow M Δ l) {js : List J} {x : σ → R}
    (hc : WongChain M Δ js x) (hlen : js.length = l) {j : J}
    (hj : Δ j *ᵥ x ∉ LinearMap.range (mulVecRight M)) : l ≤ rightRank M := by
  have hstrict : ∀ k < l, chainSpanLe M Δ k < chainSpanLe M Δ (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (chainSpanLe_mono (Nat.le_succ k)) fun heq => hj ?_
    have hx : x ∈ chainSpanLe M Δ k := chainSpanLe_le_of_stable hl hk heq.ge l
      (Submodule.subset_span ⟨js, hlen.le, hc⟩)
    obtain ⟨y, -, hy⟩ := exists_lift_of_mem hl hk j hx
    exact ⟨y, hy⟩
  have hdim : ∀ k ≤ l, finrank Rᵐᵒᵖ (chainSpanLe M Δ 0) + k ≤
      finrank Rᵐᵒᵖ (chainSpanLe M Δ k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
      have h2 := ih (by omega)
      omega
  have h1 := hdim l le_rfl
  have h2 : rightNullity M ≤ finrank Rᵐᵒᵖ (chainSpanLe M Δ 0) :=
    Submodule.finrank_mono (rightKer_le_chainSpanLe 0)
  have h3 : finrank Rᵐᵒᵖ (chainSpanLe M Δ l) ≤ Fintype.card σ :=
    (Submodule.finrank_le _).trans finrank_columns.le
  have h4 := rightRank_add_rightNullity M
  omega

omit [Fintype τ] in
/-- **A short improving product.** -/
theorem exists_short_imp (h : ∃ (js : List J) (x : σ → R) (j : J), WongChain M Δ js x ∧
    Δ j *ᵥ x ∉ LinearMap.range (mulVecRight M)) :
    ∃ (js : List J) (x : σ → R) (j : J), WongChain M Δ js x ∧
      Δ j *ᵥ x ∉ LinearMap.range (mulVecRight M) ∧ js.length ≤ rightRank M := by
  classical
  have hP : ∃ l, ∃ (js : List J) (x : σ → R) (j : J), WongChain M Δ js x ∧
      Δ j *ᵥ x ∉ LinearMap.range (mulVecRight M) ∧ js.length = l := by
    obtain ⟨js, x, j, hc, hj⟩ := h
    exact ⟨_, js, x, j, hc, hj, rfl⟩
  obtain ⟨js, x, j, hc, hj, hlen⟩ := Nat.find_spec hP
  have hl : NoImpBelow M Δ (Nat.find hP) := by
    intro js' x' j' hlt hc'
    by_contra hn
    exact Nat.find_min hP hlt ⟨js', x', j', hc', hn, rfl⟩
  exact ⟨js, x, j, hc, hj, hlen ▸ length_le_rank_of_shortest hl hc hlen hj⟩

omit [Fintype τ] in
/-- **A short improving product as a sequence.** -/
theorem exists_short_seq (h : ∃ (js : List J) (x : σ → R) (j : J), WongChain M Δ js x ∧
    Δ j *ᵥ x ∉ LinearMap.range (mulVecRight M)) :
    ∃ (len : ℕ) (xs : Fin (len + 1) → σ → R) (ds : Fin (len + 1) → J),
      IsImpSeq M Δ xs ds ∧ len ≤ rightRank M := by
  obtain ⟨js, x, j, hc, hj, hle⟩ := exists_short_imp h
  obtain ⟨xs, ds0, h0, hs, hl⟩ := exists_chainSeq hc
  refine ⟨js.length, xs, Fin.snoc (α := fun _ => J) ds0 j, ⟨h0, fun p => ?_, ?_⟩, hle⟩
  · rw [Fin.snoc_castSucc]
    exact hs p
  · rw [Fin.snoc_last, hl]
    exact hj

end Counting
