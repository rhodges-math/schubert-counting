module

public import SchubertCounting.Paper.CountingRankSecondTens

/-!
# The cycle substitution (increasing the normalized rank)

In either case tensor the substitution with `I_l`. On the new factor place the recorded
directions in order on the edges of a directed `l`-cycle, multiplying each by the same central
scalar `z`. For `1 ≤ p ≤ l`, if the direction at step `p` is `C_i ⊗ E_{ab}`, add
`z E_{ab} ⊗ E_{p+1,p}` to `Y_i ⊗ I_l`, with row `l + 1` interpreted as row `1`.

* `exists_chainSeq`: a chain `x_0 ∈ ker M`, `M x_k = Δ_{j_k} x_{k-1}` as a sequence;
* `cycLift x p = x ⊗ e_p`, `cycBase Y = Y ⊗ I_l`, `cycEdges ds` the edges `E_{ab} ⊗ E_{p+1,p}`;
* `tensMat_cycBase_mulVec`: `M(Y ⊗ I_l) (x ⊗ e_p) = M(Y) x ⊗ e_p`;
* `tensMat_cycEdges_mulVec`: `M(edges) (x ⊗ e_p) = (C_i ⊗ E_{ab}) x ⊗ e_{p+1}` for the direction
  `(i, a, b)` at step `p`;
* `tensMat_add_smul`: `M(Y + α Y') = M(Y) + α M(Y')`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Chain

variable {R : Type*} [DivisionRing R] {σ τ : Type*} [Fintype σ] [Fintype τ] {J : Type*}
  {M : Matrix τ σ R} {Δ : J → Matrix τ σ R}

omit [Fintype τ] in
/-- A chain as a sequence `x_0, …, x_l` with directions `j_1, …, j_l`. -/
theorem exists_chainSeq {js : List J} {x : σ → R} (h : WongChain M Δ js x) :
    ∃ (xs : Fin (js.length + 1) → σ → R) (ds : Fin js.length → J),
      M *ᵥ xs 0 = 0 ∧ (∀ p : Fin js.length, M *ᵥ xs p.succ = Δ (ds p) *ᵥ xs p.castSucc) ∧
        xs (Fin.last _) = x := by
  induction h with
  | @base x hx => exact ⟨fun _ => x, Fin.elim0, hx, fun p => p.elim0, rfl⟩
  | @step js x x' j _ hx' ih =>
    obtain ⟨xs, ds, h0, hs, hl⟩ := ih
    simp only [List.length_cons]
    refine ⟨Fin.snoc (α := fun _ => σ → R) xs x', Fin.snoc (α := fun _ => J) ds j, ?_,
      fun p => ?_, by simp⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact h0
    · induction p using Fin.lastCases with
      | last => simpa [hl] using hx'
      | cast q =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
        simpa using hs q

end Chain

variable {E : Type*} [DivisionRing E] {K : Type*} [Field K] [Algebra K E]
  {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {l : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- **`x ⊗ e_p`**. -/
def cycLift (x : Fin n × ι → E) (p : Fin l) : Fin n × (ι × Fin l) → E :=
  fun s => if s.2.2 = p then x (s.1, s.2.1) else 0

omit [Fintype ι] [DecidableEq ι] in
/-- **`Y_i ⊗ I_l`**. -/
def cycBase (Y : F → Matrix ι ι K) : F → Matrix (ι × Fin l) (ι × Fin l) K :=
  fun i a b => if a.2 = b.2 then Y i a.1 b.1 else 0

omit [Fintype F] [Fintype ι] in
/-- **The edges of the cycle**: `E_{ab} ⊗ E_{p+1,p}` added to `Y_i` when the direction at step
`p` is `C_i ⊗ E_{ab}`. -/
def cycEdges [NeZero l] (ds : Fin l → F × ι × ι) : F → Matrix (ι × Fin l) (ι × Fin l) K :=
  fun i a b => if a.2 = b.2 + 1 ∧ ds b.2 = (i, a.1, b.1) then 1 else 0

omit [DecidableEq F] [DecidableEq ι] in
/-- **`M(Y ⊗ I_l) (x ⊗ e_p) = M(Y) x ⊗ e_p`.** -/
theorem tensMat_cycBase_mulVec (C : F → Matrix (Fin n) (Fin n) E) (Y : F → Matrix ι ι K)
    (x : Fin n × ι → E) (p : Fin l) :
    tensMat C (cycBase Y) *ᵥ cycLift x p = cycLift (tensMat C Y *ᵥ x) p := by
  funext s
  obtain ⟨a, b, q⟩ := s
  simp only [Matrix.mulVec, dotProduct, tensMat, cycBase, cycLift, Fintype.sum_prod_type]
  by_cases hq : q = p
  · subst hq
    simp only [ite_true]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_eq_single q (fun q' _ hq' => by simp [Ne.symm hq'])
      (fun h => absurd (Finset.mem_univ q) h)]
    simp
  · simp only [hq, ite_false]
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ =>
      Finset.sum_eq_zero fun q' _ => ?_
    by_cases hq' : q' = p
    · subst hq'; simp [hq]
    · simp [hq']

/-- **`M(edges) (x ⊗ e_p) = (C_i ⊗ E_{ab}) x ⊗ e_{p+1}`.** -/
theorem tensMat_cycEdges_mulVec [NeZero l] (C : F → Matrix (Fin n) (Fin n) E)
    (ds : Fin l → F × ι × ι) (x : Fin n × ι → E) (p : Fin l) :
    tensMat C (cycEdges (K := K) ds) *ᵥ cycLift x p = cycLift (dirMat C (ds p) *ᵥ x) (p + 1) := by
  funext s
  obtain ⟨a, b, q⟩ := s
  rcases hd : ds p with ⟨i₀, a₀, b₀⟩
  simp only [Matrix.mulVec, dotProduct, tensMat, cycEdges, cycLift, dirMat,
    Fintype.sum_prod_type]
  by_cases hq : q = p + 1
  · subst hq
    simp only [ite_true]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_eq_single p (fun q' _ hq' => by simp [hq'])
      (fun h => absurd (Finset.mem_univ p) h)]
    simp only [ite_true, true_and, hd, Prod.mk.injEq]
    by_cases hab : b = a₀ ∧ b' = b₀
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [and_self, and_true, ite_true]
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [Ne.symm hi])
        (fun h => absurd (Finset.mem_univ i₀) h)]
      simp
    · simp only [hab, ite_false, zero_mul]
      rw [Finset.sum_eq_zero, zero_mul]
      intro i _
      have : ¬(i₀ = i ∧ a₀ = b ∧ b₀ = b') := fun h => hab ⟨h.2.1.symm, h.2.2.symm⟩
      simp [this]
  · simp only [hq, ite_false]
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ =>
      Finset.sum_eq_zero fun q' _ => ?_
    by_cases hq' : q' = p
    · subst hq'; simp [hq]
    · simp [hq']

omit [DecidableEq F] in
/-- **`M(Y + α Y') = M(Y) + α M(Y')`.** -/
theorem tensMat_add_smul {ι' : Type*} (C : F → Matrix (Fin n) (Fin n) E)
    (Y Y' : F → Matrix ι' ι' K) (α : K) :
    tensMat C (fun i => Y i + α • Y' i) = tensMat C Y + α • tensMat C Y' := by
  ext p q
  simp only [tensMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
    mul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, ← mul_assoc, ← Algebra.commutes α (C i p.1 q.1), mul_assoc]

end Counting
