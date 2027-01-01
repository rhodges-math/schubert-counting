module

public import SchubertCounting.Paper.CountingCompletionRetain
public import SchubertCounting.Paper.CountingRankOrdSeries
public import SchubertCounting.SkewFields.WordsGroup
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma

/-!
# The bound on the retained prefixes

Let `K` be an extension of `k` and `K₀ = K((z))` (`SkewFields.Laurent K`), with `z`-adic valuation
`ν₀` (`Counting.ordZ`). For a space `V` of `k`-valued functions on words, `K₀ V`
(`Counting.oldSpan`) is the `K₀`-span of `V`. Suppose a `K₀`-valued function `g` on words has
derivatives of dimension at most `r` modulo `K₀ V` and satisfies the weighted estimate
`ν₀(g(w) - f(w)) ≥ δ - ρ(w)`, `ν₀(g(w) - f(w)) ≥ δ - ρ(w)` for every word `w`.

* `Counting.eq_zero_of_succIndep`: if the prescribed rows at a finite set of prefixes are
  successively independent, then the `g`-rows are linearly independent modulo `K₀ V` (the
  argument with the last minimizer `p_*` of `ν₀(a_p) - ρ(p)` and the coefficient of
  `z^{ν₀(a_{p_*})}`).
* `Counting.card_le_of_succIndep`: such a set has at most `r` elements.
* `Counting.retained_finite_ncard_le`: **the bound on the retained prefixes**: the retained set is
  finite with at most `r` elements.

Independence over `k` persists over `K` through a `k`-linear functional `π : K → k` with
`π(1) = 1`, in place of an argument with finite minors.
-/

@[expose] public section

namespace Counting

open SkewFields

variable {A k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **`K₀ V`**: the `K₀`-span, `K₀ = K((z))`, of a space `V` of `k`-valued functions on words. -/
noncomputable def oldSpan (V : Submodule k (List A → k)) :
    Submodule (Laurent K) (List A → Laurent K) :=
  Submodule.span (Laurent K)
    (Set.range fun v : V => fun w => (MNSeries.C (algebraMap k K (v.1 w)) : Laurent K))

/-- A `k`-linear functional `π : K → k` with `π(c) = c` on `k`. -/
theorem exists_retraction : ∃ π : K →ₗ[k] k, ∀ c : k, π (algebraMap k K c) = c := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K)
    (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  exact ⟨π, fun c => LinearMap.congr_fun hπ c⟩

/-- A `k`-linear functional `π : K → k` satisfies `π(x c) = c π(x)` for `c ∈ k`. -/
theorem retraction_mul {π : K →ₗ[k] k} (c : k) (x : K) :
    π (x * algebraMap k K c) = c * π x := by
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Extracting a coefficient of `K₀ V` and applying `π` gives an element of `V`. -/
theorem coeff_mem_of_mem_oldSpan {V : Submodule k (List A → k)} (π : K →ₗ[k] k) (d : K) (N : ℤ)
    {h : List A → Laurent K} (hh : h ∈ oldSpan V) :
    (fun s => π (d * coeffL (h s) N)) ∈ V := by
  obtain ⟨n, c, v, rfl⟩ := Submodule.mem_span_set'.1 hh
  choose u hu using fun i => (v i).2
  have : (fun s => π (d * coeffL ((∑ i, c i • (v i : List A → Laurent K)) s) N)) =
      ∑ i, π (d * coeffL (c i) N) • (u i : List A → k) := by
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeffL_sum, Finset.mul_sum,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hu i, coeffL_mul_C, ← mul_assoc, retraction_mul, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (u i).2

variable {ρ : List A → ℤ} {δ : ℤ} {f : List A → k}

/-- The coefficient of `x g(q s)` at `N` below the weighted error only sees `f(q s)`. -/
theorem coeffL_mul_g {g : List A → Laurent K}
    (hfg : ∀ w, ∀ j < δ - ρ w, coeffL (g w - MNSeries.C (algebraMap k K (f w))) j = 0)
    (hρ : ∀ u v, ρ (u ++ v) = ρ u + ρ v) {q s : List A} (x : Laurent K) {N : ℤ}
    (hN : N < ordZ x + (δ - ρ q - ρ s)) :
    coeffL (x * g (q ++ s)) N = coeffL x N * algebraMap k K (f (q ++ s)) := by
  have e : g (q ++ s) = MNSeries.C (algebraMap k K (f (q ++ s))) +
      (g (q ++ s) - MNSeries.C (algebraMap k K (f (q ++ s)))) := by ring
  rw [e, mul_add, coeffL_add, coeffL_mul_C]
  have h0 := (coeffL_mul_low (x := x) (p := ordZ x) (q := δ - ρ q - ρ s)
    (fun _ => coeffL_lt_ordZ) (fun j hj => hfg (q ++ s) j (by rw [hρ]; omega))).1 N hN
  rw [h0, add_zero]

/-- A finite set `P` of prefixes is **successively independent** if the prescribed row at each
`p ∈ P` is, on `D_p`, independent of `V` and the rows at the earlier members of `P`. -/
def SuccIndep (ρ : List A → ℤ) (r : List A → List A → Prop) (δ : ℤ) (f : List A → k)
    (V : Submodule k (List A → k)) (P : Finset (List A)) : Prop :=
  ∀ p ∈ P, cutBelow ρ (δ - ρ p) (wordDeriv f p) ∉
    (priorSpan f V {q | q ∈ P ∧ r q p}).map (cutBelow ρ (δ - ρ p))

/-- A last element of a nonempty finite set for a strict total order. -/
theorem exists_last_of_sto {α : Type*} {r : α → α → Prop} [IsStrictTotalOrder α r]
    (s : Finset α) (hs : s.Nonempty) : ∃ x ∈ s, ∀ y ∈ s, y = x ∨ r y x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by simp, fun y hy => Or.inl (by simpa using hy)⟩
    obtain ⟨x, hx, hxs⟩ := ih hne
    rcases trichotomous_of r a x with h | rfl | h
    · refine ⟨x, Finset.mem_insert_of_mem hx, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Or.inr h
      · exact hxs y hy
    · exact ⟨a, Finset.mem_insert_self _ _, fun y hy => by
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact Or.inl rfl
        · exact hxs y hy⟩
    · refine ⟨a, Finset.mem_insert_self _ _, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Or.inl rfl
      · rcases hxs y hy with rfl | h'
        · exact Or.inr h
        · exact Or.inr (_root_.trans h' h)

variable {r : List A → List A → Prop} [IsStrictTotalOrder (List A) r]
  {V : Submodule k (List A → k)}

/-- **The key step of the bound on the retained prefixes.** If the prescribed rows at `P` are
successively independent, then the `g`-rows at `P` are linearly independent modulo `K₀ V`. -/
theorem eq_zero_of_succIndep (hρ : ∀ u v, ρ (u ++ v) = ρ u + ρ v)
    (hmono : ∀ u v, r u v → ρ u ≤ ρ v) {g : List A → Laurent K}
    (hfg : ∀ w, ∀ j < δ - ρ w, coeffL (g w - MNSeries.C (algebraMap k K (f w))) j = 0)
    {P : Finset (List A)} (hP : SuccIndep ρ r δ f V P) (a : List A → Laurent K)
    (ha : ∑ q ∈ P, a q • wordDeriv g q ∈ oldSpan V) : ∀ q ∈ P, a q = 0 := by
  classical
  by_contra hne
  obtain ⟨q₀, hq₀P, hq₀⟩ : ∃ q ∈ P, a q ≠ 0 := by
    by_contra h
    exact hne fun q hq => by_contra fun h' => h ⟨q, hq, h'⟩
  have hP'ne : (P.filter fun q => a q ≠ 0).Nonempty := ⟨q₀, Finset.mem_filter.2 ⟨hq₀P, hq₀⟩⟩
  obtain ⟨q₁, hq₁, hmin⟩ :=
    (P.filter fun q => a q ≠ 0).exists_min_image (fun q => ordZ (a q) - ρ q) hP'ne
  have hM'ne : ((P.filter fun q => a q ≠ 0).filter
      fun q => ordZ (a q) - ρ q = ordZ (a q₁) - ρ q₁).Nonempty :=
    ⟨q₁, Finset.mem_filter.2 ⟨hq₁, rfl⟩⟩
  obtain ⟨p, hpM, hlast⟩ := exists_last_of_sto (r := r) _ hM'ne
  have hpP' := (Finset.mem_filter.1 hpM).1
  have hμp : ordZ (a p) - ρ p = ordZ (a q₁) - ρ q₁ := (Finset.mem_filter.1 hpM).2
  have hpP : p ∈ P := (Finset.mem_filter.1 hpP').1
  have hap : a p ≠ 0 := (Finset.mem_filter.1 hpP').2
  have hcN : coeffL (a p) (ordZ (a p)) ≠ 0 := coeffL_ordZ hap
  obtain ⟨π, hπ⟩ := exists_retraction (k := k) (K := K)
  let d : K := (coeffL (a p) (ordZ (a p)))⁻¹
  let t : List A → k := fun q => π (d * coeffL (a q) (ordZ (a p)))
  have ht : t p = 1 := by
    show π ((coeffL (a p) (ordZ (a p)))⁻¹ * coeffL (a p) (ordZ (a p))) = 1
    rw [inv_mul_cancel₀ hcN, ← map_one (algebraMap k K), hπ]
  have hlate : ∀ q ∈ P, r p q → t q = 0 := by
    intro q hq hpq
    by_cases hqa : a q = 0
    · simp [t, hqa, coeffL_zero]
    have hqP' : q ∈ P.filter fun q => a q ≠ 0 := Finset.mem_filter.2 ⟨hq, hqa⟩
    have h1 : ordZ (a q₁) - ρ q₁ ≤ ordZ (a q) - ρ q := hmin q hqP'
    have h2 : ordZ (a q) - ρ q ≠ ordZ (a q₁) - ρ q₁ := fun h => by
      rcases hlast q (Finset.mem_filter.2 ⟨hqP', h⟩) with rfl | h'
      · exact irrefl _ hpq
      · exact asymm hpq h'
    have h3 := hmono p q hpq
    have h4 : ordZ (a p) < ordZ (a q) := by omega
    simp [t, coeffL_lt_ordZ h4]
  have hΦ := coeff_mem_of_mem_oldSpan π d (ordZ (a p)) ha
  have hval : ∀ s, ρ s < δ - ρ p →
      π (d * coeffL (∑ q ∈ P, a q * g (q ++ s)) (ordZ (a p))) =
        ∑ q ∈ P, t q * f (q ++ s) := by
    intro s hs
    simp only [coeffL_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    by_cases hqa : a q = 0
    · simp [t, hqa, coeffL_zero]
    have h1 : ordZ (a q₁) - ρ q₁ ≤ ordZ (a q) - ρ q := hmin q (Finset.mem_filter.2 ⟨hq, hqa⟩)
    rw [coeffL_mul_g hfg hρ (a q) (by omega), ← mul_assoc, retraction_mul, mul_comm]
  refine hP p hpP ?_
  have hcut : cutBelow ρ (δ - ρ p) (wordDeriv f p) =
      cutBelow ρ (δ - ρ p)
          (fun s => π (d * coeffL ((∑ q ∈ P, a q • wordDeriv g q) s) (ordZ (a p)))) -
        ∑ q ∈ P.erase p, t q • cutBelow ρ (δ - ρ p) (wordDeriv f q) := by
    funext s
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cutBelow_apply,
      wordDeriv_apply]
    by_cases hs : ρ s < δ - ρ p
    · simp only [ite_eq_left hs]
      rw [hval s hs, ← Finset.add_sum_erase P _ hpP, ht, one_mul, add_sub_cancel_right]
    · simp only [ite_eq_right hs, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [hcut]
  refine Submodule.sub_mem _ (Submodule.mem_map_of_mem (Submodule.mem_sup_left hΦ))
    (Submodule.sum_mem _ fun q hq => ?_)
  obtain ⟨hqp, hqP⟩ := Finset.mem_erase.1 hq
  rcases trichotomous_of r q p with h | h | h
  · exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem
      (Submodule.mem_sup_right (Submodule.subset_span ⟨q, ⟨hqP, h⟩, rfl⟩)))
  · exact absurd h hqp
  · rw [hlate q hqP h, zero_smul]
    exact Submodule.zero_mem _

/-- A successively independent set has at most `r` elements when the derivatives of `g` have
dimension at most `r` modulo `K₀ V`. -/
theorem card_le_of_succIndep (hρ : ∀ u v, ρ (u ++ v) = ρ u + ρ v)
    (hmono : ∀ u v, r u v → ρ u ≤ ρ v) {g : List A → Laurent K}
    (hfg : ∀ w, ∀ j < δ - ρ w, coeffL (g w - MNSeries.C (algebraMap k K (f w))) j = 0)
    {r₀ : ℕ} (hg : Module.rank (Laurent K) ((derivSpan g).map (oldSpan V).mkQ) ≤ r₀)
    {P : Finset (List A)} (hP : SuccIndep ρ r δ f V P) : P.card ≤ r₀ := by
  classical
  let v : P → (derivSpan g).map (oldSpan (K := K) V).mkQ := fun q =>
    ⟨(oldSpan (K := K) V).mkQ (wordDeriv g q),
      Submodule.mem_map_of_mem (wordDeriv_mem_derivSpan g q)⟩
  have hli : LinearIndependent (Laurent K) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have h2 := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, v, Submodule.coe_zero] at h2
    have h3 : (oldSpan V).mkQ (∑ q : P, c q • wordDeriv g q) = 0 := by
      rw [map_sum]
      simpa only [map_smul] using h2
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h3
    have e : ∑ q ∈ P, (if h : q ∈ P then c ⟨q, h⟩ else 0) • wordDeriv g q =
        ∑ q : P, c q • wordDeriv g q := by
      rw [← Finset.sum_coe_sort P]
      exact Finset.sum_congr rfl fun q _ => by rw [dite_eq_left q.2]
    have := eq_zero_of_succIndep hρ hmono hfg hP _ (e ▸ h3) q q.2
    rwa [dite_eq_left q.2] at this
  have h1 := (hli.comp _ P.equivFin.symm.injective).cardinal_lift_le_rank
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at h1
  exact_mod_cast h1.trans hg

/-- **The bound on the retained prefixes.** The retained set is finite with at most `r` elements. -/
theorem retained_finite_ncard_le
    (hwf : WellFounded fun q p => (fun s => f (q ++ s)) ≠ 0 ∧ r q p)
    (hρ : ∀ u v, ρ (u ++ v) = ρ u + ρ v) (hmono : ∀ u v, r u v → ρ u ≤ ρ v)
    {g : List A → Laurent K}
    (hfg : ∀ w, ∀ j < δ - ρ w, coeffL (g w - MNSeries.C (algebraMap k K (f w))) j = 0)
    {r₀ : ℕ} (hg : Module.rank (Laurent K) ((derivSpan g).map (oldSpan V).mkQ) ≤ r₀) :
    {p | IsRetained ρ r δ f V hwf p}.Finite ∧ {p | IsRetained ρ r δ f V hwf p}.ncard ≤ r₀ := by
  have hsub : ∀ P : Finset (List A), ↑P ⊆ {p | IsRetained ρ r δ f V hwf p} →
      SuccIndep ρ r δ f V P := by
    intro P hP p hp hmem
    have hST : {q | q ∈ P ∧ r q p} ⊆ {q | r q p ∧ IsRetained ρ r δ f V hwf q} :=
      fun q hq => ⟨hq.2, hP hq.1⟩
    exact (isRetained_iff hwf p).1 (hP hp) (Submodule.map_mono (priorSpan_mono hST) hmem)
  have hfin : {p | IsRetained ρ r δ f V hwf p}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (r₀ + 1)
    have := card_le_of_succIndep hρ hmono hfg hg (hsub t ht)
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_le_of_succIndep hρ hmono hfg hg (hsub _ (by simp))

end Counting
