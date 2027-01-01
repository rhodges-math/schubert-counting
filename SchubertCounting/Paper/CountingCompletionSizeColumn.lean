module

public import SchubertCounting.Paper.CountingCompletionProduct
public import SchubertCounting.Paper.CountingCompletionPartial
public import SchubertCounting.Paper.CountingSkewHankel

/-!
# The sizes of the least pair

The number of new states: at step `(i, j)` the series `g = ∑_{j ≤ k < i} A_k L_{kj}`, with
`A_k = -W^*_{ik}` of Hankel rank at most `R` over `K₀` and every derivative of `L_{kj}` in the old
space `V`, has derivatives of dimension at most `(1 + |𝒜|) |T| R` modulo `K₀ V` (multiplication by
an old-space series for each term, `rank_sum_prod_le`). If `g` satisfies the error bound
`ν₀(g(w) - f(w)) ≥ δ - ρ(w)` for the prescribed series `f_{ij}`, the partial Hankel rank bound
limits the number of new states by the same number (`newStates_le`). By the Hankel rank bound
`(1 + |𝒜|) P` for inverse entries an entry of the inverse of an affine system of size `P₁` has
Hankel rank at most `(1 + |𝒜|) P₁` (`Counting.inverseHankel_ext`), so `R = (1 + |𝒜|) P₁` and the
number of new states at each step is at most `newStateBound s A P₁ = s (1 + A)² P₁` with
`A = |𝒜| = 2r`.

The old space starts with the empty-word indicator and grows by at most `(2 + A)(1 + A) N` at a
step with `N` new states ( `Counting.oldGrowth`). Over the at most `s` steps of a
column (`oldDim_le_of_steps`) its dimension, hence the Hankel rank of every completed entry of `L`,
is at most `oldDimBound s A P₁ = 1 + s (2 + A)(1 + A) s (1 + A)² P₁`.

The exponents: if every prefix sum `∑_{j ≤ i} d_j` has absolute value at most `B`, then every
`|d_i| ≤ 2B` (`abs_le_of_prefix`); with `B = 2 P M` this is `|d_i| ≤ 4 P M ≤ 4 P (1 + M)`.
-/

@[expose] public section

namespace Counting

open SkewFields

/-- **Bound on new states per step** of the least pair: `s (1 + A)² P₁`. -/
def newStateBound (s A P₁ : ℕ) : ℕ := s * (1 + A) ^ 2 * P₁

/-- **Bound on the old spaces and the Hankel ranks of the entries of `L`**:
`1 + s (2 + A)(1 + A) · newStateBound s A P₁`. -/
def oldDimBound (s A P₁ : ℕ) : ℕ := 1 + s * ((2 + A) * (1 + A) * newStateBound s A P₁)

/-- **Bound on the exponents**: `|d_i| ≤ 4 P (1 + M)`. -/
def expBound (P M : ℕ) : ℕ := 4 * P * (1 + M)

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] {k : Type*}
  [Field k] (a : ι → ℤ)

/-- The derivatives of a sum lie in the sum of the derivative spaces. -/
theorem derivSpan_sum_le {κ : Type*} {L K : Type*} [Field K] (T : Finset κ)
    (f : κ → List L → K) : derivSpan (∑ t ∈ T, f t) ≤ T.sup fun t => derivSpan (f t) := by
  rw [derivSpan, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  have e : wordDeriv (∑ t ∈ T, f t) p = ∑ t ∈ T, wordDeriv (f t) p := by
    funext x
    simp [wordDeriv, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun t ht => ?_
  exact (Finset.le_sup (f := fun t => derivSpan (f t)) ht) (Submodule.subset_span ⟨p, rfl⟩)

/-- **Multiplication by old-space series, summed over a column**: `∑_{k ∈ T} A_k B_k` has
derivatives of dimension at most `(1 + |𝒜|) ∑_k rank(A_k)` modulo `K₀ V`. -/
theorem rank_sum_prod_le {κ : Type*} (V : Submodule k (Word ι → k)) [FiniteDimensional k V]
    (hVred : ∀ g ∈ V, ∀ s, ¬ FreeGroup.IsReduced s → g s = 0)
    (hVpart : ∀ g ∈ V, ∀ ℓ, firstPart ℓ g ∈ V) (T : Finset κ)
    (A : κ → MNSeries (ExtGroup ι a) k) (B : κ → SeriesField k ι a)
    (hB : ∀ t ∈ T, ∀ v, wordDeriv ((CentralCoeffs.free k a).wordCoeff (B t)) v ∈ V) :
    Module.rank (Laurent k) ((derivSpan ((CentralCoeffs.ext k a).wordCoeff
        (∑ t ∈ T, A t * constEmb a k (B t)))).map (oldSpan (K := k) V).mkQ) ≤
      Fintype.card (Option (ι × Bool)) *
        ∑ t ∈ T, Module.rank (Laurent k) (derivSpan ((CentralCoeffs.ext k a).wordCoeff (A t))) := by
  classical
  have e : (CentralCoeffs.ext k a).wordCoeff (∑ t ∈ T, A t * constEmb a k (B t)) =
      ∑ t ∈ T, (CentralCoeffs.ext k a).wordCoeff (A t * constEmb a k (B t)) := by
    funext w
    rw [CentralCoeffs.wordCoeff_sum, Finset.sum_apply]
  rw [e]
  have hle : (derivSpan (∑ t ∈ T, (CentralCoeffs.ext k a).wordCoeff
      (A t * constEmb a k (B t)))).map (oldSpan (K := k) V).mkQ ≤ T.sup fun t =>
        (derivSpan ((CentralCoeffs.ext k a).wordCoeff (A t * constEmb a k (B t)))).map
          (oldSpan (K := k) V).mkQ := by
    refine (Submodule.map_mono (derivSpan_sum_le T _)).trans ?_
    refine Submodule.map_le_iff_le_comap.mpr (Finset.sup_le fun t ht =>
      Submodule.map_le_iff_le_comap.mp ?_)
    exact Finset.le_sup (f := fun t => (derivSpan ((CentralCoeffs.ext k a).wordCoeff
      (A t * constEmb a k (B t)))).map (oldSpan (K := k) V).mkQ) ht
  refine (Submodule.rank_mono hle).trans ((rank_finset_sup_le T _).trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t ht => productOld V hVred hVpart (A t) (B t) (hB t ht)

/-- **The number of new states**: if `g = ∑_{k ∈ T} A_k B_k` satisfies the error bound
`ν₀(g(w) - f(w)) ≥ δ - ρ(w)` for `f` at the cutoff `δ`, each `A_k` has Hankel rank at most `R` over
`K₀` and the derivatives of each `B_k` lie in the old space `V`, the retained prefixes of the
retention rule (the new states of the completion) number at most `(1 + |𝒜|) |T| R`. -/
theorem newStates_le {κ : Type*} (δ : ℤ) (f : SeriesField k ι a) {n : ℕ} {p : Fin n → Word ι}
    {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (V : Submodule k (Word ι → k)) [FiniteDimensional k V]
    (hV : ∀ v ∈ V, ∀ ℓ, (fun s => v (ℓ :: s)) ∈ V)
    (hVred : ∀ g ∈ V, ∀ s, ¬ FreeGroup.IsReduced s → g s = 0)
    (hVpart : ∀ g ∈ V, ∀ ℓ, firstPart ℓ g ∈ V) (T : Finset κ)
    (A : κ → MNSeries (ExtGroup ι a) k) (B : κ → SeriesField k ι a)
    (hB : ∀ t ∈ T, ∀ v, wordDeriv ((CentralCoeffs.free k a).wordCoeff (B t)) v ∈ V) (R : ℕ)
    (hA : ∀ t ∈ T, hankelRank ((CentralCoeffs.ext k a).wordCoeff (A t)) ≤ R)
    (hfg : ∀ w, ∀ j < δ - wordRho a w, coeffL ((CentralCoeffs.ext k a).wordCoeff
      (∑ t ∈ T, A t * constEmb a k (B t)) w -
        MNSeries.C ((CentralCoeffs.free k a).wordCoeff f w)) j = 0) :
    {q | retainedAt a δ f hf V q}.Finite ∧
      {q | retainedAt a δ f hf V q}.ncard ≤ Fintype.card (Option (ι × Bool)) * (T.card * R) := by
  have hsum : ∑ t ∈ T, Module.rank (Laurent k) (derivSpan ((CentralCoeffs.ext k a).wordCoeff
      (A t))) ≤ ∑ t ∈ T, (R : Cardinal) := Finset.sum_le_sum fun t ht => hA t ht
  have hg := (rank_sum_prod_le a V hVred hVpart T A B hB).trans
    (mul_le_mul_of_nonneg_left hsum (zero_le))
  rw [Finset.sum_const, nsmul_eq_mul] at hg
  have hpr := partialRank a δ f hf V hV (K := k) _
    (Fintype.card (Option (ι × Bool)) * (T.card * R)) (by exact_mod_cast hg) fun w j hj => by
      rw [Algebra.algebraMap_self, RingHom.id_apply]
      exact hfg w j hj
  exact hpr.2.2

/-- **The old spaces of a column**: starting from dimension `1` and growing by at most `c N` at
each of `t` steps, the dimension is at most `1 + t c N`. -/
theorem oldDim_le_of_steps (dim : ℕ → ℕ) (c N : ℕ) (h0 : dim 0 ≤ 1)
    (hstep : ∀ t, dim (t + 1) ≤ dim t + c * N) (t : ℕ) : dim t ≤ 1 + t * (c * N) := by
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    calc dim (t + 1) ≤ dim t + c * N := hstep t
      _ ≤ 1 + t * (c * N) + c * N := Nat.add_le_add_right ih _
      _ = 1 + (t + 1) * (c * N) := by ring

/-- **The exponent bound** of the least pair: if all prefix sums of `d` have absolute value
at most `B`, each `|d_i| ≤ 2B`. -/
theorem abs_le_of_prefix {s : ℕ} (dd : Fin s → ℤ) (B : ℤ)
    (h : ∀ i : ℕ, i ≤ s → |∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < i), dd j| ≤ B)
    (i : Fin s) : |dd i| ≤ 2 * B := by
  have e : dd i = ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < i.val + 1), dd j -
      ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < i.val), dd j := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun j : Fin s => j.val < i.val + 1) (fun j : Fin s => j.val < i.val),
      Finset.filter_filter, Finset.filter_filter, add_comm]
    congr 1
    · refine Finset.sum_congr (Finset.filter_congr fun j _ => ⟨fun h => ⟨by omega, h⟩,
        fun h => h.2⟩) fun _ _ => rfl
    · rw [Finset.sum_eq_single i (fun j hj hji => ?_) (fun h => absurd (by simp) h)]
      have := (Finset.mem_filter.mp hj).2
      exact absurd (Fin.ext (by omega)) hji
  rw [e]
  have h1 := h (i.val + 1) i.isLt
  have h2 := h i.val i.isLt.le
  calc _ ≤ |∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < i.val + 1), dd j| +
        |∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < i.val), dd j| := abs_sub _ _
    _ ≤ 2 * B := by linarith

/-- **The exponent bound with the cost size**: from `|∑_{j ≤ i} d_j| ≤ 2 P M` for all prefixes,
`|d_i| ≤ expBound P M = 4 P (1 + M)`. -/
theorem abs_le_expBound {s : ℕ} (dd : Fin s → ℤ) (P M : ℕ)
    (h : ∀ i : ℕ, i ≤ s → |∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < i), dd j| ≤
      2 * P * M) (i : Fin s) : |dd i| ≤ expBound P M := by
  have := abs_le_of_prefix dd _ h i
  simp only [expBound, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  nlinarith [Nat.cast_nonneg (α := ℤ) P, Nat.cast_nonneg (α := ℤ) M]

end Counting
