module

public import SchubertCounting.Paper.CountingRankIncreaseRank
public import SchubertCounting.Paper.CountingRankFields
public import SchubertCounting.Paper.CountingRankSecondReduce
public import SchubertCounting.Paper.CountingRankRoundFinal

/-!
# Substitutions over finite extensions

The ranks in the maximum normalized rank are taken over all finite extensions `K` of `k`. Here are
the steps of the proof as statements about such substitutions:

* `SecRankAt C h s`: some substitution of size `h` over a finite extension of `k` has rank `≥ s`;
* `SecBlocksAt C h t`: some substitution of size `h` has an invertible square on `t` whole blocks;
* `secRankAt_large`: the extension may be taken with more than `N` elements;
* `secBlocksAt_of_rank`: **rounding**, rank `> (t-1)h` gives `t` whole blocks;
* `exists_small_of_blocks`: **rounding and size reduction** give size `h ≤ t + 1` and rank `≥ th`;
* `secRankAt_increase`: **increase**, an improving chain of length `l` gives rank `> l · rank`
  at size `hl` (the scalar `z` is specialized in a large extension).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Map

variable {D D' : Type*} [DivisionRing D] [DivisionRing D'] (φ : D →+* D')

/-- Coefficientwise maps fix constants. -/
theorem mapCoeffHom_C (x : D) :
    MNSeries.mapCoeffHom φ (MNSeries.C x : Laur D) = MNSeries.C (φ x) :=
  laur_ext fun a => by
    change φ (coeffL (MNSeries.C x) a) = _
    rw [coeffL_C, coeffL_C]
    split_ifs <;> simp

/-- Coefficientwise maps fix `z^j`. -/
theorem mapCoeffHom_piPow (j : ℤ) : MNSeries.mapCoeffHom φ (piPow j : Laur D) = piPow j :=
  laur_ext fun a => by
    change φ (coeffL (piPow j : Laur D) a) = _
    rw [coeffL_piPow, coeffL_piPow]
    split_ifs <;> simp

/-- `(P₀ + z P₁)^φ = P₀^φ + z P₁^φ`. -/
theorem affZ_map {m n : Type*} (P₀ P₁ : Matrix m n D) :
    (affZ P₀ P₁).map (MNSeries.mapCoeffHom φ) = affZ (P₀.map φ) (P₁.map φ) := by
  refine Matrix.ext fun i j => ?_
  simp only [affZ, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
    map_mul, mapCoeffHom_C, mapCoeffHom_piPow]

end Map

variable {k : Type} [Field k] {r n : ℕ} {F : Type} [Fintype F]

/-- Some substitution of size `h` over a finite extension of `k` has `rank M(Y) ≥ s`. -/
def SecRankAt (C : F → Matrix (Fin n) (Fin n) (SkewD k r)) (h s : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
    (Y : F → Matrix (Fin h) (Fin h) K), s ≤ rightRank (tensMat (extC K C) Y)

/-- Some substitution of size `h` over a finite extension of `k` has an invertible square on at
least `t` whole block rows and block columns. -/
def SecBlocksAt (C : F → Matrix (Fin n) (Fin n) (SkewD k r)) (h t : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
    (Y : F → Matrix (Fin h) (Fin h) K), HasBlocks (tensMat (extC K C) Y) t

variable {C : F → Matrix (Fin n) (Fin n) (SkewD k r)}

/-- Reindexing a substitution. -/
theorem secRankAt_of_equiv {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K]
    {ι : Type} [Fintype ι] {h : ℕ} (e : ι ≃ Fin h) (Y : F → Matrix ι ι K) {s : ℕ}
    (hs : s ≤ rightRank (tensMat (extC K C) Y)) : SecRankAt C h s := by
  refine ⟨K, inferInstance, inferInstance, inferInstance,
    fun i => (Y i).submatrix e.symm e.symm, ?_⟩
  have h1 : tensMat (extC K C) Y = (tensMat (extC K C) fun i =>
      (Y i).submatrix e.symm e.symm).submatrix (Prod.map id e) (Prod.map id e) := by
    refine Matrix.ext fun p q => ?_
    simp [tensMat]
  rw [h1] at hs
  exact hs.trans (rightRank_submatrix_le _ _ _)

/-- **A large finite extension.** -/
theorem secRankAt_large [Finite k] {h s : ℕ} (hR : SecRankAt C h s) (N : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra k K) (_ : FiniteDimensional k K)
      (Y : F → Matrix (Fin h) (Fin h) K),
        N < Fintype.card K ∧ s ≤ rightRank (tensMat (extC K C) Y) := by
  obtain ⟨K, _, _, _, Y, hY⟩ := hR
  have : Finite K := Module.finite_of_finite k
  obtain ⟨K', _, _, _, _, _, hfin, hcard⟩ := exists_large_ext (k := k) K N
  have : FiniteDimensional k K' := Module.Finite.trans K K'
  exact ⟨K', inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => (Y i).map (algebraMap K K'), hcard, by rw [rank_extC_map]; exact hY⟩

/-- **Rounding** over a large finite extension. -/
theorem secBlocksAt_of_rank [Finite k] {m s t : ℕ} (hR : SecRankAt C (m + 1) s)
    (hs : (t - 1) * (m + 1) < s) : SecBlocksAt C (m + 1) t := by
  classical
  obtain ⟨K, _, _, _, _, Y, hK, hY⟩ := secRankAt_large hR (n * (m + 1))
  obtain ⟨L, _, _, σ, hfin, hσ⟩ := exists_cyclic K (m + 1)
  obtain ⟨Y', hY'⟩ := exists_round σ hfin hσ (extC K C) Y hK (hs.trans_le hY)
  exact ⟨K, inferInstance, inferInstance, inferInstance, Y', hY'⟩

/-- Whole blocks give rank `≥ th`. -/
theorem secRankAt_of_blocks {h t : ℕ} (hb : SecBlocksAt C h t) : SecRankAt C h (t * h) := by
  obtain ⟨K, _, _, _, Y, ρ, R, S, hρ, hQ⟩ := hb
  refine ⟨K, inferInstance, inferInstance, inferInstance, Y, ?_⟩
  have h1 := card_le_rightRank_of_ker _ hQ
  have h2 := rightRank_submatrix_le (tensMat (extC K C) Y) (Prod.map R id) (Prod.map S id)
  simp only [Fintype.card_prod, Fintype.card_fin] at h1
  exact (Nat.mul_le_mul_right h hρ).trans (h1.trans h2)

/-- **Size reduction.** -/
theorem secRankAt_reduce {h t : ℕ} (hb : SecBlocksAt C (h + 1) t) (ht1 : 1 ≤ t) (ht : t < h) :
    SecRankAt C h ((t - 1) * h + 1) := by
  obtain ⟨K, _, _, _, Y, hY⟩ := hb
  refine ⟨K, inferInstance, inferInstance, inferInstance,
    fun i => (Y i).submatrix Fin.castSucc Fin.castSucc, ?_⟩
  rw [tensMat_dropLast]
  exact rank_reduce _ hY ht1 ht

/-- **Rounding and size reduction**: `t` whole blocks at some size give rank `≥ th` at
a size `h ≤ t + 1`. -/
theorem exists_small_of_blocks [Finite k] {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ h, 0 < h → SecBlocksAt C h t → ∃ h', 0 < h' ∧ h' ≤ t + 1 ∧ SecRankAt C h' (t * h') := by
  intro h
  induction h with
  | zero => intro h0; omega
  | succ h ih =>
    intro _ hb
    by_cases hs : h + 1 ≤ t + 1
    · exact ⟨h + 1, by omega, hs, secRankAt_of_blocks hb⟩
    · have hR := secRankAt_reduce hb ht1 (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
      exact ih (by omega) (secBlocksAt_of_rank hR (by omega))

/-- **Increase of the normalized rank** with `z` specialized in a large finite extension. -/
theorem secRankAt_increase [Finite k] {h : ℕ} {K : Type} [Field K] [Algebra k K]
    [FiniteDimensional k K] (Y : F → Matrix (Fin h) (Fin h) K) {js : List (F × Fin h × Fin h)}
    {x : Fin n × Fin h → SkewD K r}
    (hc : WongChain (tensMat (extC K C) Y) (dirMat (extC K C)) js x) (d : F × Fin h × Fin h)
    (hd : dirMat (extC K C) d *ᵥ x ∉ LinearMap.range (mulVecRight (tensMat (extC K C) Y))) :
    SecRankAt C (h * (js.length + 1))
      (rightRank (tensMat (extC K C) Y) * (js.length + 1) + 1) := by
  classical
  obtain ⟨ds, hds⟩ := exists_cycle_affZ (extC K C) Y hc d hd
  have : Finite K := Module.finite_of_finite k
  obtain ⟨K', _, _, _, _, _, hfin, hcard⟩ :=
    exists_large_ext (k := k) K (rightRank (tensMat (extC K C) Y) * (js.length + 1) + 1)
  have : FiniteDimensional k K' := Module.Finite.trans K K'
  have h1 : rightRank (tensMat (extC K C) Y) * (js.length + 1) + 1 ≤
      rightRank (affZ
        (tensMat (extC K' C) fun i => (cycBase (l := js.length + 1) Y i).map (algebraMap K K'))
        (tensMat (extC K' C) fun i => (cycEdges (K := K) ds i).map (algebraMap K K'))) := by
    rw [← extC_extC (K := K) (K' := K'), tensMat_extC, tensMat_extC, ← affZ_map,
      rightRank_map_ringHom]
    exact hds
  obtain ⟨α, -, hα⟩ := exists_good_scalar _ _ h1 (Finset.univ : Finset K')
    (by rw [Finset.card_univ]; exact hcard)
  rw [← tensMat_add_smul] at hα
  exact secRankAt_of_equiv finProdFinEquiv _ hα

end Counting
