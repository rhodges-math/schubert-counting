module

public import SchubertCounting.Paper.CountingRankSecondMove

/-! # Preserving fullness while making the constant-letter matrix invertible

A full affine pencil of size (n) excludes at most (n) central shifts. A shift
of an (h) by (h) scalar matrix by a multiple of the identity excludes at most
(h) shifts, by independence of eigenvectors for distinct eigenvalues.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

variable {K E n : Type*} [Field K] [DivisionRing E] [Algebra K E]
  [Fintype n] [DecidableEq n] {h : ℕ}

private theorem card_singular_add_nsmul_one (M : Matrix (Fin h) (Fin h) K) (B : Finset K)
    (hb : ∀ a ∈ B, ¬ IsUnit (M + a • 1)) : B.card ≤ h := by
  choose v hne hv using fun a : B => exists_ker_of_not_isUnit (hb a a.2)
  have he (a : B) : M *ᵥ v a = fun j => v a j * (-(a : K)) := by
    have ha := hv a
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at ha
    calc
      M *ᵥ v a = -((a : K) • v a) := eq_neg_iff_add_eq_zero.mpr ha
      _ = fun j => v a j * (-(a : K)) := by
        funext j
        simp [smul_eq_mul, mul_comm]
  have hcard := card_eigen_le M v (fun a : B => -(a : K)) (fun _ c => mul_comm _ c)
    (fun _ _ hab => Subtype.ext (neg_injective hab)) hne he
  simpa using hcard

/-- Among more than (n+h) trial scalars, a common shift preserves a full (n)-square and
makes the (h)-square scalar matrix invertible. -/
theorem exists_full_affine_shift (P₀ P₁ : Matrix n n E) (hP : IsUnit P₀)
    (M : Matrix (Fin h) (Fin h) K) (T : Finset K) (hT : Fintype.card n + h < T.card) :
    ∃ a ∈ T, IsUnit (P₀ + a • P₁) ∧ IsUnit (M + a • 1) := by
  classical
  let B₀ := T.filter fun a => ¬ IsUnit (P₀ + a • P₁)
  let B₁ := T.filter fun a => ¬ IsUnit (M + a • 1)
  have hg : IsUnit (affZ P₀ P₁) :=
    isUnit_affZ_of_isUnit P₀ P₁ (0 : K) (by simpa only [zero_smul, add_zero] using hP)
  have h₀ : B₀.card ≤ Fintype.card n :=
    card_singular_le P₀ P₁ ((isUnit_iff_mulVec_eq_zero _).mp hg) B₀ fun a ha =>
      exists_ker_of_not_isUnit (Finset.mem_filter.mp ha).2
  have h₁ : B₁.card ≤ h :=
    card_singular_add_nsmul_one M B₁ fun a ha => (Finset.mem_filter.mp ha).2
  have hproper : ¬ T ⊆ B₀ ∪ B₁ := fun hsub =>
    (not_le_of_gt hT) ((Finset.card_le_card hsub).trans
      ((Finset.card_union_le B₀ B₁).trans (Nat.add_le_add h₀ h₁)))
  obtain ⟨a, ha, hab⟩ := Finset.not_subset.mp hproper
  refine ⟨a, ha, ?_, ?_⟩
  · exact not_not.mp fun hz => hab (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ha, hz⟩)))
  · exact not_not.mp fun hz => hab (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ha, hz⟩)))

end Counting
