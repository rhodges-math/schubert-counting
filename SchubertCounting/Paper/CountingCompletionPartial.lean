module

public import SchubertCounting.Paper.CountingCompletionBound
public import SchubertCounting.SkewFields.TightClosure

/-!
# Rank of a partially specified Hankel matrix

Fix costs `a`, a cutoff `δ` and a series `f ∈ 𝕜((F))` with a full canonical representation. The
coefficients `f(w)` (`CentralCoeffs.wordCoeff`, zero on unreduced words) are prescribed for
`ρ(w) < δ`; at a prefix `p` the prescribed row is `s ↦ f(p s)` on `D_p = {s | ρ(s) < δ - ρ(p)}`. Let
`V` be a space of `𝕜`-valued functions on words closed under derivatives.

**Rank of a partially specified Hankel matrix** (`Counting.partialRank`). Suppose a `K₀`-valued
function `g` on words (`K₀ = K((z))`, `K` an extension of `𝕜`) has derivatives of dimension at most
`r` modulo `K₀ V` and satisfies `ν₀(g(w) - f(w)) ≥ δ - ρ(w)` for every word `w`. In increasing order
`≺`, retain a prefix if its prescribed row is independent of `V` and all earlier retained rows after
restriction to `D_p`. This rule is well defined. The retained set is prefix closed and has size at
most `r`.

The primary value of a word is `Counting.wordRho a w = ρ_a([w])`. The lemma holds for any field
extension `K` of `𝕜`, finite or not, and any `V` closed under derivatives.
-/

@[expose] public section

namespace Counting

open SkewFields

variable {ι : Type*}

/-- The primary value `ρ(w) = ρ_a([w])` of a word. -/
def wordRho (a : ι → ℤ) (w : Word ι) : ℤ := rho a (FreeGroup.mk w)

/-- The primary value is additive under concatenation. -/
theorem wordRho_append (a : ι → ℤ) (u v : Word ι) :
    wordRho a (u ++ v) = wordRho a u + wordRho a v := by
  rw [wordRho, wordRho, wordRho, ← FreeGroup.mul_mk, rho_mul]

variable [LinearOrder ι] [WellFoundedLT ι] {k : Type*} [Field k]

/-- `≺` refines the primary value. -/
theorem wordRho_le_of_wordPrec (a : ι → ℤ) {u v : Word ι} (h : wordPrec a u v) :
    wordRho a u ≤ wordRho a v :=
  rho_le_of_wordPrec a (Or.inr h)

variable [Fintype ι]

/-- The retained prefixes for a series `f` with a full canonical representation:
`IsRetained` for the order `≺`, the primary value, the cutoff `δ` and the space `V`. -/
noncomputable def retainedAt (a : ι → ℤ) (δ : ℤ) (f : SeriesField k ι a) {n : ℕ}
    {p : Fin n → Word ι} {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (V : Submodule k (Word ι → k)) : Word ι → Prop :=
  IsRetained (wordRho a) (wordPrec a) δ ((CentralCoeffs.free k a).wordCoeff f) V
    (hwf_of_isFullCanon f hf)

/-- **Rank of a partially specified Hankel matrix.** The retention rule is well defined (first
clause), the retained set is prefix closed (second clause) and finite of size at most `r` (last two
clauses). -/
theorem partialRank (a : ι → ℤ) (δ : ℤ) (f : SeriesField k ι a) {n : ℕ} {p : Fin n → Word ι}
    {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (V : Submodule k (Word ι → k)) (hV : ∀ v ∈ V, ∀ ℓ, (fun s => v (ℓ :: s)) ∈ V)
    {K : Type*} [Field K] [Algebra k K] (g : Word ι → Laurent K) (r : ℕ)
    (hg : Module.rank (Laurent K) ((derivSpan g).map (oldSpan V).mkQ) ≤ r)
    (hfg : ∀ w, ∀ j < δ - wordRho a w,
      coeffL (g w - MNSeries.C (algebraMap k K ((CentralCoeffs.free k a).wordCoeff f w))) j = 0) :
    (∀ q, retainedAt a δ f hf V q ↔
      cutBelow (wordRho a) (δ - wordRho a q) (wordDeriv ((CentralCoeffs.free k a).wordCoeff f) q) ∉
        (priorSpan ((CentralCoeffs.free k a).wordCoeff f) V
          {q' | wordPrec a q' q ∧ retainedAt a δ f hf V q'}).map
          (cutBelow (wordRho a) (δ - wordRho a q))) ∧
    (∀ q q', retainedAt a δ f hf V (q ++ q') → retainedAt a δ f hf V q) ∧
    {q | retainedAt a δ f hf V q}.Finite ∧ {q | retainedAt a δ f hf V q}.ncard ≤ r := by
  have hR : ∀ u v w, wordPrec a u v → wordPrec a (u ++ w) (v ++ w) :=
    fun _ _ w h => wordLt_append_right h w
  have hmono : ∀ u v, wordPrec a u v → wordRho a u ≤ wordRho a v :=
    fun _ _ h => wordRho_le_of_wordPrec a h
  obtain ⟨h3, h4⟩ := retained_finite_ncard_le (hwf_of_isFullCanon f hf) (wordRho_append a)
    hmono hfg hg
  exact ⟨isRetained_iff _, isRetained_of_append _ hR (wordRho_append a) hmono hV, h3, h4⟩

end Counting
