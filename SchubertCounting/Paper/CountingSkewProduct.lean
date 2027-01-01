module

public import SchubertCounting.Paper.CountingSkewFull
public import SchubertCounting.SkewFields.ProductCanon

/-!
# Multiplication and free cancellation

For full canonical representations `(α, M, β)` and `(c, N, d)` of two series of `k((F))` (on
the states `Fin r₁`, `Fin r₂`, for the order `≺ = SkewFields.wordPrec a` at costs `a`), the
algorithm `SkewFields.LinRep.prodCanon` computes:

1. the cancellation matrix `C = β c + ∑_ℓ M_ℓ C N_{ℓ⁻¹}`, by iterating the right
   side `r₁ r₂` times from zero (`SkewFields.LinRep.cancelMat`);
2. the representation of the cut product with start `(α, α C)`, transitions
   `[[M_ℓ, M_ℓ C], [0, N_ℓ]]` and terminal column `(0, d)` (`SkewFields.LinRep.cutRep`), followed by
   the reduction filter (`SkewFields.LinRep.filter`), of dimension `(1 + |𝒜|)(r₁ + r₂)`;
3. its full canonical form by the canonical form algorithm.

* `product`: the result is the full canonical representation of the product,
  and the product has rank at most `(1 + |𝒜|)(r₁ + r₂)`.

The positive cycles of the factors and the well-foundedness of `≺` on the prefixes of the product
with nonzero derivative are those of the full canonical form
(`SkewFields.IsFullCanon.positiveCycles`, `SkewFields.wellFounded_wordCoeff`).
-/

@[expose] public section

namespace Counting

open SkewFields

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι]

/-- **Products in canonical form.** Given full canonical representations of `f₁, f₂` of ranks
`r₁, r₂`, the algorithm `prodCanon` returns the full canonical representation of `f₁ f₂`, and the
rank of `f₁ f₂` is at most `(1 + |𝒜|)(r₁ + r₂)`. -/
theorem product (a : ι → ℤ) {f₁ f₂ : SeriesField k ι a} {r₁ r₂ : ℕ}
    {p₁ : Fin r₁ → List (ι × Bool)} {α : Fin r₁ → k} {M : ι × Bool → Matrix (Fin r₁) (Fin r₁) k}
    {β : Fin r₁ → k} {p₂ : Fin r₂ → List (ι × Bool)} {c : Fin r₂ → k}
    {N : ι × Bool → Matrix (Fin r₂) (Fin r₂) k} {d : Fin r₂ → k}
    (h₁ : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f₁) (wordPrec a) p₁ α M β)
    (h₂ : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f₂) (wordPrec a) p₂ c N d) :
    let P := LinRep.prodCanon (wordPrec a) (LinRep.ofData α M β) (LinRep.ofData c N d)
    IsFullCanon ((CentralCoeffs.free k a).wordCoeff (f₁ * f₂)) (wordPrec a) P.words
        P.rep.start P.rep.trans P.rep.term ∧
      hankelRank ((CentralCoeffs.free k a).wordCoeff (f₁ * f₂)) ≤
        (1 + Fintype.card (ι × Bool)) * (r₁ + r₂) := by
  have hf₁ : (CentralCoeffs.free k a).wordCoeff f₁ = (LinRep.ofData α M β).eval :=
    funext fun w => by rw [LinRep.eval_ofData, h₁.eval]
  have hf₂ : (CentralCoeffs.free k a).wordCoeff f₂ = (LinRep.ofData c N d).eval :=
    funext fun w => by rw [LinRep.eval_ofData, h₂.eval]
  have hc₁ := h₁.positiveCycles a (wellFounded_wordCoeff a _ f₁ hf₁)
  have hc₂ := h₂.positiveCycles a (wellFounded_wordCoeff a _ f₂ hf₂)
  have hm := LinRep.wordCoeff_mul _ _ hf₁ hf₂ hc₁ hc₂
  have hwf := wellFounded_wordCoeff a ((LinRep.prodRep (LinRep.ofData α M β)
    (LinRep.ofData c N d)).reindex (Fintype.equivFin _)) (f₁ * f₂)
    (funext fun w => by rw [LinRep.eval_reindex, hm])
  refine ⟨LinRep.isFullCanon_prodCanon _ (hR_wordPrec a) hf₁ hf₂ hc₁ hc₂ hwf, ?_⟩
  have := LinRep.hankelRank_mul_le hf₁ hf₂ hc₁ hc₂
  simpa only [Fintype.card_fin] using this

end Counting
