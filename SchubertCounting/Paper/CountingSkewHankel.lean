module

public import SchubertCounting.SkewFields.Main

/-!
# The Hankel rank of the entries of an inverse

Words are strings in the letters `(i, true) = Uᵢ`, `(i, false) = Uᵢ⁻¹`; the coefficient function
of a series is extended by zero to unreduced words (`SkewFields.CentralCoeffs.wordCoeff`), and
the Hankel rank of a function on words is the dimension of the span of its derivatives
`s ↦ f(p s)` (`SkewFields.hankelRank`).

* `inverseHankel_ext`: the bound for `G = F × ℤ`, with `K₀ = k((z))`.

Here `Q = Q_ε + ∑_ℓ Q_ℓ [ℓ]` is a square of size `P` with coefficient matrices over `K₀`
and two-sided inverse `Q⁻¹`, and every entry of `Q⁻¹` has Hankel rank at most `(1 + |𝒜|) P`
over `K₀`, where `𝒜 = ι × Bool` is the alphabet.
-/

@[expose] public section

namespace Counting

open SkewFields

variable {k ι : Type*} [Field k] [LinearOrder ι] [Fintype ι] {m : Type*} [Fintype m]
  [DecidableEq m]

/-- **The Hankel rank of an inverse** for `G = F × ℤ` (with `K₀ = k((z))`): if
`Q = Q_ε + ∑_ℓ Q_ℓ [ℓ]` over `k((F × ℤ))`, with `Q_ε, Q_ℓ` over `K₀`, has the inverse `Q⁻¹`, every
entry of `Q⁻¹` has Hankel rank at most `(1 + |𝒜|) P` over `K₀`. -/
theorem inverseHankel_ext [DecidableEq ι] (a : ι → ℤ)
    {Q Qi : Matrix m m (MNSeries (ExtGroup ι a) k)}
    {Q₀ : Matrix m m (Laurent k)} {Qℓ : ι × Bool → Matrix m m (Laurent k)}
    (hQ : ∀ i j, Q i j = ExtGroup.zEmb k a (Q₀ i j) +
      ∑ ℓ, ExtGroup.zEmb k a (Qℓ ℓ i j) * MNSeries.of ((ExtGroup.proj a).letter ℓ))
    (h₁ : Q * Qi = 1) (h₂ : Qi * Q = 1) (i j : m) :
    hankelRank ((CentralCoeffs.ext k a).wordCoeff (Qi i j)) ≤
      (1 + Fintype.card (ι × Bool)) * Fintype.card m :=
  hankelRank_inv_le (CentralCoeffs.ext k a) hQ h₁ h₂ i j

end Counting
