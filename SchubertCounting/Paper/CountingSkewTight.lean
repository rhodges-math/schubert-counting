module

public import SchubertCounting.SkewFields.TightFull

/-!
# Series in full canonical form lie in `𝔻`

For costs `a`, `𝔻` is the rational closure of `k` and the letters in `k((F))`
(`SkewFields.rationalClosure k ι a`). A series `f ∈ k((F))` is in full canonical form when
`(p, α, M, β)` is the full canonical representation of its coefficient function for the order `≺`
(`SkewFields.wordPrec a`).

* `tight_mem`: a series in full canonical form belongs to `𝔻`, and it equals
  `α (I - ∑_ℓ M_ℓ [ℓ])⁻¹ β`, the inverse being the matrix of path sums, with entries in `𝔻`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι]

/-- **Series in full canonical form lie in `𝔻`**: a series `f` in full canonical form `(p, α, M, β)`
belongs to `𝔻`; the matrix `I - ∑_ℓ M_ℓ [ℓ]` has a two-sided inverse `Z` with entries in `𝔻`, and
`f = α Z β`. -/
theorem tight_mem (a : ι → ℤ) (f : SeriesField k ι a) {n : ℕ} {p : Fin n → List (ι × Bool)}
    {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) :
    f ∈ rationalClosure k ι a ∧ ∃ Z : Matrix (Fin n) (Fin n) (SeriesField k ι a),
      (∀ i j, Z i j ∈ rationalClosure k ι a) ∧
      Z * (1 - (LinRep.ofData α M β).letterMat a) = 1 ∧
      (1 - (LinRep.ofData α M β).letterMat a) * Z = 1 ∧ f = LinRep.uZv α β Z :=
  mem_rationalClosure_of_isFullCanon f h

end Counting
