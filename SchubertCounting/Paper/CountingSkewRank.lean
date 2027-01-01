module

public import SchubertCounting.SkewFields.Main

/-!
# The rank of an affine pencil

`𝔻` is the division closure of `k` and the letters `Uᵢ` in the Malcev–Neumann series of the free
group for the Magnus order (`SkewFields.FreeSkewField k ι`, costs `0`); its elements are the values
of rational expressions (`SkewFields.mem_rationalClosure_iff`). For costs `a` the series field is
`SkewFields.SeriesField k ι a` and the rational closure `SkewFields.rationalClosure k ι a`.

* `affineRank_formula`: for `A = B₀ + ∑ᵢ Bᵢ Uᵢ` with `n`
  columns, `rank_𝔻 A = n - max_L (dim L - dim ∑ᵢ Bᵢ L)`.
-/

@[expose] public section

namespace Counting

open SkewFields Module

variable {k ι : Type*} [Field k] [LinearOrder ι] [Fintype ι]

/-- **The rank of an affine pencil**: the rank over `𝔻` of an affine pencil `A = B₀ + ∑ᵢ Bᵢ Uᵢ`
with `n` columns is `n - max_L (dim L - dim ∑ᵢ Bᵢ L)`, the maximum over subspaces `L ⊆ kⁿ`. -/
theorem affineRank_formula {m n : Type*} [Fintype m] [Fintype n]
    (B : Option ι → Matrix m n k) :
    ∃ L : Submodule k (n → k),
      (rightRank (evalPencil B (closureU (k := k) 0)) : ℤ) =
        Fintype.card n - (finrank k L - finrank k (pencilImage B L)) ∧
      ∀ L' : Submodule k (n → k),
        (finrank k L' : ℤ) - finrank k (pencilImage B L') ≤
          finrank k L - finrank k (pencilImage B L) := by
  obtain ⟨⟨L, hL⟩, hmax⟩ := isGreatest_rightNullity_closure (a := 0) B
  refine ⟨L, ?_, fun L' => hL ▸ hmax ⟨L', rfl⟩⟩
  have := rightRank_add_rightNullity (evalPencil B (closureU (k := k) 0))
  omega

variable {K : Type*} [Field K] [Algebra k K]

end Counting
