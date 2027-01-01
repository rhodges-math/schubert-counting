module

public import SchubertCounting.Paper.CountingSpecGraphbounds
public import SchubertCounting.Paper.CountingSpecPrime
public import SchubertCounting.Paper.CountingSpecRatConsistency
public import SchubertCounting.Paper.CountingResidueIndependentCount
public import SchubertCounting.Paper.CountingResidueLabelRealization

/-! # The labels consistent for a lexicographic valuation `ν_ω`

Let `ν_ω` be a valuation on an algebraically closed field `𝔽 ⊇ 𝕜` with values in `ℚ^N`, ordered
lexicographically, trivial on `𝕜`, and `g` a lower triangular matrix over `𝔽` with nonzero
entries and `ν_ω(g_p) = ω_p` for a strictly Monge basis `ω`. The labels consistent at `ν_ω`
(Definition 2.38) are the labels passing the Cramer-ratio test `IsConsistent`: Proposition 5.5
identifies consistency at `ν_ω` with consistency over `𝕜`, Lemma 5.22 passes to `ℚ`, and
consistency over `ℚ` is `IsConsistent`.
-/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix GaussSeries Spec

variable {n b : ℕ} {k 𝔽 : Type} [Field k] [Field 𝔽] [Algebra k 𝔽]
variable (u v w : Equiv.Perm (Fin n))

local notation "α" => (Fin.revPerm * u)
local notation "α′" => (Fin.revPerm * v)
local notation "ζ" => (Fin.revPerm * w)

/-- For a lexicographic valuation with `ν(g_p) = ω_p` for a strictly Monge basis `ω`, the
labels consistent at a tuple carrying their values are the labels passing the Cramer-ratio
test `IsConsistent`. -/
theorem valuationConsistentLabels_lex [IsAlgClosed 𝔽]
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (ν : AddValuation 𝔽 (WithTop (Lex (Fin b → ℚ)))) (T : Matrix (Fin n) (Fin n) 𝔽)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k 𝔽 c) = 0)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    (hTω : ∀ e : LowerPos n, ν (T e.row e.col) = ↑(toLex (ω e))) :
    valuationConsistentLabels (a := α) (a' := α′) (z := ζ) (k := k) ν T =
      consistentLabels α α′ ζ ω := by
  have ha := bruhatLE_rev_mul_iff.mpr hu
  have ha' := bruhatLE_rev_mul_iff.mpr hv
  have hl (L : Label n (numParams α α′ ζ)) (hL : L.IsLabel ζ) (r : Fin (numParams α α′ ζ) → 𝔽)
      (hr : ∀ i, r i ≠ 0)
      (hc : LabelCarriesValues L (fun e => val0 ν (T e.row e.col)) (fun i => val0 ν (r i))) :
      LabelConsistentAt (k := k) ν L hL T r ↔ IsConsistent α α′ ζ ω L :=
    (graphbounds u v w k ν L hL ω hω T hTn hTω r hr hConst hc).trans
      ((isConsistentOver_iff_anchorValuation k u v w ω L).symm.trans
        ((prime_label u v w hbal ha ha' ω hω hm L hL k ℚ).trans
          (isConsistentOver_rat_iff_isConsistent u v w ω hω L hL)))
  ext L
  rw [mem_valuationConsistentLabels, mem_consistentLabels]
  constructor
  · rintro ⟨hL, r, hr, hc, ht⟩
    exact ⟨hL, (hl L hL r hr hc).mp ht⟩
  · rintro ⟨hL, ht⟩
    obtain ⟨r, hr, hc⟩ := exists_label_scaling_tuple ν L hL (fun e => T e.row e.col) hTn
    exact ⟨hL, r, hr, hc, (hl L hL r hr hc).mpr ht⟩

end Counting
