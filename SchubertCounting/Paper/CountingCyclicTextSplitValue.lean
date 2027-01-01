module

public import SchubertCounting.Paper.CountingCyclicTextAlgebra
public import SchubertCounting.Paper.CountingCyclicRationalGauss

/-! # Proposition 5.29 in the cyclic division algebra `𝒟 ⊂ Mat_h(K)`

The central division algebra `𝒟` of Lemma 5.27 is `cycText k m T`, split by `K` through its
matrix representation.

* `textSplit`: the splitting representation `𝒟 ↪ Mat_h(K)`.
* `generic_text` (**Proposition 5.29**): for `A ∈ 𝒟(z)`, `ν(A)` is the least valuation of the
  entries of its image in `Mat_h(K(z))`, and `ν(det A) = h ν(A)`.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix SkewFields CyclicText CentralMultivar

noncomputable section

section Generic

variable (k : Type) [Field k] (m : ℕ) (T : Type)
variable {ι : Type} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

/-- The splitting representation `𝒟 ↪ Mat_h(K)`. -/
abbrev textSplit : cycText k m T →+* Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m T) :=
  (cycText k m T).val.toRingHom

/-- **Proposition 5.29** for the cyclic division algebra `𝒟` of Lemma 5.27 (trivially valued),
split by `K`: for `A ∈ 𝒟(z)` with Gauss costs `w`, (i) `ν(A) = min_{ij} ν(A_{ij})` and (ii)
`ν(det A) = h ν(A)`, where `A ↦ (A_{ij})` is the splitting representation extended to
`𝒟(z) → Mat_h(K(z))`. -/
theorem generic_text (w : (ι →₀ ℕ) →+ ℝ) (x : Frac (cycText k m T) ι) :
    let ν := weightedGaussFrac zeroConstantValuation w
    let M := splitCentralFraction (textSplit k m T) x
    (Finset.univ.inf fun ij : Fin (m + 1) × Fin (m + 1) => ν (M ij.1 ij.2)) =
        fractionGaussValue w x ∧
      ν M.det = Fintype.card (Fin (m + 1)) • fractionGaussValue w x :=
  splitCentralFraction_gauss (textSplit k m T) Subtype.val_injective w x

end Generic

end

end Counting.GaussSeries
