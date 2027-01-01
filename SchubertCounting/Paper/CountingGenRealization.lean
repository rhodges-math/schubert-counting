module

public import SchubertCounting.Paper.CountingGenRealAlgValuation
public import SchubertCounting.Paper.CountingGenRealExtension

/-! # Proposition 5.31: generic realization in a division algebra

* `generic_realization`: **Proposition 5.31**, collecting (i) `generic_realization_matrices`,
  (ii) `generic_realization_valuation` and (iii) `realization_extension_text` for
  `D = cycText k m T`, `T = GVar m σq ρ`.
-/

@[expose] public section

namespace Counting.GenReal

open Matrix TensorProduct CyclicText GaussSeries

noncomputable section

variable (k : Type) [Field k] (m : ℕ) (σq ρ : Type) [Fintype σq] [Fintype ρ]

local notation "GV" => GVar m σq ρ
local notation "MatΩ" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m (GVar m σq ρ))

/-- **Proposition 5.31.** Let `K(q, Z)` be the field of the scalar `q_j` and matrix `Z_i`
indeterminates, `D = cycText k m T ⊆ Mat_h(Ω)` the algebra of Lemma 5.27 over the central
indeterminates `T = GVar m σq ρ`, and `realEmb : K(q, Z) → Ω`.

(i) `realEmb` is injective and sends each `Z_i` into `D`; `D` contains `K(q) Id_h`; `D` is a
central division algebra of dimension `h²` over its center `F(q, z)`, split by `Ω`.

(ii) For weights `γq`, `γZ` there is a valuation `μ` on `D` with `μ(A) = min_{ij} ν(A_ij)`
whenever the entries of `A` are the images of `(A_ij) ∈ Mat_h(K(q, Z))`, `ν` the Gauss valuation
trivial on `K` with `ν(q_j) = γq_j` and the entries of `Z_i` of valuation `γZ_i`.

(iii) For every finite extension `k'/k`, the ring `D ⊗_k k'` (`extText`) is isomorphic, by
`A ⊗ c ↦ cA`, to the division ring `D'` built over `k'`, a central division algebra of
dimension `h²` over its center. -/
theorem generic_realization (γq : σq → ℝ) (γZ : ρ → ℝ) :
    (Function.Injective (realEmb k m σq ρ) ∧
      (∀ i, (genZ k m σq ρ i).map (realEmb k m σq ρ) = (realZ k m σq ρ i : MatΩ)) ∧
      (∀ f : RationalVarField k σq, Matrix.scalar (Fin (m + 1))
        (realEmb k m σq ρ (qIncl k m σq ρ f)) ∈ cycText k m GV) ∧
      Algebra.IsCentral (CycFixed k m GV) (cycText k m GV) ∧
      Module.finrank (CycFixed k m GV) (cycText k m GV) = (m + 1) ^ 2 ∧
      (letI := Algebra.TensorProduct.rightAlgebra (R := CycFixed k m GV)
        (A := cycText k m GV) (B := CycField k m GV)
        ∀ (A : cycText k m GV) (d : CycField k m GV),
          cyclicSplitRight k m GV (A ⊗ₜ d) = d • (A : MatΩ))) ∧
    (∃ μ : AddValuation (cycText k m GV) (WithTop ℝ),
      ∀ (A : cycText k m GV) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) (genField k m σq ρ)),
        (A : MatΩ) = B.map (realEmb k m σq ρ) →
        μ A = Finset.univ.inf fun ij : Fin (m + 1) × Fin (m + 1) =>
          Counting.weightedGaussFrac zeroConstantValuation
            (gaussCosts (realWeights m σq ρ γq γZ)) (B ij.1 ij.2)) ∧
    ∀ (k' : Type) [Field k'] [Algebra k k'] [FiniteDimensional k k'],
      ∃ φ : extText k k' m GV ≃+* realAlg k' m GV,
        (∀ (A : cycText k m GV) (c : k'), realIota k' m GV (φ (extMk k k' m GV A c)) =
          (A : MatΩ).map (constExt k k' m GV) * algebraMap k' _ c) ∧
        Algebra.IsCentral (CycFixed k' m GV) (cycText k' m GV) ∧
        Module.finrank (CycFixed k' m GV) (cycText k' m GV) = (m + 1) ^ 2 :=
  ⟨generic_realization_matrices k m σq ρ, generic_realization_valuation k m σq ρ γq γZ,
    fun k' _ _ _ => realization_extension_text k k' m GV⟩

end

end Counting.GenReal
