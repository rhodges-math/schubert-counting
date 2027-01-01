module

public import SchubertCounting.Paper.CountingSquareTestPencil
public import SchubertCounting.Paper.CountingFoldedSquareData

/-! # Invertibility of the cyclic deformation

Let `H_0, …, H_{ℓ-1}` be the rectangular matrices of Construction 7.6 over `K`
(`foldedRectFamily γ`, which is `rectSubst` by `rectSubst_eq_folded`), `Ĥ_i` their zero-padded
squares (`foldedPadded`), and `T_i(z)` the cyclic deformations (`sqDeform`). For
coefficient matrices `A_i` of size `a ≤ s` over a division ring `E₁ ⊇ K` (the text's `𝔅_F`) with no
dimension loss, and a homomorphism `g : E₁ → E₂` into a division ring over `L` (the text's
`𝔅_{F^{(b_r)}}`) carrying a Frobenius `ρ` with `ρ^h = id` that fixes the coefficients:

* `cyclic_kernel_bound` is (7.28): `dim ker B(z) ≤ ah - ab = ae ≤ se < h`;
* `cyclic_fullness`: `B(z) = ∑_i A_i ⊗ T_i(z)` is invertible over `E₂(z)`.
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Module Polynomial SkewFields

noncomputable section

attribute [local instance] sqFracDivisionRing

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m l a b s : ℕ}
variable {E₁ E₂ : Type*} [DivisionRing E₁] [DivisionRing E₂] [Algebra K E₁] [Algebra K E₂]
  [Algebra L E₂] [IsScalarTower K L E₂]

/-- The zero-padded rectangular matrices `Ĥ_i` of Construction 7.6. -/
def sqPadded (γ : K) : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  fun i => foldedPadded (foldedRectFamily (b := b) (h := m + 1) γ i)

/-- (7.28): if the coefficients admit no dimension loss over `E₁`, the kernel of
`B(z) = ∑_i A_i ⊗ T_i(z)` over `E₂(z)` has dimension `r ≤ ah - ab = ae ≤ se < h`, where
`e = 2ℓ²s` and `h = m + 1 = b + e`. -/
theorem cyclic_kernel_bound (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α)) (γ : K)
    (hl : 0 < l) (ha : a ≤ s) (hgap : m + 1 = b + 2 * l * l * s)
    (hlarge : s * (2 * l * l * s) < m + 1) (hγ : b + (l + 1) * (m + 1) ≤ orderOf γ)
    (g : E₁ →+* E₂) (hg : ∀ x : K, g (algebraMap K E₁ x) = algebraMap K E₂ x)
    (A : Fin l → Matrix (Fin a) (Fin a) E₁)
    (hU : ∀ U : Submodule E₁ᵐᵒᵖ (Fin a → E₁), finrank E₁ᵐᵒᵖ U ≤ finrank E₁ᵐᵒᵖ (imgSum A U)) :
    rightNullity (sqCyclicPencil σ α (sqPadded (b := b) (m := m) γ) g A) ≤ a * (m + 1) - a * b ∧
      a * (m + 1) - a * b = a * (2 * l * l * s) ∧ a * (2 * l * l * s) ≤ s * (2 * l * l * s) ∧
      s * (2 * l * l * s) < m + 1 := by
  let Y := sqPadded (b := b) (m := m) (l := l) γ
  let A₂ := fun i => (A i).map g
  let c := sqDiagonals σ α Y
  have hb : b ≤ m + 1 := by omega
  have hRect := foldedRect_injective γ A hl ha hgap hγ hU
  have hPad₀ : a * b ≤ rightRank (tensMat A Y) :=
    foldedPadded_rank_of_injective A _ hb hRect
  have hPad₁ : a * b ≤ rightRank (tensMat A₂ Y) := by
    rw [← FoldedSquareData.tensor_map g hg A Y, rightRank_map_ringHom]
    exact hPad₀
  have hc (i : Fin l) : foldedConjugate σ α (Y i) = cycV1 σ (c i) :=
    foldedConjugate_eq_cycV1 σ α hα hσ (Y i)
  have hEval : a * b ≤ rightRank (tensMat A₂ fun i => cycV1 σ (c i)) := by
    simp_rw [← hc]
    rw [foldedConjugate_rank σ α hα A₂ Y]
    exact hPad₁
  have hOne : a * b ≤ rightRank (foldedWrapLower σ c A₂ + (1 : L) • foldedWrapUpper σ c A₂) := by
    rw [foldedWrapLower, foldedWrapUpper, ← tensMat_add_smul]
    simpa only [one_smul, cycVlow_add_cycVup] using hEval
  have hRank := le_rank_affZ _ _ (1 : L) hOne
  have hSize := rightRank_add_rightNullity (affZ (foldedWrapLower σ c A₂) (foldedWrapUpper σ c A₂))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hSize
  have hN : rightNullity (sqCyclicPencil σ α Y g A) =
      rightNullity (affZ (foldedWrapLower σ c A₂) (foldedWrapUpper σ c A₂)) := by
    rw [← sqSeries_rightNullity, sqCyclicPencil_series σ hσ α hα]
  have hW : a * (m + 1) = a * b + a * (2 * l * l * s) := by rw [hgap, Nat.mul_add]
  refine ⟨by rw [hN]; omega, by omega, Nat.mul_le_mul_right _ ha, hlarge⟩

/-- **Invertibility of the cyclic pencil.** If `A_0, …, A_{ℓ-1}` over `E₁ = 𝔅_F` of size `a ≤ s`
admit no dimension loss, `dim(∑_i A_i U) ≥ dim U` for every right subspace `U ⊆ E₁^a`, then
`B(z) = ∑_i A_i ⊗ T_i(z)` is invertible over `E₂(z)`, where `T_i(z)` are the cyclic deformations of
the zero-padded rectangular matrices and the Frobenius `ρ` of `E₂` satisfies `ρ^h = id`, acts as `σ`
on `L` and fixes the coefficients. -/
theorem cyclic_fullness (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α)) (γ : K)
    (hl : 0 < l) (ha : a ≤ s) (hgap : m + 1 = b + 2 * l * l * s)
    (hlarge : s * (2 * l * l * s) < m + 1) (hγ : b + (l + 1) * (m + 1) ≤ orderOf γ)
    (g : E₁ →+* E₂) (hg : ∀ x : K, g (algebraMap K E₁ x) = algebraMap K E₂ x)
    (ρ : E₂ →+* E₂) (hρ : (ρ^[m + 1]) = id)
    (hρL : ∀ x : L, ρ (algebraMap L E₂ x) = algebraMap L E₂ (σ x))
    (A : Fin l → Matrix (Fin a) (Fin a) E₁) (hA : ∀ i p q, ρ (g (A i p q)) = g (A i p q))
    (hU : ∀ U : Submodule E₁ᵐᵒᵖ (Fin a → E₁), finrank E₁ᵐᵒᵖ U ≤ finrank E₁ᵐᵒᵖ (imgSum A U)) :
    IsUnit (sqCyclicPencil σ α (sqPadded (b := b) (m := m) γ) g A) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    cyclic_kernel_bound σ hσ α hα γ hl ha hgap hlarge hγ g hg A hU
  have hd := kernel_divisibility ρ hρ _
    (sqCyclicPencil_frobenius σ hσ α (sqPadded (b := b) (m := m) γ) g A ρ hρL hA)
  apply (isUnit_iff_rightNullity_eq_zero _).mpr
  by_contra hz
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd
  omega

end

end Counting
