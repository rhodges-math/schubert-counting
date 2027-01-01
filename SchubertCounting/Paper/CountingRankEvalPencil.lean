module

public import SchubertCounting.Paper.CountingRankEvalBlocks
public import SchubertCounting.Paper.CountingRankStatements
public import Mathlib.Algebra.Group.Pi.Units

/-!
# The common domain: a common invertible evaluation of affine pencils

**The common invertible evaluation**, from the maximum normalized rank
(`Counting.commonPencil_of_secondRank : SecondRank → CommonPencil`): invertible affine pencils over
`𝔻` of total order `N` have a common invertible evaluation `Uᵢ ↦ Zᵢ` at some size `ℓ ≤ N + 2`
over a finite extension of the finite field `k`.

Take the direct sum `B₀ + ∑ᵢ Bᵢ Uᵢ` of the given pencils; it shrinks no subspace of `k^N`, by the
rank formula for affine pencils over the free skew field. Homogenize with a letter `U₀` multiplying
`B₀` and add `U₀` as a further diagonal summand; the family `C_j` still shrinks no subspace
(`noShrink_extra`), so for the maximum normalized rank with no first letters (coefficients `𝔻 = k`)
the maximum normalized rank is `t = N + 1`, attained at a size `h ≤ N + 2`. The last summand forces
`Y₀` to be invertible, and right multiplication by `I ⊗ Y₀⁻¹` gives the affine evaluation at
`Zᵢ = Yᵢ Y₀⁻¹` (`dehomogenize`); each summand is a diagonal block of it.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

/-- The evaluation `pencilAt B Z` is the flattened evaluation of the pencil at `Z`. -/
theorem pencilAt_eq {k K : Type*} [Field k] [Field K] [Algebra k K] {r m n ℓ : ℕ}
    (B : Option (Fin r) → Matrix (Fin m) (Fin n) k) (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    pencilAt B Z = flatMat (evalPencilR B Z) := by
  ext p q
  simp [pencilAt, flatMat, evalPencilR, algebraMap_eq_diagonal, diagonal_mul, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.sum_apply, Pi.algebraMap_apply]

/-- `∑_j (e B_j e⁻¹) ⊗ Y_j` is the reindexed `∑_j B_j ⊗ Y_j`. -/
theorem kronSum_reindex {k K : Type*} [Field k] [Field K] [Algebra k K] {F m m' : Type*}
    [Fintype F] {h : ℕ} (e : m ≃ m') (B : F → Matrix m m k) (Y : F → Matrix (Fin h) (Fin h) K) :
    kronSum (fun j => reindex e e (B j)) Y =
      reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) (kronSum B Y) := by
  ext p q
  simp [kronSum_apply]

/-- **The common invertible evaluation**, from the **maximum normalized rank**. -/
theorem commonPencil_of_secondRank (hS : SecondRank) : CommonPencil := by
  intro k _ _ r κ _ m B hB
  classical
  set N := ∑ t, m t
  set Bs : Option (Fin r) → Matrix (Σ t, Fin (m t)) (Σ t, Fin (m t)) k :=
    fun j => blockDiagonal' fun t => B t j
  have hBs : IsUnit (evalPencil Bs (letterD k r)) := by
    rw [evalPencil_blockDiagonal']
    exact (Pi.isUnit_iff.mpr hB).map (blockDiagonal'RingHom (fun t => Fin (m t)) (SkewD k r))
  have hcard : Fintype.card ((Σ t, Fin (m t)) ⊕ Unit) = N + 1 := by
    simp [N, Fintype.card_sigma]
  set e := Fintype.equivFinOfCardEq hcard
  set C0 : Option (Fin r) → Matrix (Fin (N + 1)) (Fin (N + 1)) k :=
    fun j => reindex e e (extraSummand Bs j)
  have hC0 : NoShrink C0 := noShrink_reindex e (noShrink_extra (noShrink_of_isUnit Bs hBs))
  set C := fun j => (C0 j).map (constD k 0)
  obtain ⟨t, L, -, ⟨h, K, _, _, _, Y, hh0, hht, hrk⟩, ht, -, -⟩ :=
    hS k 0 (N + 1) (Option (Fin r)) C
  have hdef : defect C L ≤ 0 := defect_nonpos_of_noShrink (constD k 0) constD_zero_surjective hC0 L
  -- `M(Y)` is the image of the matrix `∑_j C_j ⊗ Y_j` over `K`
  have hmap : secondMat K C Y = (kronSum C0 Y).map (constD K 0) := by
    ext p q
    simp only [secondMat, C, Matrix.map_apply, extendD_constD, kronSum_apply, map_sum, map_mul]
  have hnull := rightNullity_map_ringHom (constD K 0) (kronSum C0 Y)
  have hs1 := rightRank_add_rightNullity (secondMat K C Y)
  have hs2 := rightRank_add_rightNullity (kronSum C0 Y)
  rw [hmap] at hrk hs1
  simp only [Fintype.card_prod, Fintype.card_fin] at hs1 hs2
  have htN : t = N + 1 := by
    have h1 : (N + 1 : ℤ) ≤ t := by omega
    have h2 : t * h ≤ (N + 1) * h := by omega
    have h3 := Nat.le_of_mul_le_mul_right h2 hh0
    omega
  subst htN
  have hunit : IsUnit (kronSum C0 Y) := by
    rw [isUnit_iff_rightNullity_eq_zero]
    have : (N + 1) * h + rightNullity (kronSum C0 Y) = (N + 1) * h := by
      rw [← hnull]; omega
    omega
  have hunit' : IsUnit (kronSum (extraSummand Bs) Y) := by
    rw [kronSum_reindex] at hunit
    have := hunit.map (reindexAlgEquiv K K (e.prodCongr (Equiv.refl (Fin h)))).symm
    rwa [← Matrix.coe_reindexAlgEquiv K K, AlgEquiv.symm_apply_apply] at this
  set Z : Fin r → Matrix (Fin h) (Fin h) K := fun i => Y (some i) * (Y none)⁻¹
  have hZ := dehomogenize Bs Y hunit'
  have hbl : IsUnit (blockDiagonal' fun t => flatMat (evalPencilR (B t) Z)) := by
    rw [← flatMat_evalPencilR_blockDiagonal']
    have := hZ.map (reindexAlgEquiv K K (Equiv.sigmaProdDistrib (fun t => Fin (m t)) (Fin h)))
    rwa [Matrix.coe_reindexAlgEquiv] at this
  refine ⟨h, K, inferInstance, inferInstance, inferInstance, Z, hh0, by omega, fun t => ?_⟩
  rw [pencilAt_eq]
  exact isUnit_block_of_isUnit _ hbl t

end Counting
