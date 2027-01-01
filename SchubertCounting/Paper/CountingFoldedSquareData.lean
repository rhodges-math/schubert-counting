module

public import SchubertCounting.Paper.CountingFoldedOrbit
public import SchubertCounting.Paper.CountingFoldedPadded
public import SchubertCounting.Paper.CountingRankSecondLift

/-! # The fixed homogeneous tuple over the central extension -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields
open scoped Function

variable {K L M : Type*} [Field K] [Field L] [Field M]
variable [Algebra K L] [Algebra K M] [Algebra L M]

/-- Field data for a fixed homogeneous substitution. Its parameters depend only on the
pencil size bound and the number of letters. -/
structure FoldedSquareData (s l : ℕ) where
  /-- Number of inputs in the rectangular test. -/
  b : ℕ
  /-- The shift has size m plus one. -/
  m : ℕ
  /-- Number of tested Frobenius conjugates of the specialized wrap. -/
  q : ℕ
  /-- Generator of the disjoint consecutive stretches. -/
  γ : K
  /-- Generator used for the Vandermonde conjugator. -/
  α : L
  /-- Scalar chosen for the wrap. -/
  β : M
  /-- Frobenius on the conjugation field. -/
  σ : L ≃ₐ[K] L
  /-- Frobenius on the wrap field. -/
  τ : M ≃ₐ[K] M
  /-- The input and output lengths have the prescribed gap. -/
  gap : m + 1 = b + 2 * l * l * s
  /-- The gap is small enough relative to the full cycle. -/
  large : s * (2 * l * l * s) < m + 1
  /-- The powers on the stretches are distinct. -/
  order_bound : b + (l + 1) * (m + 1) ≤ orderOf γ
  /-- The conjugates used in the Vandermonde are distinct. -/
  distinct_α : Function.Injective (fun i : Fin (m + 1) => (σ ^ i.val) α)
  /-- The conjugating Frobenius has the required period. -/
  σ_pow : σ ^ (m + 1) = 1
  /-- The two Frobenius maps are compatible along the central extension. -/
  τ_extends : ∀ x, τ (algebraMap L M x) = algebraMap L M (σ x)
  /-- The wrap scalar is nonzero. -/
  β_ne : β ≠ 0
  /-- The orbit of the wrap contains the specified number of distinct values. -/
  distinct_β : Function.Injective (fun i : Fin q => (τ ^ i.val) β)
  /-- The wrap orbit is longer than the largest test matrix. -/
  orbit_bound : s * (m + 1) < q

namespace FoldedSquareData

variable {s l a : ℕ} (T : FoldedSquareData (K := K) (L := L) (M := M) s l)

/-- The fixed rectangular matrices, before padding and cyclic lifting. -/
noncomputable def rectangle : Fin l → Matrix (Fin (T.m + 1)) (Fin T.b) K :=
  foldedRectFamily T.γ

/-- The first columns of the conjugated rectangles give the cyclic diagonals. -/
noncomputable def diagonals : Fin l → Fin (T.m + 1) → L :=
  fun i p => foldedConjugate T.σ T.α (foldedPadded (T.rectangle i)) p 0

/-- The homogeneous tuple at the fixed wrap scalar. -/
noncomputable def homogeneous : Fin l → Matrix (Fin (T.m + 1)) (Fin (T.m + 1)) M :=
  fun i => foldedWrapped T.σ (T.diagonals i) (algebraMap L M) T.β

variable {D D' k : Type*} [DivisionRing D] [DivisionRing D'] [Field k]
  [Algebra k D] [Algebra k D']

/-- The tensor substitution commutes with extending its coefficient division ring. -/
theorem tensor_map (φ : D →+* D')
    (hφ : ∀ x, φ (algebraMap k D x) = algebraMap k D' x)
    {h : ℕ} (A : Fin l → Matrix (Fin a) (Fin a) D) (Y : Fin l → Matrix (Fin h) (Fin h) k) :
    (tensMat A Y).map φ = tensMat (fun i => (A i).map φ) Y := by
  refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
  simp [tensMat, Matrix.map_apply, map_sum, map_mul, hφ]

section Coefficients

variable {E₀ E₁ E₂ : Type*} [DivisionRing E₀] [DivisionRing E₁] [DivisionRing E₂]
  [Algebra K E₀] [Algebra K E₁] [Algebra L E₁] [Algebra L E₂] [Algebra M E₂]
  [IsScalarTower K L E₁] [IsScalarTower L M E₂]

/-- The fixed homogeneous tuple is full for any coefficient pencil with no shrinking right
space, as soon as its constants extend with the specified Frobenius actions. -/
theorem homogeneous_full (hl : 0 < l) (ha : a ≤ s)
    (A : Fin l → Matrix (Fin a) (Fin a) E₀) (f : E₀ →+* E₁) (g : E₁ →+* E₂)
    (hf : ∀ x, f (algebraMap K E₀ x) = algebraMap K E₁ x)
    (hg : ∀ x, g (algebraMap L E₁ x) = algebraMap L E₂ x)
    (ρ₁ : E₁ →+* E₁) (ρ₂ : E₂ →+* E₂)
    (hρ₁ : (ρ₁^[T.m + 1]) = id)
    (hφ₁ : ∀ x, ρ₁ (algebraMap L E₁ x) = algebraMap L E₁ (T.σ x))
    (hφ₂ : ∀ x, ρ₂ (algebraMap M E₂ x) = algebraMap M E₂ (T.τ x))
    (h₁ : ∀ x, ρ₁ (f x) = f x) (h₂ : ∀ x, ρ₂ (g (f x)) = g (f x))
    (hU : ∀ U : Submodule E₀ᵐᵒᵖ (Fin a → E₀),
      finrank E₀ᵐᵒᵖ U ≤ finrank E₀ᵐᵒᵖ (imgSum A U)) :
    IsUnit (tensMat (fun i => (A i).map (g.comp f)) T.homogeneous) := by
  let A₁ := fun i => (A i).map f
  let A₂ := fun i => (A i).map (g.comp f)
  let Y := fun i => foldedPadded (T.rectangle i)
  have hb : T.b ≤ T.m + 1 := le_trans (Nat.le_add_right _ _) T.gap.symm.le
  have hRect : Function.Injective (mulVecRight (foldedTensor A T.rectangle)) :=
    foldedRect_injective T.γ A hl ha T.gap T.order_bound hU
  have hPad₀ : a * T.b ≤ rightRank (tensMat A Y) :=
    foldedPadded_rank_of_injective A T.rectangle hb hRect
  have hPad₁ : a * T.b ≤ rightRank (tensMat A₁ Y) := by
    rw [← tensor_map f hf A Y, rightRank_map_ringHom]
    exact hPad₀
  have hc (i : Fin l) : foldedConjugate T.σ T.α (Y i) = cycV1 T.σ (T.diagonals i) :=
    foldedConjugate_eq_cycV1 T.σ T.α T.distinct_α T.σ_pow (Y i)
  have hEval : a * T.b ≤ rightRank (tensMat A₁ fun i => cycV1 T.σ (T.diagonals i)) := by
    simp_rw [← hc]
    rw [foldedConjugate_rank T.σ T.α T.distinct_α A₁ Y]
    exact hPad₁
  have hFull₁ := foldedWrap_generic T.σ T.σ_pow T.diagonals A₁ ρ₁ hρ₁ hφ₁
    (fun i p q => h₁ (A i p q)) ha T.gap T.large hEval
  have hMap (W : Fin l → Matrix (Fin (T.m + 1)) (Fin (T.m + 1)) L) :
      (tensMat A₁ W).map g = tensMat A₂ W := tensor_map g hg A₁ W
  have hFull₂ : IsUnit (affZ (foldedWrapLower T.σ T.diagonals A₂)
      (foldedWrapUpper T.σ T.diagonals A₂)) := by
    rw [foldedWrapLower, foldedWrapUpper, ← hMap, ← hMap, ← affZ_map]
    exact hFull₁.map (MNSeries.mapCoeffHom g).mapMatrix
  have hSize := (Nat.mul_le_mul_right (T.m + 1) ha).trans_lt T.orbit_bound
  have hSp := foldedWrap_at_orbit T.σ T.σ_pow T.τ T.τ_extends T.diagonals A₂ ρ₂ hφ₂
    (fun i p q => h₂ (A i p q)) T.β T.β_ne T.distinct_β hSize hFull₂
  have he :
      foldedWrapPencil T.σ T.diagonals (algebraMap L E₂) A₂ (algebraMap M E₂ T.β) =
        tensMat A₂ T.homogeneous := by
    rw [foldedWrapPencil, ← foldedBlocks_eq_tensMat]
    apply congrArg (fun U => flatMat (foldedBlocks A₂ U))
    refine funext fun i => Matrix.ext fun p q => ?_
    simp [homogeneous, foldedWrapped, Matrix.map_apply, map_mul, apply_ite (algebraMap M E₂),
      ← IsScalarTower.algebraMap_apply L M E₂]
  exact he ▸ hSp

end Coefficients
end FoldedSquareData

end Counting
