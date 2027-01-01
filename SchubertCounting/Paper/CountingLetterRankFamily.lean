module

public import SchubertCounting.Paper.CountingLetterRankFullPoint
public import SchubertCounting.Paper.CountingLetterRankTensor
public import Mathlib.Algebra.Group.Pi.Units

/-! # Simultaneous full substitutions

Take the block diagonal sum of a finite family of full affine pencils. A full
substitution in the sum is full in each block, and the size and field degree
bounds depend on the total order of the family.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields Module

noncomputable section

/-- Evaluating a block diagonal family preserves the individual pencil blocks. -/
theorem evalDivisionPencil_block {E S ι κ : Type*} [DivisionRing E] [DivisionRing S]
    [Fintype ι] [DecidableEq κ] {m : κ → Type*} (φ : E →+* S)
    (C : (j : κ) → Option ι → Matrix (m j) (m j) E) (X : ι → S) :
    evalDivisionPencil φ (fun i => blockDiagonal' fun j => C j i) X =
      blockDiagonal' (fun j => evalDivisionPencil φ (C j) X) := by
  refine Matrix.ext fun ⟨j, a⟩ ⟨k, b⟩ => ?_
  by_cases hj : j = k
  · subst k
    simp [evalDivisionPencil, blockDiagonal'_apply_eq]
  · simp [evalDivisionPencil, blockDiagonal'_apply_ne _ _ _ hj]

/-- Every diagonal block of a full block diagonal square is full. -/
theorem isUnit_divisionBlock_of_isUnit {E κ : Type*} [DivisionRing E] [Fintype κ]
    [DecidableEq κ] {m : κ → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (A : (j : κ) → Matrix (m j) (m j) E) (hA : IsUnit (blockDiagonal' A)) (j : κ) :
    IsUnit (A j) := by
  refine (isUnit_iff_mulVec_eq_zero _).mpr fun v hv => ?_
  let w : (Σ i, m i) → E := fun x => if hi : x.1 = j then v (hi ▸ x.2) else 0
  have hw : blockDiagonal' A *ᵥ w = 0 := by
    funext ⟨i, a⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Pi.zero_apply]
    rw [Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun b _ => by
      rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hi'), zero_mul]) (by simp)]
    by_cases h : i = j
    · subst i
      simpa [w, blockDiagonal'_apply_eq, Matrix.mulVec, dotProduct] using congrFun hv a
    · simp [w, h]
  have hn := (isUnit_iff_mulVec_eq_zero _).mp hA _ hw
  funext a
  simpa [w] using congrFun hn ⟨j, a⟩

variable {k ι κ : Type} [Field k] [Finite k] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype κ] {r : ℕ}

/-- A family of full last-group pencils has one full affine substitution over a logarithmic-degree
extension, with substitution size at most one more than the total pencil order. -/
theorem exists_letterAffine_family (m : κ → ℕ)
    (C : (j : κ) → Option ι → Matrix (Fin (m j)) (Fin (m j)) (SkewD k r))
    (hC : ∀ j, IsUnit (evalDivisionPencil FreeExtension.coeffIncl (C j) FreeExtension.letter)) :
    let N := ∑ j, m j
    ∃ (h : ℕ) (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra k K)
      (_ : FiniteDimensional k K) (Z : ι → Matrix (Fin h) (Fin h) K),
      0 < h ∧ h ≤ N + 1 ∧
        finrank k K = Nat.log 2 (max (normRankTrialBound N) ((N + 1) * (N + 1))) + 1 ∧
      ∀ j, IsUnit (secondMat K (C j) (optLetter Z)) := by
  classical
  let N := ∑ j, m j
  let B : Option ι → Matrix (Σ j, Fin (m j)) (Σ j, Fin (m j)) (SkewD k r) :=
    fun i => blockDiagonal' fun j => C j i
  have hB : IsUnit (evalDivisionPencil FreeExtension.coeffIncl B FreeExtension.letter) := by
    dsimp only [B]
    rw [evalDivisionPencil_block]
    exact (Pi.isUnit_iff.mpr hC).map (blockDiagonal'RingHom (fun j => Fin (m j)) _)
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Σ j, Fin (m j)) = N by
    simp [N, Fintype.card_sigma])
  let A : Option ι → Matrix (Fin N) (Fin N) (SkewD k r) := fun i => Matrix.reindex e e (B i)
  have hA : IsUnit (evalDivisionPencil FreeExtension.coeffIncl A FreeExtension.letter) := by
    have he : evalDivisionPencil FreeExtension.coeffIncl A FreeExtension.letter =
        Matrix.reindex e e (evalDivisionPencil FreeExtension.coeffIncl B FreeExtension.letter) :=
      Matrix.ext fun _ _ => rfl
    rw [he]
    exact hB.map (Matrix.reindexRingEquiv _ e).toRingHom
  obtain ⟨h, K, _, _, _, _, Z, hh, hSize, hDeg, hZ⟩ := exists_letterAffine A hA
  let Y := optLetter Z
  let V := divisionPencilTensor (extendD K r) B (fun i => (Y i).map (constD K r))
  let v₁ := e.prodCongr (Equiv.refl (Fin h))
  have h₁ : secondMat K A Y = Matrix.reindex v₁ v₁ V := Matrix.ext fun _ _ => rfl
  have hV : IsUnit V := by
    rw [h₁] at hZ
    exact (MulEquiv.isUnit_map (Matrix.reindexRingEquiv (SkewD K r) v₁)).mp hZ
  let v₂ := Equiv.sigmaProdDistrib (fun j => Fin (m j)) (Fin h)
  have h₂ : Matrix.reindex v₂ v₂ V = blockDiagonal' (fun j => secondMat K (C j) Y) := by
    refine Matrix.ext fun ⟨j, a, p⟩ ⟨k, b, q⟩ => ?_
    by_cases hj : j = k
    · subst k
      simp [V, v₂, B, divisionPencilTensor, secondMat, Equiv.sigmaProdDistrib,
        blockDiagonal'_apply_eq]
    · simp [V, v₂, B, divisionPencilTensor, Equiv.sigmaProdDistrib,
        blockDiagonal'_apply_ne _ _ _ hj]
  have hu : IsUnit (blockDiagonal' (fun j => secondMat K (C j) Y)) := by
    rw [← h₂]
    exact hV.map (Matrix.reindexRingEquiv _ v₂).toRingHom
  exact ⟨h, K, inferInstance, inferInstance, inferInstance, inferInstance, Z, hh, hSize, hDeg,
    fun j => isUnit_divisionBlock_of_isUnit _ hu j⟩

end

end Counting
