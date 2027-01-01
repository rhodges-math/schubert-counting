module

public import SchubertCounting.Paper.CountingRankForestReduction

/-! # Recovering the incidence graph from an anchored forest reduction -/

@[expose] public section

namespace Counting.RankExample.ForestReduction

open Matrix

variable {r : ℕ} {R K E J : Type*} [CommRing R] [IsLocalRing R]
  [Field K] [Fintype J] [DecidableEq J]

/-- Once unscaling the normalized equations realizes the incidence map, the
selected minor is invertible and the normalized graph has exactly the
component support of the forest. -/
theorem incidenceGraph_of_normalized_forest (ψ : R →+* K)
    (A : Matrix (Fin r) (Fin r) R) (T : Traversal r (IsLocalRing.ResidueField R))
    (hA : A.map (IsLocalRing.residue R) = T.matrix)
    (C : Matrix E J K) (I : J → E) (root : J ↪ Fin r) (output : E → Fin r)
    (hRoot : ∀ a, T.parent (root a) = root a)
    (hRootRow : ∀ (a : J) i, A (root a) i = if i = root a then 1 else 0)
    (hOut : ∀ a, output (I a) = root a)
    (d : E → K) (hd : ∀ e, d e ≠ 0)
    (hLift : ∀ (a : J) (y : Fin r → R),
      A *ᵥ y = (fun i => if i = root a then 1 else 0) →
      ∃ s : J → K, ∀ e, (C *ᵥ s) e = d e * ψ (y (output e))) :
    let B := C.submatrix I id
    IsUnit B.det ∧ ∀ e a, ∃ b : R,
      ψ b = (C * B⁻¹) e a * d (I a) / d e ∧
      (IsLocalRing.residue R b ≠ 0 ↔ T.root (output e) = root a) := by
  classical
  intro B
  have hSol a := exists_response_of_reduction T A hA (hRoot a)
  choose y hy hred using hSol
  have hLift' (a : J) := hLift a (y a) (hy a)
  choose s hs using hLift'
  have hY (a b : J) : y a (root b) = if b = a then 1 else 0 := by
    have he := congrFun (hy a) (root b)
    have hRow : (A *ᵥ y a) (root b) = y a (root b) := by
      simp only [Matrix.mulVec, dotProduct, hRootRow, ite_mul, zero_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simpa only [hRow, root.injective.eq_iff] using he
  let S : Matrix J J K := fun i j => s j i / d (I j)
  have hMul (e : E) (j : J) : (C * S) e j = (C *ᵥ s j) e / d (I j) := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    change (∑ i, C e i * (s j i / d (I j))) = (∑ i, C e i * s j i) / d (I j)
    simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
  have hB : B * S = 1 := by
    refine Matrix.ext fun i j => ?_
    change (C * S) (I i) j = _
    rw [hMul, hs, hOut, hY, Matrix.one_apply]
    by_cases he : i = j
    · subst j
      simp [div_self (hd (I i))]
    · simp [he]
  have hUnit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp (IsUnit.of_mul_eq_one S hB)
  have hInv : B⁻¹ = S := by
    calc
      _ = B⁻¹ * (B * S) := by rw [hB, Matrix.mul_one]
      _ = S := Matrix.nonsing_inv_mul_cancel_left B S hUnit
  refine ⟨hUnit, fun e j => ⟨y j (output e), ?_, hred j (output e)⟩⟩
  rw [hInv, hMul, hs, div_mul_cancel₀ _ (hd (I j)), mul_div_cancel_left₀ _ (hd e)]

end Counting.RankExample.ForestReduction
