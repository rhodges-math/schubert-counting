module

public import SchubertCounting.Paper.CountingUniversalTupleCyclicCoeffs

/-! # Transporting an affine evaluation through a compatible coefficient split -/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {k M D E F G J : Type*} [Field k] [Field M] [Algebra k M]
  [DivisionRing D] [DivisionRing E] [Field F] [Field G] [Algebra M E]
  [Fintype J] [DecidableEq J] {a h l : ℕ}

/-- A coefficient automorphism fixing the original pencil transports a full evaluation
to the corresponding conjugate tuple in the ordinary split model. -/
theorem foldedSplit_twisted_full (f : D →+* E) (e : E →+* E) (σ : M ≃ₐ[k] M)
    (hFix : ∀ x, e (f x) = f x)
    (hScalar : ∀ x, e (algebraMap M E x) = algebraMap M E (σ x))
    (ρ : D →+* Matrix J J F) (r : E →+* Matrix J J G) (φ : F →+* G)
    (hSplit : ∀ x, r (f x) = (ρ x).map φ)
    (κ : M →+* G) (hκ : ∀ x, r (algebraMap M E x) = Matrix.scalar J (κ x))
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) D) (Y : Fin l → Matrix (Fin h) (Fin h) M)
    (hY : IsUnit (tensMat (fun i => (C i).map f) (optLetter Y))) :
    IsUnit (divisionPencilTensor φ (fun i => FixedJoin.splitCoeffs ρ (C i))
      (optLetter (fun i => (Y i).map (κ.comp σ.toRingHom)))) := by
  let C' := fun i => (C i).map f
  let Y' := fun i => (Y i).map σ.toRingHom
  have he : (tensMat C' (optLetter Y)).map e = tensMat C' (optLetter Y') := by
    refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
    simp only [tensMat, Matrix.map_apply, map_sum, map_mul, C', hFix, hScalar]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hY' : σ (optLetter Y s i j) = optLetter Y' s i j := by
      cases s with
      | none => by_cases hij : i = j <;> simp [optLetter, hij]
      | some s => rfl
    rw [hY']
  have hh := foldedSplit_tensMat_full r κ hκ C' (optLetter Y') (he ▸ hY.map e.mapMatrix)
  have heOrd : divisionPencilTensor φ (fun i => FixedJoin.splitCoeffs ρ (C i))
      (optLetter (fun i => (Y i).map (κ.comp σ.toRingHom))) =
      divisionPencilTensor (RingHom.id G) (fun i => FixedJoin.splitCoeffs r (C' i))
        (fun i => (optLetter Y' i).map κ) := by
    refine Matrix.ext fun ⟨⟨p, u⟩, i⟩ ⟨⟨q, v⟩, j⟩ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    change φ (ρ (C s p q) u v) * optLetter (fun i => (Y i).map (κ.comp σ.toRingHom)) s i j =
      r (f (C s p q)) u v * κ (optLetter Y' s i j)
    rw [hSplit, Matrix.map_apply]
    cases s with
    | none => by_cases hij : i = j <;> simp [optLetter, hij]
    | some s => rfl
  exact heOrd.symm ▸ hh

end
end Counting
