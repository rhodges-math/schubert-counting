module

public import SchubertCounting.Paper.CountingCoeffPathBases
public import SchubertCounting.Paper.CountingLetterRankLaurent

/-!
# Reconstructing a reduced pencil from paths of the available pencil

The selected rows and columns are bases in a reduced presentation. Scalar path
identities then let the same lists construct the coefficients and both ends in
the available presentation, without finding the two subspace bases explicitly.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

/-- The copy indices and coefficient joins of a path. -/
structure CoeffPathIndex (F α : Type*) where
  /-- The copy index at the start of the path. -/
  first : α
  /-- The coefficient joins along the path: a letter with its two copy indices. -/
  joins : List (F × α × α)
  /-- The copy index at the end of the path. -/
  last : α

variable {E F α : Type*} [DivisionRing E] {s l : ℕ}

/-- The selected path rows, in the order given by the rank tests. -/
def coeffPathRowMatrix (C : F → Matrix (Fin s) (Fin s) E)
    (A : Matrix (Fin s × α) (Fin s × α) E) (u : Fin s → E)
    (rows : Fin l → CoeffPathIndex F α) : Matrix (Fin l) (Fin s) E :=
  Matrix.of fun i j => (u ᵥ* affinePath C A (rows i).first (rows i).joins (rows i).last) j

/-- The selected path columns, in the order given by the rank tests. -/
def coeffPathColumnMatrix (C : F → Matrix (Fin s) (Fin s) E)
    (A : Matrix (Fin s × α) (Fin s × α) E) (v : Fin s → E)
    (cols : Fin l → CoeffPathIndex F α) : Matrix (Fin s) (Fin l) E :=
  Matrix.of fun i j => (affinePath C A (cols j).first (cols j).joins (cols j).last *ᵥ v) i

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

local notation "S" => MNSeries (CostGroup ι 0) E
local notation "coeffC" => (MNSeries.C : E →+* S)

/-- Invertible coefficient changes preserve the represented scalar output. -/
theorem affine_output_change
    (C : Option ι → Matrix (Fin l) (Fin l) E) (u v : Fin l → E)
    (P Q : (Matrix (Fin l) (Fin l) E)ˣ) (B : Matrix (Fin l) (Fin l) S)
    (hB : evalDivisionPencil coeffC C magnusLetter * B = 1) :
    ∃ J : Matrix (Fin l) (Fin l) S,
      evalDivisionPencil coeffC
        (fun f => (↑P : Matrix (Fin l) (Fin l) E) * C f * (↑Q : Matrix (Fin l) (Fin l) E))
        magnusLetter * J = 1 ∧
      (replicateRow Unit (u ᵥ* (↑Q : Matrix (Fin l) (Fin l) E))).map coeffC * J *
        (replicateCol Unit ((↑P : Matrix (Fin l) (Fin l) E) *ᵥ v)).map coeffC =
      (replicateRow Unit u).map coeffC * B * (replicateCol Unit v).map coeffC := by
  let Ps := Units.map (coeffC).mapMatrix.toMonoidHom P
  let Qs := Units.map (coeffC).mapMatrix.toMonoidHom Q
  let J := (↑Qs⁻¹ : Matrix (Fin l) (Fin l) S) * B * (↑Ps⁻¹ : Matrix (Fin l) (Fin l) S)
  have hc (i : ι) (a : E) : Commute (magnusLetter i : S) (coeffC a) :=
    (FreeExtension.coeffIncl_commute_letter a i).symm.map (FreeExtension.seriesIncl (ι := ι))
  refine ⟨J, ?_, ?_⟩
  · rw [evalDivisionPencil_change _ _ _ hc]
    change (↑Ps : Matrix (Fin l) (Fin l) S) * evalDivisionPencil coeffC C magnusLetter *
      (↑Qs : Matrix (Fin l) (Fin l) S) * J = 1
    unfold J
    conv_lhs =>
      simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
    rw [← Matrix.mul_assoc (evalDivisionPencil coeffC C magnusLetter), hB, Matrix.one_mul,
      Units.mul_inv]
  · change (replicateRow Unit u * (↑Q : Matrix (Fin l) (Fin l) E)).map coeffC * J *
      ((↑P : Matrix (Fin l) (Fin l) E) * replicateCol Unit v).map coeffC = _
    rw [Matrix.map_mul, Matrix.map_mul]
    change ((replicateRow Unit u).map coeffC * (↑Qs : Matrix (Fin l) (Fin l) S)) * J *
      ((↑Ps : Matrix (Fin l) (Fin l) S) * (replicateCol Unit v).map coeffC) = _
    unfold J
    simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
    rw [← Matrix.mul_assoc (↑Ps⁻¹ : Matrix (Fin l) (Fin l) S), Units.inv_mul, Matrix.one_mul]

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] in
/-- Projected coefficient and endpoint entries agree when all scalar paths agree. -/
theorem coeffPathProjection_entries {r c : ℕ}
    (C : Option ι → Matrix (Fin s) (Fin s) E) (D : Option ι → Matrix (Fin l) (Fin l) E)
    (A : Matrix (Fin s × α) (Fin s × α) E) (A' : Matrix (Fin l × α) (Fin l × α) E)
    (u v : Fin s → E) (u' v' : Fin l → E)
    (rows : Fin r → CoeffPathIndex (Option ι) α) (cols : Fin c → CoeffPathIndex (Option ι) α)
    (hPath : ∀ a b es, affinePathValue C A u v a es b = affinePathValue D A' u' v' a es b) :
    let P := coeffPathRowMatrix C A u rows
    let Q := coeffPathColumnMatrix C A v cols
    let X := coeffPathRowMatrix D A' u' rows
    let Y := coeffPathColumnMatrix D A' v' cols
    (∀ f, P * C f * Q = X * D f * Y) ∧ P *ᵥ v = X *ᵥ v' ∧ u ᵥ* Q = u' ᵥ* Y := by
  dsimp only
  refine ⟨fun f => Matrix.ext fun i j => ?_, ?_, ?_⟩
  · let p := rows i
    let q := cols j
    have he := hPath p.first q.last (p.joins ++ (f, p.last, q.first) :: q.joins)
    rw [affinePathValue_join, affinePathValue_join] at he
    exact he
  · funext i
    exact hPath (rows i).first (rows i).last (rows i).joins
  · funext j
    have he := hPath (cols j).first (cols j).last (cols j).joins
    rw [affinePathValue, affinePathValue, ← dotProduct_mulVec, ← dotProduct_mulVec] at he
    exact he

end Counting
