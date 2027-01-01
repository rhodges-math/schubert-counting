module

public import SchubertCounting.Paper.CountingRankForestIntegral

/-! # Normalize the elementary equations in traversal order -/

@[expose] public section

namespace Counting.RankExample.ForestReduction

open Matrix

/-- A nonroot equation with its child coefficient normalized to one. -/
structure PathRow (r : ℕ) (K : Type*) where
  /-- The earlier vertex from the other retained term. -/
  parent : Fin r
  /-- Its signed coefficient divided by the signed child coefficient. -/
  parentCoeff : K
  /-- The index and normalized coefficient of the omitted term, if present. -/
  omitted : Option (Fin r × K)

variable {r : ℕ} {K : Type}

section Ring

variable [Ring K]

/-- A root row is the unit row. Other rows add the two possible terms. -/
def pathSquare (rows : Fin r → Option (PathRow r K)) : Matrix (Fin r) (Fin r) K :=
  fun i j => (if j = i then 1 else 0) + ((rows i).map fun p =>
    (if j = p.parent then p.parentCoeff else 0) +
      (p.omitted.map fun o => if j = o.1 then o.2 else 0).getD 0).getD 0

/-- The normalized matrix computes the rooted equations in each row. -/
theorem pathSquare_mulVec (rows : Fin r → Option (PathRow r K)) (y : Fin r → K) (i : Fin r) :
    (pathSquare rows *ᵥ y) i =
      y i + ((rows i).map fun p =>
        p.parentCoeff * y p.parent + (p.omitted.map fun o => o.2 * y o.1).getD 0).getD 0 := by
  cases h : rows i with
  | none => simp [Matrix.mulVec, dotProduct, pathSquare, h, ite_mul]
  | some p =>
    cases ho : p.omitted with
    | none =>
      simp [Matrix.mulVec, dotProduct, pathSquare, h, ho, add_mul, ite_mul, Finset.sum_add_distrib]
    | some o =>
      simp [Matrix.mulVec, dotProduct, pathSquare, h, ho, add_mul, ite_mul, Finset.sum_add_distrib]

end Ring

variable {Γ : Type} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The child normalization is by a nonzero coefficient with the same value
as that of the parent. The remaining coefficient reduces to zero. -/
theorem pathSquare_integral_traversal (ν : AddValuation K (WithTop Γ))
    (rows : Fin r → Option (PathRow r K)) (root : Fin r → Fin r)
    (hBefore : ∀ i p, rows i = some p → p.parent < i)
    (hRoot : ∀ i p, rows i = some p → root p.parent = root i)
    (hFixed : ∀ i, rows i = none → root i = i)
    (hParent : ∀ i p, rows i = some p → ν p.parentCoeff = 0)
    (hExtra : ∀ i p j c, rows i = some p → p.omitted = some (j,c) →
      j ≠ i ∧ j ≠ p.parent ∧ 0 < ν c) :
    ∃ (A : Matrix (Fin r) (Fin r) ν.toValuation.valuationSubring)
      (F : Traversal r (IsLocalRing.ResidueField ν.toValuation.valuationSubring)),
      (∀ i j, (A i j : K) = pathSquare rows i j) ∧
        (∀ i, F.parent i = ((rows i).map PathRow.parent).getD i) ∧ F.root = root ∧
        A.map (IsLocalRing.residue ν.toValuation.valuationSubring) = F.matrix := by
  let parent (i : Fin r) := ((rows i).map PathRow.parent).getD i
  have hBefore' (i) (hi : parent i ≠ i) : parent i < i := by
    cases hp : rows i with
    | none => simp [parent, hp] at hi
    | some p => simpa only [parent, hp, Option.map_some, Option.getD_some] using hBefore i p hp
  have hRoots (i) : root (parent i) = root i := by
    cases hp : rows i with
    | none => simp [parent, hp]
    | some p => simpa [parent, hp] using hRoot i p hp
  have hFixed' (i) (hi : parent i = i) : root i = i := by
    cases hp : rows i with
    | none => exact hFixed i hp
    | some p =>
      have hh : p.parent = i := by simpa [parent, hp] using hi
      exact ((hBefore i p hp).ne hh).elim

  have hDiag (i) : pathSquare rows i i = 1 := by
    cases hp : rows i with
    | none => simp [pathSquare, hp]
    | some p =>
      have hne : i ≠ p.parent := (hBefore i p hp).ne'
      cases ho : p.omitted with
      | none => simp [pathSquare, hp, ho, hne]
      | some o =>
        rcases o with ⟨j,c⟩
        have hj := (hExtra i p j c hp ho).1.symm
        simp [pathSquare, hp, ho, hne, hj]
  have hValParent (i) (hi : parent i ≠ i) : ν (pathSquare rows i (parent i)) = 0 := by
    cases hp : rows i with
    | none => simp [parent, hp] at hi
    | some p =>
      have hne := (hBefore i p hp).ne
      cases ho : p.omitted with
      | none => simpa [pathSquare, parent, hp, ho, hne] using hParent i p hp
      | some o =>
        rcases o with ⟨j,c⟩
        have hj := (hExtra i p j c hp ho).2.1.symm
        simpa [pathSquare, parent, hp, ho, hne, hj] using hParent i p hp
  have hValRest (i j) (hij : j ≠ i) (hpj : j ≠ parent i) : 0 < ν (pathSquare rows i j) := by
    cases hp : rows i with
    | none => simp [pathSquare, hp, hij]
    | some p =>
      have hne : j ≠ p.parent := by simpa [parent, hp] using hpj
      cases ho : p.omitted with
      | none => simp [pathSquare, hp, ho, hij, hne]
      | some o =>
        rcases o with ⟨e,c⟩
        by_cases h : j = e
        · subst e
          simpa [pathSquare, hp, ho, hij, hne] using (hExtra i p j c hp ho).2.2
        · simp [pathSquare, hp, ho, hij, hne, h]
  obtain ⟨A, F, hA, hP, hR, hRed⟩ := integral_traversal_of_values ν (pathSquare rows)
    parent root hBefore' hRoots hFixed' hDiag hValParent hValRest
  exact ⟨A, F, hA, fun i => congrFun hP i, hR, hRed⟩

/-- Multiplication by the child coefficient recovers the original equation. -/
theorem path_unscale (c p o x y z : K) (hc : c ≠ 0)
    (h : x + (p / c) * y + (o / c) * z = 0) :
    c * x + p * y + o * z = 0 := by
  have hh := congrArg (c * ·) h
  have hp : c * (p / c) = p := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc]
  have ho : c * (o / c) = o := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc]
  simpa only [mul_add, ← mul_assoc, hp, ho, mul_zero] using hh

end Counting.RankExample.ForestReduction
