module

public import SchubertCounting.SchubertIntersections.PluckerCoordinates
public import SchubertCounting.FlagVarieties.TypeA.Permutations.MonkCovers
public import Mathlib.Order.Fin.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Fundamental-cut coordinates on elementary curves

The first k+1 columns define the coordinate for cut k. A transposition crossing
that cut has normalized Plücker value t, hence derivative one along its elementary curve.
-/

@[expose] public section

namespace SchubertIntersections

open Schubert.FinPermutation

open FlagVarieties Matrix

/-- The first k+1 column positions corresponding to the cut after zero-based position k. -/
def pluckerCutColumns {n : ℕ} (cut : Fin (n - 1)) : Fin (cut.val + 1) ↪o Fin n :=
  Fin.castLEOrderEmb (by have := cut.isLt; omega)

/-- The cut-column inclusion preserves each column's numerical position. -/
@[simp] theorem pluckerCutColumns_val {n : ℕ} (cut : Fin (n - 1)) (i : Fin (cut.val + 1)) :
    (pluckerCutColumns cut i).val = i.val := rfl

/-- A position belongs to the selected columns exactly when it is at or before the cut. -/
theorem mem_range_pluckerCutColumns {n : ℕ} (cut : Fin (n - 1)) (p : Fin n) :
    p ∈ Set.range (pluckerCutColumns cut) ↔ p.val ≤ cut.val := by
  constructor
  · rintro ⟨i, rfl⟩
    have := i.isLt
    simp only [pluckerCutColumns_val]
    omega
  · intro hp
    refine ⟨⟨p.val, by omega⟩, ?_⟩
    exact Fin.ext rfl

/-- The fundamental-cut coordinate of a crossing elementary curve is precisely its parameter. -/
theorem pluckerCutCoordinate_rootCurve {R : Type*} [CommRing R] {n : ℕ}
    (y : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (p q : Fin n)
    (hp : p.val ≤ cut.val) (hq : cut.val < q.val) (t : R) :
    pluckerCoordinate (y * Equiv.swap p q) (pluckerCutColumns cut)
      (pluckerRootCurve y p q t) = t := by
  let i : Fin (cut.val + 1) := ⟨p.val, by omega⟩
  have hi : pluckerCutColumns cut i = p := Fin.ext rfl
  have hq' : q ∉ Set.range (pluckerCutColumns cut) := by
    intro hmem
    have := (mem_range_pluckerCutColumns cut q).mp hmem
    omega
  simpa only [hi] using
    pluckerCoordinate_rootCurve_cross y (pluckerCutColumns cut) i q hq' t

end SchubertIntersections
