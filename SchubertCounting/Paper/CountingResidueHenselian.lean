import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Monic root lifting for the valuation ring -/

namespace Counting

open IsLocalRing Polynomial
open scoped Polynomial

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]

variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring

/-- A monic polynomial over the valuation subring of an algebraically closed field splits
over the valuation subring itself. -/
theorem valuation_monic_splits (f : O[X]) (hf : f.Monic) : f.Splits := by
  have hmap : (f.map (algebraMap O K)).Splits := IsAlgClosed.splits _
  apply hmap.of_splits_algebraMap
  intro x hx
  exact IsIntegrallyClosed.algebraMap_eq_of_integral ⟨f, hf, (mem_rootSet'.mp hx).2⟩

/-- Reducing a monic polynomial reduces its entire root multiset, including multiplicities. -/
theorem valuation_monic_roots_reduce (f : O[X]) (hf : f.Monic) :
    (f.map (residue O)).roots = f.roots.map (residue O) :=
  (valuation_monic_splits v f hf).roots_map_of_ne_zero (hf.map _).ne_zero

/-- Every residual root of a monic polynomial has a root in the valuation subring above it. -/
theorem valuation_monic_lift (f : O[X]) (hf : f.Monic) (t : ResidueField O)
    (ht : (f.map (residue O)).IsRoot t) :
    ∃ a : O, f.IsRoot a ∧ residue O a = t := by
  have h := (mem_roots (hf.map (residue O)).ne_zero).mpr ht
  rw [valuation_monic_roots_reduce v f hf] at h
  obtain ⟨r, hr, he⟩ := Multiset.mem_map.mp h
  exact ⟨r, (mem_roots hf.ne_zero).mp hr, he⟩

end Counting
