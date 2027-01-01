module

public import SchubertCounting.ReductiveGroups.Roots.Inversions.PositiveRootSums

/-!
# Coefficients and support of a multiplicity-free positive-root sum

Coordinates are taken in the integral root-span basis by
`RootPairing.Base`. List positions retain repeated summands as distinct
occurrences.
-/

@[expose] public section

noncomputable section

namespace ReductiveGroups

open scoped BigOperators

variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

/-- The integral simple-root coefficient, in the root-span basis. -/
def simpleRootCoeffInt (b : P.Base) (β : ι) (i : b.support) : ℤ :=
  (b.toWeightBasisInt.repr (P.rootSpanMem ℤ β)) i

/-- Support in the simple-root basis of the integral root span. -/
def simpleRootSupportInt (b : P.Base) (β : ι) : Set b.support :=
  {i | simpleRootCoeffInt b β i ≠ 0}

/-- The inclusion is

```lean
0 ≤ simpleRootCoeffInt b β i
```
-/
theorem simpleRootCoeffInt_nonneg_of_isPos (b : P.Base) (β : ι)
    (hβ : b.IsPos β) (i : b.support) : 0 ≤ simpleRootCoeffInt b β i := by
  classical
  obtain ⟨f, hfSupport, hfSign, hfRoot⟩ := b.exists_root_eq_sum_int β
  have hfNonneg : ∀ j : ι, 0 ≤ f j := by
    rcases hfSign with hfPos | hfNeg
    · exact fun j => hfPos.le j
    · have hheight : b.height β = ∑ j ∈ b.support, f j := b.height_eq_sum hfRoot
      have hsumNonpos : (∑ j ∈ b.support, f j) ≤ 0 :=
        Finset.sum_nonpos (fun j _ => hfNeg.le j)
      exact False.elim ((not_le.mpr hβ) (hheight ▸ hsumNonpos))
  have hrootSubtype : P.root β =
      ∑ j : b.support, f (j : ι) • P.root (j : ι) := by
    simpa only [b.support.sum_subtype (p := (· ∈ b.support))
      (by simp) (F := inferInstance)] using hfRoot
  have hspan : P.rootSpanMem ℤ β =
      ∑ j : b.support, f (j : ι) • b.toWeightBasisInt j := by
    apply Subtype.ext
    simpa using hrootSubtype
  have hcoord : simpleRootCoeffInt b β i = f i := by
    rw [simpleRootCoeffInt, hspan]
    simp [Finsupp.single_apply]
  rw [hcoord]
  exact hfNonneg i

/-- The equality is

```lean
(l.map (fun γ => simpleRootCoeffInt b γ i)).sum =
      simpleRootCoeffInt b β i
```
-/
theorem simpleRootCoeffInt_list_sum (b : P.Base) (l : List ι) (β : ι)
    (hsum : (l.map P.root).sum = P.root β) (i : b.support) :
    (l.map (fun γ => simpleRootCoeffInt b γ i)).sum =
      simpleRootCoeffInt b β i := by
  have hspan := rootLattice_sum_eq_of_root_sum_eq (P := P) l β hsum
  have h := congrArg (fun x : P.rootSpan ℤ => (b.toWeightBasisInt.repr x) i) hspan
  have heval (z : List (b.support →₀ ℤ)) :
      z.sum i = (z.map fun f => f i).sum := by
    induction z with
    | nil => simp
    | cons f z ih => simp [ih]
  simp only [map_list_sum, heval, List.map_map, Function.comp_def] at h
  exact h

end ReductiveGroups
