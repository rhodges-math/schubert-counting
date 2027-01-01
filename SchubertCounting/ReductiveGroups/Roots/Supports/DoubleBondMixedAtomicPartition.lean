module

public import SchubertCounting.ReductiveGroups.Roots.Supports.DoubleBondAtomicPartition

/-!
# Double Bond Mixed Atomic Partition

Occurrence compression in the two-distinct-tail-root case. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- Two roots in the inversion set of a distinct-simple word cannot
sum to any root. Coincident indices are covered by the multiplicity-two branch. -/
theorem boolean_inversion_pair_not_root
    (b : P.Base) (word : List b.support) (hword : word.Nodup)
    {τ γ δ : ι}
    (hτ : τ ∈ leftRootInversionIndices b (simpleWeylWord b word))
    (hγ : γ ∈ leftRootInversionIndices b (simpleWeylWord b word))
    (hsum : P.root δ = P.root τ + P.root γ) : False := by
  classical
  let V : Set M := leftRootInversions b (simpleWeylWord b word)
  let x : V := ⟨P.root τ, ⟨τ, hτ, rfl⟩⟩
  let y : V := ⟨P.root γ, ⟨γ, hγ, rfl⟩⟩
  by_cases hxy : x = y
  · let t : Finset V := {x}
    let mult : V → ℕ := fun _ => 2
    have hv : P.root τ = P.root γ := congrArg Subtype.val hxy
    have hn : 2 ≤ ∑ z ∈ t, mult z := by simp [t, mult]
    have hroot : (∑ z ∈ t, mult z • (z : M)) = P.root δ := by
      simp only [t, mult, Finset.sum_singleton]
      change 2 • P.root τ = P.root δ
      rw [hsum, ← hv, two_nsmul]
    exact (inversion_natSum_not_root_ambient b word hword t mult hn)
      ⟨δ, hroot.symm⟩
  · let t : Finset V := {x, y}
    let mult : V → ℕ := fun _ => 1
    have hnot : x ∉ ({y} : Finset V) := by simpa using hxy
    have hn : 2 ≤ ∑ z ∈ t, mult z := by
      simp [t, mult, Finset.sum_insert hnot]
    have hroot : (∑ z ∈ t, mult z • (z : M)) = P.root δ := by
      simpa only [t, mult, Finset.sum_insert hnot, Finset.sum_singleton,
        one_nsmul, x, y] using hsum.symm
    exact (inversion_natSum_not_root_ambient b word hword t mult hn)
      ⟨δ, hroot.symm⟩

end ReductiveGroups
