module

public import SchubertCounting.BruhatIntervals.Words.ParabolicRightOrder
public import SchubertCounting.ReductiveGroups.Roots.Parabolic.Longest
public import SchubertCounting.ReductiveGroups.Roots.Coxeter.BruhatComparison
import all TauCeti.GroupTheory.Coxeter.Parabolic.Basic

/-! # Parabolic Bruhat ideals in Weyl groups

The ordinary root subword order equals the Coxeter Bruhat order. The interval below
a longest parabolic element is its parabolic Weyl subgroup. Right parabolic projection
identifies the lower ideal of a maximal coset element with the ideal of its minimum.
-/

@[expose] public section

noncomputable section
namespace SchubertGeometry
open ReductiveGroups BruhatIntervals
universe u v w x
variable {ι : Type u} {K : Type v} {M : Type w} {N : Type x}
  [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]

private theorem parabolic_eq (b : P.Base) (J : Set b.support) :
    (weylCoxeterSystem b).parabolic J = standardParabolicSubgroup b J := by
  rw [CoxeterSystem.parabolic, standardParabolicSubgroup]
  congr 1
  ext a
  simp only [Set.mem_image, weylCoxeterSystem_simple, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, he.symm⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, he.symm⟩

private theorem minimal_iff (b : P.Base) (J : Set b.support) (d : P.weylGroup) :
    IsMinimalRightParabolic b J d ↔ (weylCoxeterSystem b).IsMinimalCosetRep J d := by
  change (∀ a ∈ standardParabolicSubgroup b J,
    rootInversionCount b d ≤ rootInversionCount b (d * a)) ↔
    ∀ a ∈ (weylCoxeterSystem b).parabolic J,
      (weylCoxeterSystem b).length d ≤ (weylCoxeterSystem b).length (d * a)
  rw [parabolic_eq]
  simp only [weylCoxeterSystem_length]

private theorem longest_greatest (b : P.Base) (J : Set b.support) :
    let : PartialOrder P.weylGroup := (weylCoxeterSystem b).bruhatPartialOrder
    IsGreatest ((weylCoxeterSystem b).parabolic J : Set P.weylGroup)
      (longestParabolicElement b J) := by
  let : PartialOrder P.weylGroup := (weylCoxeterSystem b).bruhatPartialOrder
  dsimp only
  have ha : longestParabolicElement b J ∈ (weylCoxeterSystem b).parabolic J := by
    rw [parabolic_eq]
    exact longestParabolicElement_mem b J
  have hd : IsMinimalLeftRep (weylCoxeterSystem b) J 1 := by
    intro a _
    simp only [CoxeterSystem.length_one]
    exact Nat.zero_le _
  have hdesc : ∀ i ∈ J,
      (weylCoxeterSystem b).IsLeftDescent (longestParabolicElement b J) i := by
    intro i hi
    by_contra hn
    have hinc := (weylCoxeterSystem b).not_isLeftDescent_iff.mp hn
    simp only [weylCoxeterSystem_simple, weylCoxeterSystem_length] at hinc
    have hmem := (standardParabolicSubgroup b J).mul_mem
      (simple_mem_standardParabolicSubgroup b J i hi) (longestParabolicElement_mem b J)
    have hbound := longestParabolicElement_max b J _ hmem
    omega
  apply (parabolic_greatest_iff_descents (weylCoxeterSystem b) ha hd).mp
  simpa only [mul_one] using hdesc

end SchubertGeometry
