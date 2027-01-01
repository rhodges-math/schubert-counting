module

public import SchubertCounting.ReductiveGroups.Roots.Supports.TripleBondExpression
public import SchubertCounting.ReductiveGroups.Roots.Supports.TripleBondRootString
public import SchubertCounting.ReductiveGroups.Roots.Parabolic.ParabolicAuxiliaryRoots

/-!
# Parabolic Triple Bond Expression

The parabolic auxiliary-root specialization of the G2 expression. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
attribute [local instance] Classical.decEq

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]

private theorem tripleBond_positive_root_at (b : P.Base) (p q : b.support)
    (hpq : P.pairingIn ℤ (p : ι) (q : ι) = -3)
    (hqp : P.pairingIn ℤ (q : ι) (p : ι) = -1)
    (k : ℕ) (hk : k ≤ 3) :
    ∃ γ : ι, b.IsPos γ ∧
      P.root γ = P.root (p : ι) + (k : ℤ) • P.root (q : ι) := by
  obtain ⟨γ₁, γ₂, γ₃, h₁pos, h₂pos, h₃pos,
    h₁, h₂, h₃, h₃root⟩ := tripleBond_positive_root_string b p q hpq hqp
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with h | h | h | h
  · subst k
    exact ⟨(p : ι), b.isPos_of_mem_support p.property, by simp⟩
  · subst k
    refine ⟨γ₁, h₁pos, ?_⟩
    simpa using h₁
  · subst k
    refine ⟨γ₂, h₂pos, ?_⟩
    rw [h₂, h₁]
    module
  · subst k
    exact ⟨γ₃, h₃pos, by simpa using h₃root⟩

end ReductiveGroups
