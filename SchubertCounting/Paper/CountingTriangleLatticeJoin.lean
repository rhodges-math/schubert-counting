module

public import SchubertCounting.Paper.CountingValueLatticeRamify

/-! # The join of the target and triangle value lattices -/

@[expose] public section

namespace Counting

variable {V : Type*} [AddCommGroup V]

/-- Equal indices in the join give the same weight formulas and the containment criterion. -/
theorem three_lattice_indices {Γ₀ Γtri Γq : AddSubgroup V} {m : ℕ}
    (hjoin : Γq = Γ₀ ⊔ Γtri)
    (hequal : Γ₀.relIndex (Γ₀ ⊔ Γtri) = Γtri.relIndex (Γ₀ ⊔ Γtri))
    (hweight : Γ₀.relIndex Γq = m) :
    Γtri.relIndex Γq = m ∧ (Γ₀ = Γtri ↔ m = 1) ∧
      (m ≠ 1 → ¬ Γ₀ ≤ Γtri ∧ ¬ Γtri ≤ Γ₀) := by
  have htri : Γtri.relIndex Γq = m := by
    rw [hjoin, ← hequal, ← hjoin]
    exact hweight
  have hleft (hm : m = 1) : Γq ≤ Γ₀ := AddSubgroup.relIndex_eq_one.mp (hweight.trans hm)
  have hright (hm : m = 1) : Γq ≤ Γtri := AddSubgroup.relIndex_eq_one.mp (htri.trans hm)
  refine ⟨htri, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have hq : Γq = Γ₀ := by rw [hjoin, ← h, sup_idem]
    rw [hq, AddSubgroup.relIndex_self] at hweight
    exact hweight.symm
  · intro hm
    rw [hjoin] at hleft hright
    exact le_antisymm (le_sup_left.trans (hright hm)) (le_sup_right.trans (hleft hm))
  · intro hm
    constructor
    · intro h
      apply hm
      rw [hjoin, sup_eq_right.mpr h, AddSubgroup.relIndex_self] at htri
      exact htri.symm
    · intro h
      apply hm
      rw [hjoin, sup_eq_left.mpr h, AddSubgroup.relIndex_self] at hweight
      exact hweight.symm

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Inclusions of intermediate fields induce inclusions of their value groups. -/
theorem fieldValueLattice_mono (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {E F : IntermediateField k K} (h : E ≤ F) :
    fieldValueLattice ν ψ E ≤ fieldValueLattice ν ψ F := by
  intro t ht
  obtain ⟨x, hx, hne, he⟩ := (mem_fieldValueLattice ν ψ E t).mp ht
  exact (mem_fieldValueLattice ν ψ F t).mpr ⟨x, h hx, hne, he⟩

variable {n d : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d}

/-- If the triangle generators are in the solution field and include its parameter values,
then the solution lattice is the join of the target and triangle lattices. -/
theorem chart_three_lattice_join (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (g : LowerPos n → K) (q : Fin d → K) (hg : ∀ e, g e ≠ 0)
    {S : AddSubgroup V}
    (htri : S ≤ fieldValueLattice ν ψ (IntermediateField.adjoin k (Set.range (Sum.elim g q))))
    (hq : ∀ i, ψ (val0 ν (q i)) ∈ S)
    (hsol : fieldValueLattice ν ψ (IntermediateField.adjoin k (Set.range (Sum.elim g q))) =
      AddSubgroup.closure (Set.range (Label.anchorParamValues z L
        (fun e => ψ (val0 ν (g e))) (fun i => ψ (val0 ν (q i)))))) :
    fieldValueLattice ν ψ (IntermediateField.adjoin k (Set.range (Sum.elim g q))) =
      fieldValueLattice ν ψ (IntermediateField.adjoin k (Set.range g)) ⊔ S := by
  let E := IntermediateField.adjoin k (Set.range g)
  let F := IntermediateField.adjoin k (Set.range (Sum.elim g q))
  have hE : E ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨Sum.inl i, rfl⟩
  apply le_antisymm
  · rw [hsol]
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i | j, rfl⟩
    · apply le_sup_left (a := fieldValueLattice ν ψ E)
      exact (mem_fieldValueLattice ν ψ E _).mpr ⟨g (anchorRows z L i),
        IntermediateField.subset_adjoin k _ (Set.mem_range_self _), hg _, rfl⟩
    · exact (show S ≤ fieldValueLattice ν ψ E ⊔ S from le_sup_right) (hq j)
  · exact sup_le (fieldValueLattice_mono ν ψ hE) htri

end Counting
