module

public import SchubertCounting.Paper.CountingCoeffPathReach

/-!
# Short path bases

Once two consecutive bounded path spans agree, the smaller span is closed under all
path extensions. Until then the dimension strictly increases. A basis of a full
reachable space can therefore be chosen from paths of length at most one less than
the dimension.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {E F ι : Type*} [DivisionRing E] {n : ℕ}

/-- The columns of paths having at most `k` joins. -/
def shortPathColumnSet (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (v : Fin n → E) (k : ℕ) : Set (Fin n → E) :=
  {x | ∃ a es b, es.length ≤ k ∧ affinePath C A a es b *ᵥ v = x}

/-- The subspace spanned by the columns with at most `k` joins. -/
noncomputable def shortPathColumns (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (v : Fin n → E) (k : ℕ) :
    Submodule Eᵐᵒᵖ (Fin n → E) :=
  Submodule.span Eᵐᵒᵖ (shortPathColumnSet C A v k)

variable (C : F → Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n × ι) (Fin n × ι) E)
  (v : Fin n → E)

private theorem shortPathColumns_mono {k k' : ℕ} (h : k ≤ k') :
    shortPathColumns C A v k ≤ shortPathColumns C A v k' :=
  Submodule.span_mono fun _ ⟨a, es, b, hlen, he⟩ => ⟨a, es, b, hlen.trans h, he⟩

private theorem shortPathColumns_le (k : ℕ) :
    shortPathColumns C A v k ≤ pathColumns C A v :=
  Submodule.span_mono fun _ ⟨a, es, b, _, he⟩ => ⟨a, es, b, he⟩

private theorem map_shortPathColumns_le (k : ℕ) (a b : ι) (f : F) :
    (shortPathColumns C A v k).map (mulVecRight (copyBlock A a b * C f)) ≤
      shortPathColumns C A v (k + 1) := by
  refine (Submodule.map_span_le _ _ _).2 ?_
  rintro _ ⟨a', es, b', hlen, rfl⟩
  rw [mulVecRight_apply, Matrix.mulVec_mulVec]
  exact Submodule.subset_span ⟨a, (f, b, a') :: es, b', Nat.succ_le_succ hlen, rfl⟩

private theorem shortPathColumns_eq_of_stable {k : ℕ}
    (h : shortPathColumns C A v (k + 1) ≤ shortPathColumns C A v k) :
    shortPathColumns C A v k = pathColumns C A v := by
  refine le_antisymm (shortPathColumns_le C A v k) (pathColumns_le C A v ?_ ?_)
  · intro a b
    exact Submodule.subset_span ⟨a, [], b, Nat.zero_le k, rfl⟩
  · intro a b f
    exact (map_shortPathColumns_le C A v k a b f).trans h

/-- Paths of length at most one less than the reachable dimension suffice to span. -/
theorem shortPathColumns_eq :
    shortPathColumns C A v (finrank Eᵐᵒᵖ (pathColumns C A v) - 1) = pathColumns C A v := by
  let W := pathColumns C A v
  by_cases hW : W = ⊥
  · refine le_antisymm (shortPathColumns_le C A v _) ?_
    change W ≤ _
    rw [hW]
    exact bot_le
  have hPos : 0 < finrank Eᵐᵒᵖ (shortPathColumns C A v 0) := by
    refine Nat.pos_of_ne_zero fun h => hW ?_
    have h0 : shortPathColumns C A v 0 = ⊥ := Submodule.finrank_eq_zero.mp h
    refine le_antisymm (pathColumns_le C A v ?_ ?_) bot_le
    · intro a b
      rw [← h0]
      exact Submodule.subset_span ⟨a, [], b, Nat.le_refl 0, rfl⟩
    · intro a b f
      simp
  have hdim (k : ℕ) : shortPathColumns C A v k ≠ W →
      k + 1 ≤ finrank Eᵐᵒᵖ (shortPathColumns C A v k) := by
    induction k with
    | zero => exact fun _ => hPos
    | succ k ih =>
      intro hnext
      have hle := shortPathColumns_mono C A v (Nat.le_succ k)
      have hne : shortPathColumns C A v k ≠ W := by
        intro he
        exact hnext (le_antisymm (shortPathColumns_le C A v _) (he ▸ hle))
      have hlt := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge hle fun h => hne (shortPathColumns_eq_of_stable C A v h))
      exact (Nat.succ_le_succ (ih hne)).trans (Nat.succ_le_of_lt hlt)
  by_contra h
  have hWdim : 0 < finrank Eᵐᵒᵖ W := Nat.pos_of_ne_zero fun hz =>
    hW (Submodule.finrank_eq_zero.mp hz)
  have hD := hdim (finrank Eᵐᵒᵖ W - 1) h
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (shortPathColumns_le C A v _) h)
  change finrank Eᵐᵒᵖ (shortPathColumns C A v (finrank Eᵐᵒᵖ W - 1)) <
    finrank Eᵐᵒᵖ W at hlt
  rw [Nat.sub_add_cancel hWdim] at hD
  exact (Nat.not_lt_of_ge hD) hlt

/-- If all columns are reachable, there is a basis made of paths of length at most
`n - 1`. -/
theorem exists_short_path_basis (hFull : pathColumns C A v = ⊤) :
    ∃ b : Basis (Fin n) Eᵐᵒᵖ (Fin n → E),
      ∀ i, b i ∈ shortPathColumnSet C A v (n - 1) := by
  classical
  let t := shortPathColumnSet C A v (n - 1)
  have ht : ⊤ ≤ Submodule.span Eᵐᵒᵖ t := by
    change ⊤ ≤ shortPathColumns C A v (n - 1)
    have hdim : finrank Eᵐᵒᵖ (pathColumns C A v) = n := by
      rw [hFull, finrank_top, finrank_columns, Fintype.card_fin]
    have hs := shortPathColumns_eq C A v
    rw [hdim, hFull] at hs
    rw [hs]
  let b := Basis.ofSpan ht
  let _ := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans
    (finrank_columns.trans (Fintype.card_fin n)))
  refine ⟨b.reindex e, fun i => Basis.ofSpan_subset ht ?_⟩
  exact ⟨e.symm i, by rw [Basis.reindex_apply]⟩

end Counting
