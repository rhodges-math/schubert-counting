module

public import SchubertCounting.Paper.CountingExchangePivotValuation
public import SchubertCounting.Paper.CountingPivotMoves

/-! # The two lists of tensor factors of a Monge-generic matrix (Lemma 4.21)

Over a valued division ring, start with the diagonal valuations `δ` of a Monge-generic `g` and
append `b₂` at each exchange of the reversal. By (4.22) the completed list contains each `ω_p`
exactly once. Every entry of the current pivot valuation vector is an integral combination of
the entries recorded so far, so replacing each `b₂` by `ξ = b₂ - a₁` or by `η = b₂ - a₂` is a
unitriangular change of basis over `ℤ`. Hence the two lists of tensor factors in (4.18) are
`ℤ`-bases of `Γ₀`.
-/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- The pivot valuation `b₂` of the second row after each exchange of the reversal. -/
noncomputable def reversalSecondPivot (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (g : U)
    (i : Fin (pivotReversalWord (m + 1)).length) : V :=
  divisionRingOrderedPivotValues ν ψ g (pivotReversalOrder (m + 1) (i.val + 1))
    (pivotReversalRows i).2

/-- The first factors of (4.18): the diagonal valuations, then `ξ` at each exchange. -/
noncomputable def reversalFirstFactors (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (g : U) :
    Fin (m + 1) ⊕ Fin (pivotReversalWord (m + 1)).length → V :=
  Sum.elim (divisionRingOrderedPivotValues ν ψ g 1)
    fun i => (divisionRingReversalIncrements ν ψ g i).1

/-- The second factors of (4.18): the diagonal valuations, then `η` at each exchange. -/
noncomputable def reversalSecondFactors (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (g : U) :
    Fin (m + 1) ⊕ Fin (pivotReversalWord (m + 1)).length → V :=
  Sum.elim (divisionRingOrderedPivotValues ν ψ g 1)
    fun i => (divisionRingReversalIncrements ν ψ g i).2

/-- Every entry of the pivot valuation vector after `s` exchanges is an integral combination of
the diagonal valuations and the first `s` values `b₂`. -/
private theorem reversal_pivots_mem (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (g : U)
    (s : ℕ) (hs : s ≤ (pivotReversalWord (m + 1)).length) (x : Fin (m + 1)) :
    divisionRingOrderedPivotValues ν ψ g (pivotReversalOrder (m + 1) s) x ∈
      AddSubgroup.closure (Set.range (divisionRingOrderedPivotValues ν ψ g 1)) ⊔
        AddSubgroup.closure {v | v ∈ (List.ofFn (reversalSecondPivot ν ψ g)).take s} := by
  induction s generalizing x with
  | zero =>
    exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨x, rfl⟩)
  | succ s ih =>
    let i : Fin (pivotReversalWord (m + 1)).length := ⟨s, hs⟩
    let L := AddSubgroup.closure (Set.range (divisionRingOrderedPivotValues ν ψ g 1))
    have hmono : L ⊔ AddSubgroup.closure {v | v ∈ (List.ofFn (reversalSecondPivot ν ψ g)).take s}
        ≤ L ⊔ AddSubgroup.closure
          {v | v ∈ (List.ofFn (reversalSecondPivot ν ψ g)).take (s + 1)} :=
      sup_le_sup_left (AddSubgroup.closure_mono fun v hv =>
        List.take_subset_take_left _ (Nat.le_succ s) hv) _
    have hb : reversalSecondPivot ν ψ g i ∈ L ⊔ AddSubgroup.closure
        {v | v ∈ (List.ofFn (reversalSecondPivot ν ψ g)).take (s + 1)} :=
      AddSubgroup.mem_sup_right (AddSubgroup.subset_closure
        (List.mem_take_iff_getElem.mpr ⟨s, by simp; omega, by simp [i]⟩))
    have ha (y : Fin (m + 1)) := hmono (ih (by omega) y)
    let k := (pivotReversalWord (m + 1))[s]
    let ρ := pivotReversalOrder (m + 1) s
    have hsucc : pivotReversalOrder (m + 1) (s + 1) = ρ * adjSwap k := pivotReversalOrder_succ i
    obtain ⟨hfix, hsum⟩ := divisionRingOrderedPivotValues_step_pair ν ψ g ρ k
    have hb' : divisionRingOrderedPivotValues ν ψ g (ρ * adjSwap k) (ρ (letterRight k)) =
        reversalSecondPivot ν ψ g i := by
      rw [← hsucc]
      rfl
    rw [hsucc]
    by_cases hr : x = ρ (letterRight k)
    · rw [hr, hb']
      exact hb
    by_cases hl : x = ρ (letterLeft k)
    · rw [hl, eq_sub_of_add_eq hsum, hb']
      exact sub_mem (add_mem (ha _) (ha _)) hb
    · rw [hfix x hl hr]
      exact ha x

/-- The lower position recorded at each step of the completed list: the diagonal, then the
position `(j, j - i - 1)` at the exchange of rows `i < j`. -/
private noncomputable def recordedPosition
    (r : Fin (m + 1) ⊕ Fin (pivotReversalWord (m + 1)).length) : LowerPos (m + 1) :=
  match r with
  | .inl i => LowerPos.mk i i le_rfl
  | .inr s =>
    LowerPos.mk (pivotReversalPairEquiv (m + 1) s).val.2
      ⟨(pivotReversalPairEquiv (m + 1) s).val.2.val -
        (pivotReversalPairEquiv (m + 1) s).val.1.val - 1, by
          have := (pivotReversalPairEquiv (m + 1) s).val.2.isLt; omega⟩
      (Fin.le_iff_val_le_val.mpr ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))

private theorem recordedPosition_bijective :
    Function.Bijective (recordedPosition (m := m)) := by
  let e := pivotReversalPairEquiv (m + 1)
  constructor
  · intro r r' h
    have hr := congrArg LowerPos.row h
    have hc := congrArg (fun x : LowerPos (m + 1) => x.col.val) h
    rcases r with i | s <;> rcases r' with j | t
    · exact congrArg Sum.inl hr
    · have hlt := (e t).property
      change i.val = (e t).val.2.val - (e t).val.1.val - 1 at hc
      change i = (e t).val.2 at hr
      have : (e t).val.1.val < (e t).val.2.val := hlt
      rw [hr] at hc
      omega
    · have hlt := (e s).property
      change (e s).val.2.val - (e s).val.1.val - 1 = j.val at hc
      change (e s).val.2 = j at hr
      have : (e s).val.1.val < (e s).val.2.val := hlt
      rw [← hr] at hc
      omega
    · have h1 : (e s).val.1.val < (e s).val.2.val := (e s).property
      have h2 : (e t).val.1.val < (e t).val.2.val := (e t).property
      change (e s).val.2 = (e t).val.2 at hr
      change (e s).val.2.val - (e s).val.1.val - 1 = (e t).val.2.val - (e t).val.1.val - 1 at hc
      have hv := congrArg Fin.val hr
      have hp : e s = e t := Subtype.ext (Prod.ext (Fin.ext (by omega)) hr)
      exact congrArg Sum.inr (e.injective hp)
  · intro x
    by_cases hx : x.col = x.row
    · exact ⟨.inl x.row, LowerPos.ext rfl hx.symm⟩
    · have hlt : x.col.val < x.row.val := lt_of_le_of_ne x.col_le_row (fun h => hx (Fin.ext h))
      let p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} :=
        ⟨(⟨x.row.val - 1 - x.col.val, by omega⟩, x.row), by
          change x.row.val - 1 - x.col.val < x.row.val; omega⟩
      refine ⟨.inr (e.symm p), LowerPos.ext ?_ ?_⟩
      · change (e (e.symm p)).val.2 = x.row
        rw [e.apply_symm_apply]
      · apply Fin.ext
        change (e (e.symm p)).val.2.val - (e (e.symm p)).val.1.val - 1 = x.col.val
        rw [e.apply_symm_apply]
        change x.row.val - (x.row.val - 1 - x.col.val) - 1 = x.col.val
        omega

/-- **The completed list in the proof of Lemma 4.21.** For a Monge-generic `g` over a valued
division ring, the diagonal valuations followed by the values `b₂` of all exchanges of the
reversal are the valuations `ω_p` of the lower triangular entries, each exactly once. -/
theorem reversal_recorded_values (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (g : U)
    (hZ : ∀ r c, r < c → g.val r c = 0) (hN : ∀ r c, c ≤ r → g.val r c ≠ 0)
    (hM : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g.val e.row e.col))) :
    ∃ e : Fin (m + 1) ⊕ Fin (pivotReversalWord (m + 1)).length ≃ LowerPos (m + 1),
      Sum.elim (divisionRingOrderedPivotValues ν ψ g 1) (reversalSecondPivot ν ψ g) =
        (fun p : LowerPos (m + 1) => ψ (val0 ν (g.val p.row p.col))) ∘ e := by
  refine ⟨Equiv.ofBijective _ recordedPosition_bijective, funext fun r => ?_⟩
  rcases r with i | s
  · change divisionRingOrderedPivotValues ν ψ g 1 i = ψ (val0 ν (g.val i i))
    rw [divisionRingPivotValues_lower_diagonal ν ψ g hZ (fun i => hN i i le_rfl)]
  · obtain ⟨c, hc, hc2, hval⟩ := monge_exchange_pivot_value ν ψ g hZ hN hM s
    have hrows := pivotReversalPairEquiv_rows s
    change reversalSecondPivot ν ψ g s = ψ (val0 ν (g.val (pivotReversalPairEquiv (m + 1) s).val.2
      ⟨(pivotReversalPairEquiv (m + 1) s).val.2.val -
        (pivotReversalPairEquiv (m + 1) s).val.1.val - 1, _⟩))
    have h1 : (pivotReversalPairEquiv (m + 1) s).val.2 = (pivotReversalRows s).2 :=
      congrArg Prod.snd hrows
    have h2 : (pivotReversalPairEquiv (m + 1) s).val.1 = (pivotReversalRows s).1 :=
      congrArg Prod.fst hrows
    have hcol : (⟨(pivotReversalPairEquiv (m + 1) s).val.2.val -
        (pivotReversalPairEquiv (m + 1) s).val.1.val - 1, by omega⟩ : Fin (m + 1)) =
          ⟨c, hc⟩ := Fin.ext (by
      change (pivotReversalPairEquiv (m + 1) s).val.2.val -
        (pivotReversalPairEquiv (m + 1) s).val.1.val - 1 = c
      rw [h1, h2]
      omega)
    rw [hcol, h1]
    exact hval

variable [Module ℚ V]

private theorem rat_span_eq_of_closure_eq' {s t : Set V}
    (h : AddSubgroup.closure s = AddSubgroup.closure t) :
    Submodule.span ℚ s = Submodule.span ℚ t := by
  have key : ∀ {s t : Set V}, AddSubgroup.closure s = AddSubgroup.closure t →
      Submodule.span ℚ s ≤ Submodule.span ℚ t := by
    intro s t h
    refine Submodule.span_le.mpr fun x hx => ?_
    have hx' : x ∈ AddSubgroup.closure t := h ▸ AddSubgroup.subset_closure hx
    exact (AddSubgroup.closure_le (Submodule.span ℚ t).toAddSubgroup).mpr
      Submodule.subset_span hx'
  exact le_antisymm (key h) (key h.symm)

/-- A family with the same lattice as an independent family of the same size is
independent. -/
theorem linearIndependent_of_closure_eq {ι : Type*} [Fintype ι] {p q : ι → V}
    (hp : LinearIndependent ℚ p)
    (h : AddSubgroup.closure (Set.range q) = AddSubgroup.closure (Set.range p)) :
    LinearIndependent ℚ q := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card ι = Module.finrank ℚ (Submodule.span ℚ (Set.range q))
  rw [rat_span_eq_of_closure_eq' h, finrank_span_eq_card hp]

omit [Module ℚ V] in
private theorem closure_elim_eq_of_triangular {N : ℕ} (δ : Fin (m + 1) → V) (b f : Fin N → V)
    (h : ∀ s : Fin N, f s - b s ∈ AddSubgroup.closure (Set.range δ) ⊔
      AddSubgroup.closure {v | v ∈ (List.ofFn b).take s.val}) :
    AddSubgroup.closure (Set.range (Sum.elim δ f)) =
      AddSubgroup.closure (Set.range (Sum.elim δ b)) := by
  have hT := closure_eq_of_triangular (AddSubgroup.closure (Set.range δ)) (List.ofFn b)
    (List.ofFn f) (by simp) (fun r hr => by
      have hr' : r < N := by simpa using hr
      simpa only [List.getElem_ofFn] using h ⟨r, hr'⟩)
  have hset (k : Fin N → V) : {v | v ∈ List.ofFn k} = Set.range k :=
    Set.ext fun _ => List.mem_ofFn
  rw [hset, hset] at hT
  rw [Set.Sum.elim_range, Set.Sum.elim_range, AddSubgroup.closure_union,
    AddSubgroup.closure_union]
  exact hT

/-- **Lemma 4.21, the two bases, over a valued division ring.** Let `g` be lower triangular,
nonzero on and below the diagonal, with strictly Monge entry valuations `ω_p` that are
independent over `ℚ`. The diagonal valuations together with the `ξ`, and together with the
`η`, of the exchanges of the reversal pair to `Θ = Θ_ex(g) + ∑ δ_i ⊗ δ_i` (4.18), and both
lists are `ℤ`-bases of `Γ₀ = ∑ ℤ ω_p`. -/
theorem monge_target_bases_division (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (g : U)
    (hZ : ∀ r c, r < c → g.val r c = 0) (hN : ∀ r c, c ≤ r → g.val r c ≠ 0)
    (hM : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g.val e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g.val e.row e.col)))) :
    let δ := divisionRingOrderedPivotValues ν ψ g 1
    let Γ₀ := AddSubgroup.closure
      (Set.range fun e : LowerPos (m + 1) => ψ (val0 ν (g.val e.row e.col)))
    divisionRingExchangeTensor ν ψ g + pivotPairing δ δ =
        ∑ r, reversalFirstFactors ν ψ g r ⊗ₜ[ℚ] reversalSecondFactors ν ψ g r ∧
      LinearIndependent ℚ (reversalFirstFactors ν ψ g) ∧
      LinearIndependent ℚ (reversalSecondFactors ν ψ g) ∧
      AddSubgroup.closure (Set.range (reversalFirstFactors ν ψ g)) = Γ₀ ∧
      AddSubgroup.closure (Set.range (reversalSecondFactors ν ψ g)) = Γ₀ := by
  intro δ Γ₀
  obtain ⟨e, he⟩ := reversal_recorded_values ν ψ g hZ hN hM
  let ω := fun p : LowerPos (m + 1) => ψ (val0 ν (g.val p.row p.col))
  have hB : AddSubgroup.closure (Set.range (Sum.elim δ (reversalSecondPivot ν ψ g))) = Γ₀ := by
    rw [he, e.surjective.range_comp]
  have hBi : LinearIndependent ℚ (Sum.elim δ (reversalSecondPivot ν ψ g)) := by
    rw [he]
    exact hi.comp e e.injective
  have hmem (s : Fin (pivotReversalWord (m + 1)).length) (x : Fin (m + 1)) :=
    reversal_pivots_mem ν ψ g s.val s.isLt.le x
  have hF : AddSubgroup.closure (Set.range (reversalFirstFactors ν ψ g)) = Γ₀ := by
    rw [← hB]
    refine closure_elim_eq_of_triangular δ _ _ fun s => ?_
    rw [show (divisionRingReversalIncrements ν ψ g s).1 - reversalSecondPivot ν ψ g s =
      -divisionRingOrderedPivotValues ν ψ g (pivotReversalOrder (m + 1) s.val)
        (pivotReversalRows s).1 by
      simp only [divisionRingReversalIncrements, reversalSecondPivot]; abel]
    exact neg_mem (hmem s _)
  have hS : AddSubgroup.closure (Set.range (reversalSecondFactors ν ψ g)) = Γ₀ := by
    rw [← hB]
    refine closure_elim_eq_of_triangular δ _ _ fun s => ?_
    rw [show (divisionRingReversalIncrements ν ψ g s).2 - reversalSecondPivot ν ψ g s =
      -divisionRingOrderedPivotValues ν ψ g (pivotReversalOrder (m + 1) s.val)
        (pivotReversalRows s).2 by
      simp only [divisionRingReversalIncrements, reversalSecondPivot]; abel]
    exact neg_mem (hmem s _)
  refine ⟨?_, linearIndependent_of_closure_eq hBi (hF.trans hB.symm),
    linearIndependent_of_closure_eq hBi (hS.trans hB.symm), hF, hS⟩
  have hex : divisionRingExchangeTensor ν ψ g =
      ∑ s, (divisionRingReversalIncrements ν ψ g s).1 ⊗ₜ[ℚ]
        (divisionRingReversalIncrements ν ψ g s).2 := by
    rw [divisionRingExchangeTensor_eq_sum]
    exact Equiv.sum_comp (pivotReversalPairEquiv (m + 1)).symm
      (fun s => (divisionRingReversalIncrements ν ψ g s).1 ⊗ₜ[ℚ]
        (divisionRingReversalIncrements ν ψ g s).2)
  rw [Fintype.sum_sum_type, hex, add_comm]
  rfl

end Counting
