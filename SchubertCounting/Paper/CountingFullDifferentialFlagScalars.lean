module

public import SchubertCounting.Paper.CountingFullDifferentialFlagCoordinates
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Numbered scalar flag coordinates and their logarithmic tensor -/

@[expose] public section

namespace Counting

open Matrix FullDifferential
open scoped TensorProduct

variable {m : ℕ} {k K Γ V W : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module K W] [Module k W]
variable {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin (m + 1))}
  {g F G b : Matrix (Fin (m + 1)) (Fin (m + 1)) K}

/-- The flag omission scalars in the middle, reversed first, and third chart order. -/
def ThreeFlagSpanData.flagOmissionScalars (data : ThreeFlagSpanData ν ψ u v w g F G) : List K :=
  omissionCoeffs data.secondPath.steps data.secondPath.coeff ++
    ((omissionCoeffs data.firstPath.steps data.firstPath.coeff).reverse ++
      omissionCoeffs data.thirdPath.steps data.thirdPath.coeff)

/-- The flag scalars and the opposite diagonal have the same cardinality
as the lower target entries. -/
theorem ThreeFlagSpanData.flagScalar_length (data : ThreeFlagSpanData ν ψ u v w g F G)
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    data.flagOmissionScalars.length + (m + 1) = numLower (m + 1) := by
  let ω := fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col))
  let p := threeFlagValueList ν ψ data.firstPath data.secondPath data.thirdPath
      data.target.diagonal.val
  have h₀ : Module.finrank ℚ (Submodule.span ℚ (Set.range ω)) = numLower (m + 1) :=
    finrank_span_eq_card hi
  have h₁ : Module.finrank ℚ (Submodule.span ℚ (Set.range p.get)) = p.length := by
    rw [finrank_span_eq_card data.independent, Fintype.card_fin]
  have hspan : Submodule.span ℚ (Set.range ω) = Submodule.span ℚ (Set.range p.get) := data.span_eq
  rw [hspan, h₁] at h₀
  have hp : p.length = data.flagOmissionScalars.length + (m + 1) := by
    simp only [p, threeFlagValueList, chartOmissionValues, ThreeFlagSpanData.flagOmissionScalars,
      List.length_append, List.length_map, List.length_reverse, List.length_ofFn]
    omega
  exact hp.symm.trans h₀

/-- The flag omission scalars followed by the `m + 1` diagonal entries are indexed by the
lower positions. -/
noncomputable def flagScalarEquiv (data : ThreeFlagSpanData ν ψ u v w g F G)
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    Fin data.flagOmissionScalars.length ⊕ Fin (m + 1) ≃ Fin (numLower (m + 1)) :=
  finSumFinEquiv.trans (finCongr (data.flagScalar_length hi))

/-- The full numbered tuple consists of all three chart scalars and the opposite diagonal. -/
noncomputable def ThreeFlagSpanData.flagScalars (data : ThreeFlagSpanData ν ψ u v w g F G)
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    Fin (numLower (m + 1)) → K :=
  Sum.elim data.flagOmissionScalars.get (fun j => data.target.diagonal.val j j) ∘
    (flagScalarEquiv data hi).symm

/-- Any omission scalar in the flag tuple occurs among its numbered entries. -/
theorem ThreeFlagSpanData.mem_range_flagScalars_of_omission
    (data : ThreeFlagSpanData ν ψ u v w g F G)
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col))))
    {x : K} (hx : x ∈ data.flagOmissionScalars) : x ∈ Set.range (data.flagScalars hi) := by
  obtain ⟨i, hi'⟩ := List.mem_iff_get.mp hx
  let e := flagScalarEquiv data hi
  refine ⟨e (Sum.inl i), ?_⟩
  change Sum.elim data.flagOmissionScalars.get (fun j => data.target.diagonal.val j j)
    (e.symm (e (Sum.inl i))) = x
  rw [Equiv.symm_apply_apply]
  exact hi'

/-- Chart parameters from either original flag can be picked out of the full
numbered flag tuple. -/
theorem ThreeFlagSpanData.first_second_coeffs_mem_flagScalars
    (data : ThreeFlagSpanData ν ψ u v w g F G)
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    (∀ x ∈ omissionCoeffs data.firstPath.steps data.firstPath.coeff, x ∈
        Set.range (data.flagScalars hi)) ∧
    (∀ x ∈ omissionCoeffs data.secondPath.steps data.secondPath.coeff, x ∈
        Set.range (data.flagScalars hi)) := by
  constructor
  · intro x hx
    exact data.mem_range_flagScalars_of_omission hi
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_reverse.mpr hx)))
  · intro x hx
    exact data.mem_range_flagScalars_of_omission hi (List.mem_append_left _ hx)

/-- Numbering the flag scalars preserves the set of values of the three
flag coordinates and the opposite diagonal. -/
theorem ThreeFlagSpanData.flagScalars_value_range (data : ThreeFlagSpanData ν ψ u v w g F G)
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    Set.range (fun i => ψ (val0 ν (data.flagScalars hi i))) =
      Set.range (threeFlagValueList ν ψ data.firstPath data.secondPath data.thirdPath
        data.target.diagonal.val).get := by
  let e := flagScalarEquiv data hi
  let o := data.flagOmissionScalars
  let α := fun c : K => ψ (val0 ν c)
  let δ := fun j : Fin (m + 1) => data.target.diagonal.val j j
  let p := threeFlagValueList ν ψ data.firstPath data.secondPath data.thirdPath
      data.target.diagonal.val
  change Set.range ((α ∘ Sum.elim o.get δ) ∘ e.symm) = Set.range p.get
  rw [Set.range_comp, Set.range_eq_univ.mpr e.symm.surjective, Set.image_univ]
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    apply List.mem_iff_get.mp
    cases i with
    | inl i =>
        have h := List.get_mem o i
        change α (o.get i) ∈ p
        simp only [o, ThreeFlagSpanData.flagOmissionScalars, List.mem_append, List.mem_reverse] at h
        rcases h with h | h | h
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
        · exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)))
    | inr i =>
        exact List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  · rintro ⟨i, rfl⟩
    have h := List.get_mem p i
    simp only [p, threeFlagValueList, List.mem_append] at h
    have hOm (c : K) (hc : c ∈ o) : α c ∈ Set.range (α ∘ Sum.elim o.get δ) := by
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
      exact ⟨Sum.inl j, rfl⟩
    rcases h with hx | hy | hz | hd
    · obtain ⟨c, hc, he⟩ := List.mem_map.mp hx
      have hv : α c = p.get i := he
      rw [← hv]
      exact hOm c (List.mem_append_right _ (List.mem_append_left _ (List.mem_reverse.mpr hc)))
    · obtain ⟨c, hc, he⟩ := List.mem_map.mp hy
      have hv : α c = p.get i := he
      rw [← hv]
      exact hOm c (List.mem_append_left _ hc)
    · obtain ⟨c, hc, he⟩ := List.mem_map.mp hz
      have hv : α c = p.get i := he
      rw [← hv]
      exact hOm c (List.mem_append_right _ (List.mem_append_right _ hc))
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hd
      exact ⟨Sum.inr j, hj⟩

/-- The values of the numbered flag scalars are independent. -/
theorem ThreeFlagSpanData.flagScalars_values_independent (data : ThreeFlagSpanData ν ψ u v w g F G)
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    LinearIndependent ℚ (fun i => ψ (val0 ν (data.flagScalars hi i))) := by
  refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
  change Fintype.card (Fin (numLower (m + 1))) = Module.finrank ℚ
    (Submodule.span ℚ (Set.range fun i => ψ (val0 ν (data.flagScalars hi i))))
  rw [data.flagScalars_value_range hi, ← data.span_eq, Fintype.card_fin]
  exact (finrank_span_eq_card hi).symm

end Counting
