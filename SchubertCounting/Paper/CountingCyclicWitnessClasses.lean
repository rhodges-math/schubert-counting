module

public import SchubertCounting.Paper.CountingValueLatticeQuotient
public import SchubertCounting.Paper.CountingVectorsRepsLabel

/-! # Centering the witnesses in the exponent quotient -/

@[expose] public section

namespace Counting

open Matrix

variable {n d : ℕ} {L : Label n d}
variable {z : Equiv.Perm (Fin n)}

/-- The integer row of a witness after subtracting the anchor contribution. -/
def centeredWitnessRow (k₀ v : Fin d → ℤ) : Fin d → ℤ :=
  v - ((d : ℤ) + 1) • k₀

private theorem cast_centeredWitnessRow (k₀ v : Fin d → ℤ) :
    castVec (centeredWitnessRow k₀ v) = castVec v - ((d : ℚ) + 1) • castVec k₀ := by
  ext i
  simp [castVec, centeredWitnessRow]

private theorem cast_sub_row (x y : Fin d → ℤ) :
    castVec (x - y) = castVec x - castVec y := by
  ext i
  simp [castVec]

private theorem cast_mem_exponentRows (x : Fin d → ℤ) :
    castVec x ∈ rowLattice L.exponentMatrix ↔ x ∈ L.exponentRelations := by
  rw [mem_rowLattice]
  change (∃ y, castVec x = castVec y ᵥ* L.exponentMatrix.map Int.cast) ↔
    ∃ y, y ᵥ* L.exponentMatrix = x
  simp only [← castVec_vecMul, castVec_injective.eq_iff]
  exact exists_congr fun _ => eq_comm

/-- The class of the centered witness modulo the rows of the label's exponent matrix. -/
noncomputable def centeredWitnessClass (L : Label n d) (k₀ v : Fin d → ℤ) :
    (Fin d → ℤ) ⧸ L.exponentRelations :=
  QuotientAddGroup.mk (centeredWitnessRow k₀ v)

/-- Centering identifies the bounded witnesses with the integral exponent quotient. -/
theorem centeredWitnessClass_bijective (hL : L.IsLabel z) (k₀ : Fin d → ℤ) :
    Function.Bijective (fun v : repSet L.exponentMatrix k₀ => centeredWitnessClass L k₀ v) := by
  constructor
  · intro x y h
    apply repClass_injective _ hL.det_ne
    rw [repClass, repClass, QuotientAddGroup.eq_iff_sub_mem]
    change (castVec x.1 - ((d : ℚ) + 1) • castVec k₀) -
      (castVec y.1 - ((d : ℚ) + 1) • castVec k₀) ∈ rowLattice L.exponentMatrix
    rw [← cast_centeredWitnessRow, ← cast_centeredWitnessRow, ← cast_sub_row,
      cast_mem_exponentRows]
    exact QuotientAddGroup.eq_iff_sub_mem.mp h
  · intro c
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨v, hv⟩ := repClass_surjective k₀ hL.det_ne
      (QuotientAddGroup.mk ⟨castVec x, mem_intLattice.mpr ⟨x, rfl⟩⟩)
    refine ⟨v, QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
    have h := QuotientAddGroup.eq_iff_sub_mem.mp hv
    change (castVec v.1 - ((d : ℚ) + 1) • castVec k₀) - castVec x ∈
      rowLattice L.exponentMatrix at h
    rwa [← cast_centeredWitnessRow, ← cast_sub_row, cast_mem_exponentRows] at h

/-- The witness representing each exponent-quotient class is unique. -/
noncomputable def centeredWitnessEquiv (hL : L.IsLabel z) (k₀ : Fin d → ℤ) :
    repSet L.exponentMatrix k₀ ≃ ((Fin d → ℤ) ⧸ L.exponentRelations) :=
  Equiv.ofBijective _ (centeredWitnessClass_bijective hL k₀)

/-- The witness equivalence sends a witness to its class. -/
@[simp] theorem centeredWitnessEquiv_apply (hL : L.IsLabel z) (k₀ : Fin d → ℤ)
    (v : repSet L.exponentMatrix k₀) :
    centeredWitnessEquiv hL k₀ v = centeredWitnessClass L k₀ v := rfl

variable {V : Type*} [AddCommGroup V]

/-- Equality of the target and solution lattices induces an isomorphism of their
quotients that fixes the represented ambient values. -/
def valueQuotientCongr {P P' Q Q' : AddSubgroup V} (hP : P = P') (hQ : Q = Q') :
    (P ⧸ Q.comap P.subtype) ≃+ (P' ⧸ Q'.comap P'.subtype) := by
  subst P'
  subst Q'
  exact AddEquiv.refl _

/-- The induced isomorphism of quotients on classes. -/
theorem valueQuotientCongr_apply_mk {P P' Q Q' : AddSubgroup V}
    (hP : P = P') (hQ : Q = Q') (x : P) :
    valueQuotientCongr hP hQ (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (⟨x.1, hP ▸ x.2⟩ : P') := by
  subst P'
  subst Q'
  rfl

namespace Label

variable [Module ℚ V]

/-- The exponent quotient as the quotient of the ambient value lattices,
with the independent anchors and parameter values giving a presentation. -/
noncomputable def valueQuotientEquiv (hL : L.IsLabel z) (ω : LowerPos n → V) (W : Fin d → V)
    (hω : LinearIndependent ℚ ω)
    (hrow : ∀ e, ω e - ω (L.anchor e) = ∑ i, L.row e i • W i) :
    let P := AddSubgroup.closure (Set.range (anchorParamValues z L ω W))
    let Q := (AddSubgroup.closure (Set.range ω)).comap P.subtype
    ((Fin d → ℤ) ⧸ exponentRelations L) ≃+ (P ⧸ Q) :=
  (exists_valueQuotientEquiv hL ω W hω hrow).choose

end Label

end Counting
