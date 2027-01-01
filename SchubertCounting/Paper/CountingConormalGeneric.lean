module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import SchubertCounting.Paper.CountingConormalFrameBound
public import SchubertCounting.Paper.CountingConormalFrameEquations
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.Valuation.IsTrivialOn

/-! # Generic invertible frames admit only the zero conormal tuple -/

@[expose] public section

namespace Counting

open scoped Matrix

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [PerfectField K]
variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Idx" => ι × Fin n × Fin n

private theorem generated_conormal_trdeg_le (G ξ : ι → Mat L) (hG : ∀ a, IsUnit (G a))
    (hC : FrameConormal G ξ) :
    (Algebra.trdeg K (IntermediateField.adjoin K
      (Set.range (fun p : Idx => G p.1 p.2.1 p.2.2) ∪
        Set.range (fun p : Idx => ξ p.1 p.2.1 p.2.2)))).toNat ≤ Fintype.card ι * n * n := by
  let x (q : Idx) := G q.1 q.2.1 q.2.2
  let y (q : Idx) := ξ q.1 q.2.1 q.2.2
  let F := IntermediateField.adjoin K (Set.range x ∪ Set.range y)
  let xF (q : Idx) : F := ⟨x q, IntermediateField.subset_adjoin K _ (Or.inl ⟨q, rfl⟩)⟩
  let yF (q : Idx) : F := ⟨y q, IntermediateField.subset_adjoin K _ (Or.inr ⟨q, rfl⟩)⟩
  let G' (a : ι) : Mat F := fun i j => xF (a, i, j)
  let ξ' (a : ι) : Mat F := fun i j => yF (a, i, j)
  have hGF (a : ι) : IsUnit (G' a) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    apply ((Matrix.isUnit_iff_isUnit_det _).mp (hG a)).ne_zero
    have hdet := RingHom.map_det F.val.toRingHom (G' a)
    exact hdet.symm.trans (by rw [hzero, map_zero])
  have hCF : FrameConormal G' ξ' :=
    (frameConormal_map_iff F.val.toRingHom F.val.injective G' ξ').mp hC
  have hgenF : IntermediateField.adjoin K (Set.range xF ∪ Set.range yF) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  obtain ⟨he, hs, hw⟩ := (frameConormal_iff G' ξ' hGF).mp hCF
  exact conormal_frames_trdeg_le G' ξ' hGF he hs hw hgenF

private theorem transcendental_scaled_constant (c : L) (hc : c ≠ 0) :
    Transcendental L (RatFunc.X * algebraMap L (RatFunc L) c) := by
  intro halg
  have h' := halg.mul (isAlgebraic_algebraMap (R := L) (A := RatFunc L) c⁻¹)
  have hmul : (RatFunc.X * algebraMap L (RatFunc L) c) *
      algebraMap L (RatFunc L) c⁻¹ = RatFunc.X := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, mul_one]
  exact RatFunc.transcendental_X (hmul ▸ h')

omit [PerfectField K] in
private theorem card_le_trdeg_of_independent {F : Type*} [Field F] [Algebra K F]
    [FinTrdeg K F] {J : Type*} [Fintype J] {x : J → F} (h : AlgebraicIndependent K x) :
    Fintype.card J ≤ (Algebra.trdeg K F).toNat := by
  simpa only [Cardinal.toNat_lift, Cardinal.mk_toNat_eq_card] using
    Cardinal.toNat_le_toNat h.lift_cardinalMk_le_trdeg
      (Cardinal.lift_lt_aleph0.mpr (trdeg_lt_aleph0 K F))

/-- An algebraically independent tuple of frames admits only the zero conormal tuple.
A nonzero tuple can be scaled by an indeterminate, raising the transcendence degree of
its coordinate field past the conormal dimension bound. -/
theorem generic_frame_conormal_eq_zero (G ξ : ι → Mat L) (hG : ∀ a, IsUnit (G a))
    (hgen : AlgebraicIndependent K (fun p : Idx => G p.1 p.2.1 p.2.2))
    (hC : FrameConormal G ξ) : ξ = 0 := by
  classical
  by_contra hne
  obtain ⟨p, hp⟩ : ∃ p : Idx, ξ p.1 p.2.1 p.2.2 ≠ 0 := by
    by_contra! h
    apply hne
    funext a
    ext i j
    exact h (a, i, j)
  let T := RatFunc L
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : L →+* T := algebraMap L T
  let Gt (a : ι) := f.mapMatrix (G a)
  let ξt (a : ι) := (RatFunc.X : T) • f.mapMatrix (ξ a)
  have hGt (a : ι) : IsUnit (Gt a) := (hG a).map f.mapMatrix
  have hCt : FrameConormal Gt ξt := ((frameConormal_map_iff f f.injective G ξ).mpr hC).smul _
  let x (q : Idx) := Gt q.1 q.2.1 q.2.2
  let y (q : Idx) := ξt q.1 q.2.1 q.2.2
  let F := IntermediateField.adjoin K (Set.range x ∪ Set.range y)
  have hupper : (Algebra.trdeg K F).toNat ≤ Fintype.card ι * n * n :=
    generated_conormal_trdeg_le Gt ξt hGt hCt
  let xF (q : Idx) : F := ⟨x q, IntermediateField.subset_adjoin K _ (Or.inl ⟨q, rfl⟩)⟩
  let yF : F := ⟨y p, IntermediateField.subset_adjoin K _ (Or.inr ⟨p, rfl⟩)⟩
  let : Algebra.EssFiniteType K F := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite ((Set.finite_range x).union (Set.finite_range y)))
  have hsingle : AlgebraicIndependent L (fun _ : Unit => y p) :=
    (algebraicIndependent_singleton_iff ()).mpr (transcendental_scaled_constant _ hp)
  have hind : AlgebraicIndependent K (Sum.elim (fun _ : Unit => yF) xF) := by
    apply AlgebraicIndependent.of_comp F.val
    have heq : F.val ∘ Sum.elim (fun _ : Unit => yF) xF =
        Sum.elim (fun _ : Unit => y p) (f ∘ fun q : Idx => G q.1 q.2.1 q.2.2) := by
      funext q
      cases q <;> rfl
    rw [heq]
    exact hgen.sumElim_comp hsingle
  have hlower := card_le_trdeg_of_independent hind
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, mul_assoc]
    at hlower hupper
  omega

end Counting
