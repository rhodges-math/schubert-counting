module

public import SchubertCounting.Paper.CountingSchubertTransverseFinite
public import SchubertCounting.Paper.CountingSchubertTransverseDualFlag
public import SchubertCounting.GroupActions.Varieties.RationalTangent
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Testing reducedness of proper schemes by dual-number points -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory GroupActions TopologicalSpace

universe u

variable {K : Type u} [Field K]
local notation "D" => DualNumber K
local notation "reducePoint" =>
  Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (TrivSqZeroExt.fstHom K K K)))
local notation "dualBase" => Spec.map (CommRingCat.ofHom (algebraMap K D))

private theorem subsingleton_cotangent_of_unique_dual (X : Scheme.{u})
    [X.Over (Spec (.of K))] (p : Spec (.of K) ⟶ X) (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (h : Subsingleton {a : Spec (.of D) ⟶ X //
      reducePoint ≫ a = p ∧ a ≫ (X ↘ Spec (.of K)) = dualBase}) :
    Subsingleton
      (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X (p (IsLocalRing.closedPoint K))) := by
  let x := p (IsLocalRing.closedPoint K)
  let S := X.presheaf.stalk x
  let g : S →ₐ[K] K := rationalStalkPoint p hp
  let e : Derivation K S (PointAlgebra g) ≃
      {l : S →ₐ[K] D // (TrivSqZeroExt.fstHom K K K).comp l = g} :=
    TauCeti.derivationToTrivSqZeroExtEquivLift K S (PointAlgebra g) (M := PointAlgebra g)
  let r (d : Derivation K S (PointAlgebra g)) : S ⟶ CommRingCat.of D :=
    CommRingCat.ofHom (e d).val.toRingHom
  let l (d : Derivation K S (PointAlgebra g)) : Spec (.of D) ⟶ X :=
    Spec.map (r d) ≫ X.fromSpecStalk x
  have hr (d : Derivation K S (PointAlgebra g)) :
      r d ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom =
        Scheme.stalkClosedPointTo p := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (AlgHom.congr_fun (e d).prop)
  have hbase (d : Derivation K S (PointAlgebra g)) :
      reducePoint ≫ l d = p := by
    dsimp only [l]
    rw [← Spec.map_comp_assoc, hr, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have hover (d : Derivation K S (PointAlgebra g)) : l d ≫ (X ↘ Spec (.of K)) = dualBase := by
    dsimp only [l]
    rw [Category.assoc, X.fromSpecStalk_comp_over (k := K), ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact (e d).val.commutes c
  have hlocal (d : Derivation K S (PointAlgebra g)) : IsLocalHom (r d).hom := by
    constructor
    intro c hc
    have h₁ := hc.map (TrivSqZeroExt.fstHom K K K).toRingHom
    change IsUnit ((r d ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) c) at h₁
    rw [hr] at h₁
    exact isUnit_of_map_unit (Scheme.stalkClosedPointTo p).hom c h₁
  let _ : Subsingleton {a : Spec (.of D) ⟶ X //
    reducePoint ≫ a = p ∧ a ≫ (X ↘ Spec (.of K)) = dualBase} := h
  let dE := rationalTangentEquivDerivation p hp
  have hdual : Subsingleton (tangentSpaceOver K X x) := by
    constructor
    intro d₁ d₂
    apply dE.injective
    apply e.injective
    apply Subtype.ext
    have he : l (dE d₁) = l (dE d₂) :=
      congrArg Subtype.val (Subsingleton.elim
        (⟨l (dE d₁), hbase _, hover _⟩ : {a : Spec (.of D) ⟶ X //
          reducePoint ≫ a = p ∧ a ≫ (X ↘ Spec (.of K)) = dualBase})
        ⟨l (dE d₂), hbase _, hover _⟩)
    let pt (d : Derivation K S (PointAlgebra g)) : Σ y,
        {f : X.presheaf.stalk y ⟶ CommRingCat.of D // IsLocalHom f.hom} :=
      ⟨x, ⟨r d, hlocal d⟩⟩
    have hR : pt (dE d₁) = pt (dE d₂) :=
      (SpecToEquivOfLocalRing X (CommRingCat.of D)).symm.injective he
    have hhom : r (dE d₁) = r (dE d₂) :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hR).2)
    apply AlgHom.toRingHom_injective
    exact CommRingCat.hom_ext_iff.mp hhom
  exact (Module.subsingleton_dual_iff K).mp hdual

/-- A proper scheme over an algebraically closed field is finite and reduced
if every rational point has a unique first-order lift over the base field. -/
theorem proper_finite_reduced_of_unique_dual [IsAlgClosed K] (X : Scheme.{u})
    (f : X ⟶ Spec (.of K)) [IsProper f]
    (h : ∀ p : Spec (.of K) ⟶ X, p ≫ f = 𝟙 _ →
      Subsingleton {a : Spec (.of D) ⟶ X //
        reducePoint ≫ a = p ∧ a ≫ f = dualBase}) : IsFinite f ∧ IsReduced X := by
  let _ : X.Over (Spec (.of K)) := ⟨f⟩
  apply proper_finite_reduced_of_zero_tangent K X f
  intro x hx
  let p := pointOfClosedPoint f x hx
  have hp : p ≫ f = 𝟙 _ := pointOfClosedPoint_comp f x hx
  have he : p (IsLocalRing.closedPoint K) = x := pointOfClosedPoint_apply f x hx _
  have hc := subsingleton_cotangent_of_unique_dual X p hp (h p hp)
  rw [he] at hc
  let _ : Subsingleton (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X x) := hc
  infer_instance

end Counting
