module

public import SchubertCounting.SkewFields.Constants

/-!
# Series with coefficients in a subring

For a ring `R` with a subring `S`, the series of `R((G))` all of whose coefficients lie in `S`
form a subring `Counting.serSub S`, isomorphic to `S((G))` (`Counting.serEquiv`). A ring
homomorphism `φ : S → T` acts on them coefficientwise (`Counting.serHom`).

The inverse of a nonzero series of `serSub S` lies in `serSub S` as soon as the inverse of its
first coefficient lies in `S` (`Counting.inv_mem_serSub`). Indeed the inverse is the geometric
series in the normalized series, times the inverse of the first term, so it uses only
sums and products of the coefficients and that one inverse. This is the step of the common domain
with parameters in which, after removing each leading term, the geometric inversion uses only sums
and products and the inverse of the retained coefficient, and the corresponding step of the proof
of evaluation at generic matrices.
-/

@[expose] public section

namespace Counting

open SkewFields

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

section Ring

variable {R : Type*} [Ring R] (S : Subring R)

/-- The series over `R` all of whose coefficients lie in the subring `S`. -/
noncomputable def serSub : Subring (MNSeries G R) :=
  (MNSeries.mapCoeffHom S.subtype).range

variable {S}

/-- Membership in `serSub S` is coefficientwise. -/
theorem mem_serSub_iff {f : MNSeries G R} : f ∈ serSub S ↔ ∀ g, f.coeff g ∈ S := by
  constructor
  · rintro ⟨f', rfl⟩ g
    exact (f'.coeff g).2
  · intro h
    exact ⟨⟨fun g => ⟨f.coeff g, h g⟩, f.isPWO_support.mono fun g hg h0 => hg (Subtype.ext h0)⟩,
      MNSeries.ext rfl⟩

/-- Monomials with coefficient in `S` lie in `serSub S`. -/
theorem single_mem_serSub (g : G) {c : R} (hc : c ∈ S) : MNSeries.single g c ∈ serSub S :=
  mem_serSub_iff.mpr fun a => by
    rw [MNSeries.coeff_single]
    split_ifs
    exacts [hc, S.zero_mem]

/-- Constants in `S` lie in `serSub S`. -/
theorem C_mem_serSub {c : R} (hc : c ∈ S) : MNSeries.C c ∈ serSub (G := G) S :=
  single_mem_serSub 1 hc

variable (S)

/-- Series over `S` embed coefficientwise. -/
theorem mapCoeffHom_subtype_injective :
    Function.Injective (MNSeries.mapCoeffHom (G := G) S.subtype) := fun _ _ h =>
  MNSeries.ext (funext fun g => Subtype.ext (congrArg (fun x => MNSeries.coeff x g) h))

/-- `S((G))` is the subring `serSub S` of `R((G))`. -/
noncomputable def serEquiv : MNSeries G S ≃+* serSub (G := G) S :=
  RingEquiv.ofBijective (MNSeries.mapCoeffHom S.subtype).rangeRestrict
    ⟨fun _ _ h => mapCoeffHom_subtype_injective S (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

/-- The coefficients under `serEquiv`. -/
theorem serEquiv_coeff (f : MNSeries G S) (g : G) :
    ((serEquiv S f : serSub S) : MNSeries G R).coeff g = f.coeff g := rfl

/-- The coefficients under `serEquiv.symm`. -/
theorem serEquiv_symm_coeff (x : serSub (G := G) S) (g : G) :
    (((serEquiv S).symm x).coeff g : R) = (x : MNSeries G R).coeff g := by
  have h := congrArg (fun y : serSub (G := G) S => (y : MNSeries G R).coeff g)
    ((serEquiv S).apply_symm_apply x)
  exact h

variable {T : Type*} [Ring T]

/-- A ring homomorphism `φ : S → T` applied to the coefficients of the series of `serSub S`. -/
noncomputable def serHom (φ : S →+* T) : serSub (G := G) S →+* MNSeries G T :=
  (MNSeries.mapCoeffHom φ).comp (serEquiv S).symm.toRingHom

/-- The coefficients under `serHom`. -/
theorem coeff_serHom (φ : S →+* T) (x : serSub (G := G) S) (g : G) :
    (serHom S φ x).coeff g = φ ⟨(x : MNSeries G R).coeff g, mem_serSub_iff.mp x.2 g⟩ := by
  change φ (((serEquiv S).symm x).coeff g) = _
  congr 1
  exact Subtype.ext (serEquiv_symm_coeff S x g)

end Ring

section DivisionRing

variable {R : Type*} [DivisionRing R] {S : Subring R}

/-- **Inverses in `serSub S`.** A nonzero series with coefficients in `S` whose first coefficient
has its inverse in `S` has its inverse in `serSub S`. -/
theorem inv_mem_serSub {f : MNSeries G R} (hf : f ∈ serSub S) (h0 : f ≠ 0)
    (hc : (f.coeff f.order)⁻¹ ∈ S) : f⁻¹ ∈ serSub S := by
  set s : MNSeries G R := MNSeries.single f.order⁻¹ (f.coeff f.order)⁻¹ with hs
  have hsS : s ∈ serSub S := single_mem_serSub _ hc
  have hnS : s * f ∈ serSub S := mul_mem hsS hf
  set n' : MNSeries G S := (serEquiv S).symm ⟨s * f, hnS⟩
  have hpos : (1 - n').IsPositive := by
    intro x hx
    refine MNSeries.isPositive_one_sub_normalize h0 x ?_
    intro h1
    apply hx
    apply Subtype.ext
    have e1 := congrArg (fun y : serSub (G := G) S => (y : MNSeries G R).coeff x)
      (map_sub (serEquiv S) 1 n')
    simp only [map_one, RingEquiv.apply_symm_apply, n'] at e1
    rw [serEquiv_coeff] at e1
    rw [e1]
    exact h1
  have hgeom := MNSeries.geom_mul_one_sub hpos
  rw [sub_sub_cancel] at hgeom
  have hu := congrArg (fun y => ((serEquiv S y : serSub S) : MNSeries G R)) hgeom
  simp only [map_mul, map_one, Subring.coe_mul, Subring.coe_one, n',
    RingEquiv.apply_symm_apply] at hu
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg (fun y => MNSeries.coeff y f.order⁻¹) h
    simp only [hs, MNSeries.coeff_single_same, MNSeries.coeff_zero] at this
    exact inv_ne_zero (MNSeries.order_mem_support h0) this
  have hinv : f⁻¹ = (serEquiv S (MNSeries.geom (1 - n') hpos) : MNSeries G R) * s := by
    rw [eq_inv_of_mul_eq_one_left hu, mul_inv_rev, inv_mul_cancel_right₀ hs0]
  rw [hinv]
  exact mul_mem (serEquiv S _).2 hsS

end DivisionRing

end Counting
