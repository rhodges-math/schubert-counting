module

public import SchubertCounting.Paper.CountingResidueLaurentFiber

/-! # Counting lifts in the fibers of reduction -/

@[expose] public section

namespace Counting

open IsLocalRing RingTheory.Sequence TensorProduct

variable (R : Type*) [CommRing R] [IsLocalRing R]
variable {B : Type*} [CommRing B] [Algebra R B]

/-- The special-fiber ideal lies in the kernel of an integral point followed by the residue map. -/
theorem specialFiberIdeal_le_residue_ker (f : B →ₐ[R] R) :
    specialFiberIdeal R B ≤ RingHom.ker ((residue R).comp f.toRingHom) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  change residue R (f (algebraMap R B r)) = 0
  rw [f.commutes, Algebra.algebraMap_self, RingHom.id_apply, residue_eq_zero_iff]
  exact hr

/-- The special-fiber prime associated to the reduction of an integral point. -/
noncomputable def integralPointReduction (f : B →ₐ[R] R) :
    PrimeSpectrum (B ⧸ specialFiberIdeal R B) :=
  let g := (residue R).comp f.toRingHom
  let _ : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  ⟨specialFiberPrime R (RingHom.ker g),
    specialFiberPrime_isPrime R _ (specialFiberIdeal_le_residue_ker R f)⟩

/-- The reduction of an integral point, pulled back to `B`, is the kernel of the point followed by
the residue map. -/
theorem integralPointReduction_comap (f : B →ₐ[R] R) :
    (integralPointReduction R f).asIdeal.comap (Ideal.Quotient.mk (specialFiberIdeal R B)) =
      RingHom.ker ((residue R).comp f.toRingHom) := by
  change (Ideal.map _ _).comap (Ideal.Quotient.mk (specialFiberIdeal R B)) = _
  rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    sup_eq_left.mpr (specialFiberIdeal_le_residue_ker R f)]

/-- Integral points partition by their residue prime. -/
noncomputable def integralPointsEquivResidueFibers :
    (B →ₐ[R] R) ≃
      Σ q : PrimeSpectrum (B ⧸ specialFiberIdeal R B),
        ResiduePoints R (q.asIdeal.comap (Ideal.Quotient.mk (specialFiberIdeal R B))) := by
  refine (Equiv.sigmaFiberEquiv (integralPointReduction R)).symm.trans
    (Equiv.sigmaCongrRight fun q => Equiv.subtypeEquivRight fun f => ?_)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [h] using (integralPointReduction_comap R f).symm
  · apply PrimeSpectrum.ext
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk (specialFiberIdeal R B))
      Ideal.Quotient.mk_surjective
    rw [integralPointReduction_comap, h]

/-- Points of a finite special fiber of a finite type algebra are quasi-finite points
of the morphism to the local base. -/
theorem quasiFiniteAt_of_finite_special [Algebra.FiniteType R B]
    (p : Ideal B) [p.IsPrime] (hp : specialFiberIdeal R B ≤ p)
    (hFinite :
      let J := specialFiberIdeal R B
      let _ : Algebra (ResidueField R) (B ⧸ J) :=
        Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
      Module.Finite (ResidueField R) (B ⧸ J)) :
    Algebra.QuasiFiniteAt R p := by
  let J := specialFiberIdeal R B
  let Q := B ⧸ J
  let κ := ResidueField R
  let _ : Algebra κ Q := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let _ : Module.Finite κ Q := hFinite
  let _ : IsArtinianRing Q := IsArtinianRing.of_finite κ Q
  let m : PrimeSpectrum R := ⟨maximalIdeal R, inferInstance⟩
  let P : PrimeSpectrum B := ⟨p, inferInstance⟩
  let φ := Ideal.Quotient.mk J
  have hIff (q : PrimeSpectrum B) :
      q.comap (algebraMap R B) = m ↔ J ≤ q.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    constructor
    · intro e
      exact le_of_eq (congrArg PrimeSpectrum.asIdeal e).symm
    · intro h
      exact PrimeSpectrum.ext ((maximalIdeal.isMaximal R).eq_of_le
        (q.comap (algebraMap R B)).isPrime.ne_top h).symm
  have hRange : Set.range (PrimeSpectrum.comap φ) =
      PrimeSpectrum.comap (algebraMap R B) ⁻¹' {m} := by
    rw [range_comap_of_surjective Q φ Ideal.Quotient.mk_surjective]
    ext q
    change q ∈ PrimeSpectrum.zeroLocus (RingHom.ker φ : Set B) ↔ q.comap (algebraMap R B) = m
    rw [show RingHom.ker φ = J from Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus]
    exact (hIff q).symm
  let e := (PrimeSpectrum.isClosedEmbedding_comap_of_surjective Q φ
    Ideal.Quotient.mk_surjective).isEmbedding.toHomeomorph
  have hUnder : P.comap (algebraMap R B) = m := (hIff P).mpr hp
  let _ : DiscreteTopology
    (PrimeSpectrum.comap (algebraMap R B) ⁻¹' {P.comap (algebraMap R B)}) := by
    rw [hUnder, ← hRange]
    exact e.discreteTopology
  exact Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber P (isOpen_discrete _)

private theorem specialFiberLengthAt_comap (q : PrimeSpectrum (B ⧸ specialFiberIdeal R B))
    (hp : specialFiberIdeal R B ≤ q.asIdeal.comap (Ideal.Quotient.mk (specialFiberIdeal R B))) :
    let κ := R ⧸ maximalIdeal R
    let J := specialFiberIdeal R B
    let _ : Algebra κ (B ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    specialFiberLengthAt R (q.asIdeal.comap (Ideal.Quotient.mk J)) hp =
      Module.finrank κ (Localization.AtPrime q.asIdeal) := by
  let κ := R ⧸ maximalIdeal R
  let J := specialFiberIdeal R B
  let Q := B ⧸ J
  let _ : Algebra κ Q := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let p := q.asIdeal.comap (Ideal.Quotient.mk J)
  let q' : PrimeSpectrum Q := ⟨specialFiberPrime R p, specialFiberPrime_isPrime R p hp⟩
  have he : q' = q := PrimeSpectrum.ext
    (Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective q.asIdeal)
  let _ : q'.asIdeal.IsPrime := q'.isPrime
  change Module.finrank κ (Localization.AtPrime q'.asIdeal) = _
  exact congrArg (fun y : PrimeSpectrum Q => Module.finrank κ (Localization.AtPrime y.asIdeal)) he

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring

/-- For a regular system with finite special fiber, if the corresponding generic
local algebras are reduced then the number of integral points is the special fiber's length. -/
theorem regular_residue_card {A : Type*} [CommRing A] [Algebra O A]
    [Algebra.FinitePresentation O A] [Module.Flat O A] (f : List A)
    (hReg : IsWeaklyRegular (A ⧸ specialFiberIdeal O A)
      (f.map (Ideal.Quotient.mk (specialFiberIdeal O A))))
    (hRed : ∀ q : PrimeSpectrum ((A ⧸ Ideal.ofList f) ⧸ specialFiberIdeal O (A ⧸ Ideal.ofList f)),
      IsReduced (K ⊗[O] Localization.AtPrime
        (q.asIdeal.comap (Ideal.Quotient.mk (specialFiberIdeal O (A ⧸ Ideal.ofList f))))))
    (hFinite :
      let B := A ⧸ Ideal.ofList f
      let J := specialFiberIdeal O B
      let _ : Algebra (ResidueField O) (B ⧸ J) :=
        Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
      Module.Finite (ResidueField O) (B ⧸ J)) :
    let B := A ⧸ Ideal.ofList f
    let J := specialFiberIdeal O B
    let _ : Algebra (ResidueField O) (B ⧸ J) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    Nat.card (B →ₐ[O] O) = Module.finrank (ResidueField O) (B ⧸ J) := by
  classical
  let B := A ⧸ Ideal.ofList f
  let J := specialFiberIdeal O B
  let Q := B ⧸ J
  let κ := ResidueField O
  let _ : Algebra κ Q := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let _ : Module.Finite κ Q := hFinite
  let _ : IsArtinianRing Q := IsArtinianRing.of_finite κ Q
  let _ : Fintype (PrimeSpectrum Q) := Fintype.ofFinite _
  let p (q : PrimeSpectrum Q) := q.asIdeal.comap (Ideal.Quotient.mk J)
  have hp (q : PrimeSpectrum Q) : J ≤ p q := by
    intro b hb
    change (Ideal.Quotient.mk J) b ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
    exact q.asIdeal.zero_mem
  let _ (q : PrimeSpectrum Q) : Algebra.QuasiFiniteAt O (p q) :=
    quasiFiniteAt_of_finite_special O _ (hp q) hFinite
  have hLocal (q : PrimeSpectrum Q) : RegularResidueEquations v f (p q) :=
    specialFiberRegular_localizes O ((p q).comap (Ideal.Quotient.mk (Ideal.ofList f))) f hReg
  let _ (q : PrimeSpectrum Q) : Finite (ResiduePoints O (p q)) :=
    (residue_lift_at_regular_zero v f (p q) (hp q) (hLocal q)).1
  change Nat.card (B →ₐ[O] O) = Module.finrank κ Q
  calc
    Nat.card (B →ₐ[O] O) = ∑ q : PrimeSpectrum Q, Nat.card (ResiduePoints O (p q)) := by
      rw [Nat.card_congr (integralPointsEquivResidueFibers O), Nat.card_sigma]
    _ = ∑ q : PrimeSpectrum Q, Module.finrank κ (Localization.AtPrime q.asIdeal) := by
      apply Finset.sum_congr rfl
      intro q _
      let _ : IsReduced (K ⊗[O] Localization.AtPrime (p q)) := hRed q
      exact (residue_lift_regular_card v f (p q) (hp q) (hLocal q)).trans
        (specialFiberLengthAt_comap O q (hp q))
    _ = Module.finrank κ Q := finiteSchemeLength_eq_finrank κ Q

end Counting
