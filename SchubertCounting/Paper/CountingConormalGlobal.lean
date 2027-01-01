module

public import SchubertCounting.Paper.CountingConormalAmbientIncidence
public import SchubertCounting.Paper.CountingConormalAmbientSeparated
public import SchubertCounting.Paper.CountingConormalClosedPieces
public import SchubertCounting.Paper.CountingConormalSchemeDimension

/-! # The closed conormal locus and its pivot cover -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties MvPolynomial

noncomputable section

universe u
variable (k : Type u) [Field k] {ι : Type u} [Fintype ι] {n : ℕ}
local notation "Idx" => ConormalChartIndex ι n
local notation "P" => MvPolynomial (ConormalChartIndex ι n) k
local notation "Y" => conormalAmbient k ι n
local notation "W" => ι → Equiv.Perm (Fin n)

private theorem exists_factor_of_affine_tests {T X Z : Scheme.{u}} (g : Z ⟶ X) [Mono g] (f : T ⟶ X)
    (h : ∀ (A : CommRingCat.{u}) (p : Spec A ⟶ T), ∃ t : Spec A ⟶ Z, t ≫ g = p ≫ f) :
    ∃ t : T ⟶ Z, t ≫ g = f := by
  let 𝒰 := T.affineOpenCover
  let C := 𝒰.openCover
  have hl (i : C.I₀) : ∃ t : C.X i ⟶ Z, t ≫ g = C.f i ≫ f := h (𝒰.X i) (C.f i)
  choose t ht using hl
  have hcomp (i j : C.I₀) :
      pullback.fst (C.f i) (C.f j) ≫ t i = pullback.snd (C.f i) (C.f j) ≫ t j := by
    apply (cancel_mono g).mp
    simp only [Category.assoc, ht, pullback.condition_assoc]
  refine ⟨C.glueMorphisms t hcomp, ?_⟩
  apply C.hom_ext
  intro i
  rw [← Category.assoc, C.ι_glueMorphisms, ht]

/-- The affine closed subscheme of a conormal pivot chart. -/
abbrev conormalClosedPivot (w : W) : Scheme.{u} :=
  Spec (CommRingCat.of (P ⧸ conormalChartIdeal k w))

/-- The chart-wise conormal equations as a closed immersion. -/
abbrev conormalClosedPivotι (w : W) : conormalClosedPivot k w ⟶ Spec (CommRingCat.of P) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (conormalChartIdeal k w)))

/-- The closed piece of a pivot chart is a closed immersion. -/
instance conormalClosedPivotι_isClosedImmersion (w : W) :
    IsClosedImmersion (conormalClosedPivotι k w) :=
  IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of P) (conormalChartIdeal k w)

private theorem exists_factor_conormalClosedPivot {A : CommRingCat.{u}} (w : W)
    (p : Spec A ⟶ Spec (CommRingCat.of P))
    (hp : conormalChartIdeal k w ≤ RingHom.ker (Spec.preimage p).hom) :
    ∃ t : Spec A ⟶ conormalClosedPivot k w, t ≫ conormalClosedPivotι k w = p := by
  let f := (Spec.preimage p).hom
  let q := Ideal.Quotient.lift (conormalChartIdeal k w) f (fun x hx => RingHom.mem_ker.mp (hp hx))
  refine ⟨Spec.map (CommRingCat.ofHom q), ?_⟩
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  exact Spec.map_preimage p

private theorem conormalClosedPivot_ideal_le_ker {A : CommRingCat.{u}} (w : W)
    (p : Spec A ⟶ conormalClosedPivot k w) :
    conormalChartIdeal k w ≤ RingHom.ker (Spec.preimage (p ≫ conormalClosedPivotι k w)).hom := by
  intro b hb
  have he : Spec.preimage (p ≫ conormalClosedPivotι k w) =
      CommRingCat.ofHom (Ideal.Quotient.mk (conormalChartIdeal k w)) ≫ Spec.preimage p := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
  apply RingHom.mem_ker.mpr
  rw [he]
  change (Spec.preimage p).hom (Ideal.Quotient.mk _ b) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]

private theorem conormalClosedPivot_overlap (w v : W) :
    ∃ t : pullback (conormalAmbientPivot k w).left
        (conormalClosedPivotι k v ≫ (conormalAmbientPivot k v).left) ⟶ conormalClosedPivot k w,
      t ≫ conormalClosedPivotι k w = pullback.fst _ _ := by
  apply exists_factor_of_affine_tests
  intro A b
  let p : Spec A ⟶ Spec (CommRingCat.of P) := b ≫ pullback.fst
    (conormalAmbientPivot k w).left (conormalClosedPivotι k v ≫ (conormalAmbientPivot k v).left)
  let q : Spec A ⟶ conormalClosedPivot k v := b ≫ pullback.snd
    (conormalAmbientPivot k w).left (conormalClosedPivotι k v ≫ (conormalAmbientPivot k v).left)
  let f := (Spec.preimage p).hom
  let g := (Spec.preimage (q ≫ conormalClosedPivotι k v)).hom
  have hAgree : Spec.map (CommRingCat.ofHom f) ≫ (conormalAmbientPivot k w).left =
      Spec.map (CommRingCat.ofHom g) ≫ (conormalAmbientPivot k v).left := by
    change Spec.map (Spec.preimage p) ≫ _ =
        Spec.map (Spec.preimage (q ≫ conormalClosedPivotι k v)) ≫ _
    rw [Spec.map_preimage, Spec.map_preimage]
    simp only [p, q, Category.assoc, pullback.condition]
  have hEq := conormalAmbientPivot_map_ideal_eq k w v f g hAgree
  have hG := (Ideal.map_eq_bot_iff_le_ker g).mpr (conormalClosedPivot_ideal_le_ker k v q)
  apply exists_factor_conormalClosedPivot k w p
  exact (Ideal.map_eq_bot_iff_le_ker f).mp (hEq.trans hG)

private instance conormalClosedPivot_isClosedPieces :
    ∀ i : (conormalAmbientOpenCover (ι := ι) (n := n) k).I₀,
        IsClosedImmersion (conormalClosedPivotι k i) :=
  fun w => conormalClosedPivotι_isClosedImmersion k w

private instance conormalAmbientOpenCover_finite :
    Finite (conormalAmbientOpenCover (ι := ι) (n := n) k).I₀ :=
  inferInstanceAs (Finite W)

private theorem conormalClosedPivot_comp_quasiCompact (w : W) :
    QuasiCompact (conormalClosedPivotι k w ≫ (conormalAmbientPivot k w).left) := by
  let : CompactSpace (conormalClosedPivot k w) := inferInstanceAs
    (CompactSpace (Spec (CommRingCat.of (P ⧸ conormalChartIdeal k w))))
  let : (conormalAmbient k ι n).IsSeparated := conormalAmbient_isSeparated k
  let : QuasiSeparatedSpace (conormalAmbient k ι n) :=
    quasiSeparatedSpace_of_quasiSeparated (terminal.from (conormalAmbient k ι n))
  exact quasiCompact_of_compactSpace (conormalClosedPivotι k w ≫ (conormalAmbientPivot k w).left)

/-- The ideal cutting out the simultaneous strict-lowering, balancing and
nilpotence equations in the ambient flag and endomorphism product. -/
def conormalSchemeIdeal : (conormalAmbient k ι n).IdealSheafData :=
  closedPiecesIdeal (conormalAmbientOpenCover k) (conormalClosedPivotι k)

/-- The scheme cut out by the conormal equations in the standard-basis realization. -/
abbrev conormalScheme : Scheme.{u} := (conormalSchemeIdeal (ι := ι) (n := n) k).subscheme

/-- The closed immersion into the product of flags and endomorphisms. -/
def conormalSchemeι : conormalScheme (ι := ι) (n := n) k ⟶ Y :=
  (conormalSchemeIdeal (ι := ι) (n := n) k).subschemeι

/-- The closed conormal scheme is a closed subscheme of the ambient scheme. -/
instance conormalSchemeι_isClosedImmersion :
    IsClosedImmersion (conormalSchemeι (ι := ι) (n := n) k) := by
  unfold conormalSchemeι
  infer_instance

/-- The affine pivot piece maps to the closed conormal scheme. -/
def conormalSchemePivot (w : W) : conormalClosedPivot k w ⟶ conormalScheme (ι := ι) (n := n) k :=
  closedPiecesChart (conormalAmbientOpenCover k) (conormalClosedPivotι k) w

/-- The conormal equations restrict to exactly the certified polynomial ideal on every
ambient pivot chart, with its full scheme structure. -/
theorem conormalSchemePivot_isPullback (w : W) :
    IsPullback (conormalClosedPivotι k w) (conormalSchemePivot k w)
      (conormalAmbientPivot k w).left (conormalSchemeι (ι := ι) (n := n) k) :=
  @closedPiecesChart_isPullback _ (conormalAmbientOpenCover k) (conormalAmbientOpenCover_finite k)
    (conormalClosedPivot k) (conormalClosedPivotι k) (conormalClosedPivot_isClosedPieces k)
    (conormalClosedPivot_comp_quasiCompact k) (conormalClosedPivot_overlap k) w

/-- Each affine pivot piece is open in the closed conormal scheme. -/
instance conormalSchemePivot_isOpenImmersion (w : W) :
    IsOpenImmersion (conormalSchemePivot k w) :=
  MorphismProperty.of_isPullback (conormalSchemePivot_isPullback k w) inferInstance

/-- The specified pivot pieces cover the global conormal scheme. -/
theorem exists_mem_conormalSchemePivot (z : conormalScheme (ι := ι) (n := n) k) :
    ∃ w : W, z ∈ Set.range (conormalSchemePivot k w) :=
  @exists_mem_closedPiecesChart _ (conormalAmbientOpenCover k) (conormalAmbientOpenCover_finite k)
    (conormalClosedPivot k) (conormalClosedPivotι k) (conormalClosedPivot_isClosedPieces k)
    (conormalClosedPivot_comp_quasiCompact k) (conormalClosedPivot_overlap k) z

/-- A morphism from an affine coefficient spectrum into an ambient pivot chart
factors through the closed conormal scheme exactly when its represented tuple
satisfies the conormal equations. -/
theorem conormalScheme_point_factors_iff {A : Type u} [CommRing A] [Algebra k A]
    (w : W) (x : Idx → A) :
    (∃ p : Spec (CommRingCat.of A) ⟶ conormalScheme (ι := ι) (n := n) k,
      p ≫ conormalSchemeι (ι := ι) (n := n) k =
        Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) x).toRingHom) ≫
          (conormalAmbientPivot k w).left) ↔
      FrameConormal (conormalChartFrame w x) (conormalChartCovector x) := by
  let f : P →ₐ[k] A := MvPolynomial.aeval x
  let q := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hCoord : f.toRingHom ∘ MvPolynomial.X = x := funext (MvPolynomial.aeval_X x)
  have hTest := conormalChartIdeal_le_ker_iff w f.toRingHom
  rw [hCoord] at hTest
  rw [← hTest]
  constructor
  · rintro ⟨p, hp⟩
    let sq := conormalSchemePivot_isPullback k w
    let t := sq.lift q p hp.symm
    have ht : t ≫ conormalClosedPivotι k w = q := sq.lift_fst q p hp.symm
    have he := conormalClosedPivot_ideal_le_ker k w t
    rwa [ht, Spec.preimage_map] at he
  · intro hx
    obtain ⟨t, ht⟩ := exists_factor_conormalClosedPivot k w q (by rwa [Spec.preimage_map])
    refine ⟨t ≫ conormalSchemePivot k w, ?_⟩
    change (t ≫ conormalSchemePivot k w) ≫ conormalSchemeι (ι := ι) (n := n) k = q ≫ _
    rw [Category.assoc]
    have hι : conormalSchemePivot k w ≫ conormalSchemeι (ι := ι) (n := n) k =
        conormalClosedPivotι k w ≫ (conormalAmbientPivot k w).left :=
      closedPiecesChart_ι (conormalAmbientOpenCover k) (conormalClosedPivotι k) w
    rw [hι, ← Category.assoc, ht]

/-- The closed conormal locus has dimension at most that of the product of the reference flags. -/
theorem conormalScheme_dimension_le [PerfectField k] :
    topologicalKrullDim (conormalScheme (ι := ι) (n := n) k) ≤
      (Fintype.card ι : WithBot ℕ∞) * topologicalKrullDim (FlagScheme k n) :=
  conormal_dimension_of_pivot_cover (conormalSchemePivot k) (exists_mem_conormalSchemePivot k)

/-- Every irreducible component has dimension at most that of the reference flag product. -/
theorem conormalScheme_component_dimension_le [PerfectField k]
    {Z : Set (conormalScheme (ι := ι) (n := n) k)}
    (_hZ : Z ∈ irreducibleComponents (conormalScheme (ι := ι) (n := n) k)) :
    topologicalKrullDim Z ≤
      (Fintype.card ι : WithBot ℕ∞) * topologicalKrullDim (FlagScheme k n) :=
  (topologicalKrullDim_subspace_le _ Z).trans (conormalScheme_dimension_le k)

end

end Counting

