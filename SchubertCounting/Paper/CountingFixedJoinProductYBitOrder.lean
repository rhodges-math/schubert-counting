module

public import SchubertCounting.Paper.CountingFixedJoinProductUniformOrder
public import SchubertCounting.Paper.CountingFixedJoinProductYFull

/-! # Order variation in the second-list step -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E] {ι κ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY bound : ℕ}

local notation "G" => MNSeries (CostGroup κ 0) E

/-- The `hY × hY` block of the output at the base pair, in first-factor row `a` and
first-factor column `c`. -/
def baseOutputSection (O : ProductLaurentTables ι κ E hX hY) (a c : Fin hX) :
    Matrix (Fin hY) (Fin hY) (Laur E) :=
  (O (.base, .base)).submatrix (fun i => (a, i)) (fun j => (c, j))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
private theorem baseOrder_le_section {O : ProductLaurentTables ι κ E hX hY} {d : ℤ}
    (h : ProductHasOrder O d) (eY : Fin hY) (a c : Fin hX) (f : Laur G)
    (hLead : IsUnit (laurCoeffMat (baseOutputSection O a c) (ordZ f))) : d ≤ ordZ f := by
  by_contra hn
  have hlt : ordZ f < d := lt_of_not_ge hn
  have hZero : laurCoeffMat (baseOutputSection O a c) (ordZ f) = 0 := by
    refine Matrix.ext fun i j => ?_
    exact h.coeff_zero_of_lt (.base, .base) (a, i) (c, j) hlt
  have : Nonempty (Fin hY) := ⟨eY⟩
  exact not_isUnit_zero (hZero ▸ hLead)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
private theorem sectionOrder_eq_of_attainment {O : ProductLaurentTables ι κ E hX hY} {d : ℤ}
    (h : ProductHasOrder O d) (eY : Fin hY) (a c : Fin hX) (i j : Fin hY) (f : Laur G)
    (hCoeff : coeffL (O (.base, .base) (a, i) (c, j)) d ≠ 0)
    (hProfile : ScalarOutputProfile f (baseOutputSection O a c)) :
    f ≠ 0 ∧ ordZ f = d := by
  rcases hProfile with ⟨_, hZero⟩ | ⟨hf, hLead, hOrder⟩
  · have hz := congrArg (fun M : Matrix (Fin hY) (Fin hY) (Laur E) => M i j) hZero
    exact (hCoeff (by rw [show O (.base, .base) (a, i) (c, j) = 0 from hz, coeffL_zero])).elim
  · have hVal : baseOutputSection O a c i j ≠ 0 := by
      intro hz
      exact hCoeff (by rw [show O (.base, .base) (a, i) (c, j) = 0 from hz, coeffL_zero])
    have hle := hOrder i j
    rw [ordL_of_ne hVal, WithTop.coe_le_coe] at hle
    exact ⟨hf, (hle.trans (ordZ_le hCoeff)).antisymm (baseOrder_le_section h eY a c f hLead)⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- If each base section preserves zero status and has a bounded order change,
the least order of the product changes by at most the same budget. -/
theorem productHasOrder_bit_of_sectionProfiles
    {O P : ProductLaurentTables ι κ E hX hY} {d d' : ℤ}
    (hO : ProductHasOrder O d) (hP : ProductHasOrder P d') (eY : Fin hY) (b : ℤ)
    (hLocal : ∀ a c : Fin hX, ∃ f g : Laur G,
      ScalarOutputProfile f (baseOutputSection O a c) ∧
      ScalarOutputProfile g (baseOutputSection P a c) ∧
      (g = 0 ↔ f = 0) ∧ (f ≠ 0 → |ordZ g - ordZ f| ≤ b)) :
    |d' - d| ≤ b := by
  apply abs_le.mpr
  constructor
  · obtain ⟨⟨a, i⟩, ⟨c, j⟩, hCoeff⟩ := hP.2
    obtain ⟨f, g, hF, hG, hZero, hDelta⟩ := hLocal a c
    obtain ⟨hg, hd'⟩ := sectionOrder_eq_of_attainment hP eY a c i j g hCoeff hG
    have hf : f ≠ 0 := fun hz => hg (hZero.mpr hz)
    rcases hF with ⟨hn, -⟩ | ⟨_, hLead, -⟩
    · exact (hf hn).elim
    have hd := baseOrder_le_section hO eY a c f hLead
    have hδ := (abs_le.mp (hDelta hf)).1
    omega
  · obtain ⟨⟨a, i⟩, ⟨c, j⟩, hCoeff⟩ := hO.2
    obtain ⟨f, g, hF, hG, hZero, hDelta⟩ := hLocal a c
    obtain ⟨hf, hd⟩ := sectionOrder_eq_of_attainment hO eY a c i j f hCoeff hF
    rcases hG with ⟨hn, -⟩ | ⟨_, hLead, -⟩
    · exact (hf (hZero.mp hn)).elim
    have hd' := baseOrder_le_section hP eY a c g hLead
    have hδ := (abs_le.mp (hDelta hf)).2
    omega

private theorem productYBit_sectionProfiles
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E) (bit : Option κ → Bool)
    (hFull : PreservesFullness (RingHom.id E) (optLetter TY) bound) (hs : 0 < s)
    (hSize : s * hX + 1 ≤ bound)
    (J A : (Matrix (Fin (s * hX) × Fin hY) (Fin (s * hX) × Fin hY) (Laur E))ˣ)
    (hJ : J.val = tensMat (productYCoeffs C TX eX .base) (optLetter TY))
    (hA : A.val = tensMat (productYCoeffs (productYBitCoeffs bit C) TX eX .base) (optLetter TY))
    (hOld : IsUnit (productLaurPencil C TX TY eX eY (.base, .base)))
    (hNew : IsUnit (productLaurPencil (productYBitCoeffs bit C) TX TY eX eY (.base, .base))) :
    ∀ a c : Fin hX, ∃ f g : Laur G,
      ScalarOutputProfile f (baseOutputSection (productLaurOutput C TX TY eX eY u v) a c) ∧
      ScalarOutputProfile g
          (baseOutputSection (productLaurOutput (productYBitCoeffs bit C) TX TY eX eY u v) a c) ∧
      (g = 0 ↔ f = 0) ∧ (f ≠ 0 → |ordZ g - ordZ f| ≤ ((s * hX : ℕ) : ℤ)) := by
  let C₀ := productYCoeffs C TX eX .base
  have hA' : A.val = tensMat (fun i => piScale ((bit i).toNat : ℤ) (C₀ i)) (optLetter TY) :=
    hA.trans (congrArg (fun D => tensMat D (optLetter TY)) (productYCoeffs_bit bit C TX eX .base))
  have hhX : 0 < hX := Nat.zero_lt_of_lt eX.isLt
  have hhY : 0 < hY := Nat.zero_lt_of_lt eY.isLt
  obtain ⟨B, hB⟩ := scalarSection_generic_isUnit TY eY C₀ (hJ ▸ J.isUnit)
  have hSplit : SplitPreservesFullness
      (splitGenericExtend (h := hY) (ι := κ) (Matrix.scalar Unit : E →+* Matrix Unit Unit E))
      (splitGenericTuple (k := E) (h := hY) (ι := κ)) bound :=
    splitPreservesFullness_of_fixed (Matrix.scalar Unit : E →+* Matrix Unit Unit E)
      (optLetter TY) (optLetter TY) rfl (fun _ _ _ => rfl) hFull
  intro a c
  let u₀ : Fin (s * hX) → Laur E := productYEnd (hX := hX) (.base : JoinPoint ι) a u
  let v₀ : Fin (s * hX) → Laur E := productYEnd (hX := hX) (.base : JoinPoint ι) c v
  obtain ⟨B', hB', hZero, hDelta⟩ := intrinsicScalar_bit_bound _ hhY (Nat.mul_pos hs hhX)
    hSplit hSize bit C₀ (replicateRow Unit u₀) (replicateCol Unit v₀) B hB
  have hf := fixedTuple_scalar_profile (optLetter TY) (Equiv.refl (Fin hY))
    rfl hFull hSize C₀ u₀ v₀ B hB J hJ
  have hg := fixedTuple_scalar_profile (optLetter TY) (Equiv.refl (Fin hY))
    rfl hFull hSize (fun i => piScale ((bit i).toNat : ℤ) (C₀ i)) u₀ v₀ B' hB' A hA'
  refine ⟨genericScalarOutput B u₀ v₀, genericScalarOutput B' u₀ v₀, ?_, ?_, hZero, hDelta⟩
  · have he := productYSection_output C TX TY eX eY .base .base u v a c J hJ hOld
    have he' : repeatRow (α := Fin hY) u₀ * (J⁻¹).val * repeatCol (α := Fin hY) v₀ =
        baseOutputSection (productLaurOutput C TX TY eX eY u v) a c := he
    exact he' ▸ hf
  · have he := productYSection_output (productYBitCoeffs bit C) TX TY eX eY .base .base u
      v a c A hA hNew
    have he' : repeatRow (α := Fin hY) u₀ * (A⁻¹).val * repeatCol (α := Fin hY) v₀ =
        baseOutputSection (productLaurOutput (productYBitCoeffs bit C) TX TY eX eY u v) a c := he
    exact he' ▸ hg


omit [Fintype κ] in
private theorem section_zero_iff {f : Laur G} {M : Matrix (Fin hY) (Fin hY) (Laur E)}
    (eY : Fin hY) (h : ScalarOutputProfile f M) : M = 0 ↔ f = 0 := by
  rcases h with ⟨hf, hM⟩ | ⟨hf, hLead, -⟩
  · simp only [hf, hM]
  · have hn : M ≠ 0 := by
      intro hz
      have : Nonempty (Fin hY) := ⟨eY⟩
      have hZero : laurCoeffMat M (ordZ f) = 0 := by
        rw [hz]
        ext i j
        change coeffL ((0 : Matrix (Fin hY) (Fin hY) (Laur E)) i j) (ordZ f) = 0
        rw [Matrix.zero_apply, coeffL_zero]
      exact not_isUnit_zero (hZero ▸ hLead)
    simp only [hn, hf]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ] in
private theorem base_zero_iff_sections (O : ProductLaurentTables ι κ E hX hY) :
    O (.base, .base) = 0 ↔ ∀ a c, baseOutputSection O a c = 0 := by
  constructor
  · intro h a c
    exact Matrix.ext fun i j => congrFun (congrFun h (a, i)) (c, j)
  · intro h
    exact Matrix.ext fun i j => congrFun (congrFun (h i.1 j.1) i.2) j.2

omit [WellFoundedLT κ] in
private theorem productYBaseSection_unit
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY)
    (h : IsUnit (productLaurPencil C TX TY eX eY (.base, .base))) :
    IsUnit (tensMat (productYCoeffs C TX eX .base) (optLetter TY)) := by
  let e := productYSectionIndex (s := s) (hX := hX) (hY := hY) (.base : JoinPoint ι)
      (.base : JoinPoint κ)
  have hp := h.map (Matrix.reindexRingEquiv (Laur E) e.symm)
  change IsUnit ((productLaurPencil C TX TY eX eY (.base, .base)).submatrix e e) at hp
  rw [productYCoeffs_eval] at hp
  exact hp

/-- A passive digit preserves zero status and changes the common order by at
most the size of the base section. -/
theorem productYBit_compare
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E) (bit : Option κ → Bool)
    (hFull : PreservesFullness (RingHom.id E) (optLetter TY) bound) (hs : 0 < s)
    (hSize : s * hX + 1 ≤ bound)
    (hOld : IsUnit (productLaurPencil C TX TY eX eY (.base, .base)))
    (hNew : IsUnit (productLaurPencil (productYBitCoeffs bit C) TX TY eX eY (.base, .base))) :
    (productLaurOutput (productYBitCoeffs bit C) TX TY eX eY u v (.base, .base) = 0 ↔
      productLaurOutput C TX TY eX eY u v (.base, .base) = 0) ∧
    (∀ d d', ProductHasOrder (productLaurOutput C TX TY eX eY u v) d →
      ProductHasOrder (productLaurOutput (productYBitCoeffs bit C) TX TY eX eY u v) d' →
      |d' - d| ≤ ((s * hX : ℕ) : ℤ)) := by
  have hJ := productYBaseSection_unit C TX TY eX eY hOld
  have hA := productYBaseSection_unit (productYBitCoeffs bit C) TX TY eX eY hNew
  have hLoc := productYBit_sectionProfiles C TX TY eX eY u v bit hFull hs hSize
    hJ.unit hA.unit hJ.unit_spec hA.unit_spec hOld hNew
  refine ⟨?_, fun _ _ hO hP => productHasOrder_bit_of_sectionProfiles hO hP eY _ hLoc⟩
  rw [base_zero_iff_sections, base_zero_iff_sections]
  constructor
  · intro h a c
    obtain ⟨_, _, hf, hg, hz, -⟩ := hLoc a c
    exact (section_zero_iff eY hf).mpr (hz.mp ((section_zero_iff eY hg).mp (h a c)))
  · intro h a c
    obtain ⟨_, _, hf, hg, hz, -⟩ := hLoc a c
    exact (section_zero_iff eY hg).mpr (hz.mpr ((section_zero_iff eY hf).mp (h a c)))

end Counting.FixedJoin
