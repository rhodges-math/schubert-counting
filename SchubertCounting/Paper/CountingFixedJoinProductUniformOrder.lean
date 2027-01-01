module

public import SchubertCounting.Paper.CountingFixedJoinProductIntegralModel
public import SchubertCounting.Paper.CountingFixedJoinProductXOrder

/-! # The common least Laurent order at the fixed product points -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E] {ι κ : Type} {s hX hY : ℕ}

/-- The tables have common order when all entries are integral after normalization
and the base point attains that order. -/
def ProductHasOrder (O : ProductLaurentTables ι κ E hX hY) (a : ℤ) : Prop :=
  (∀ p, IsIntMat (piScale (-a) (O p))) ∧
    ∃ i j, coeffL (O (.base, .base) i j) a ≠ 0

/-- No output table entry has a coefficient below the common order. -/
theorem ProductHasOrder.coeff_zero_of_lt {O : ProductLaurentTables ι κ E hX hY} {a : ℤ}
    (h : ProductHasOrder O a) (p : JoinPoint ι × JoinPoint κ)
    (i j : ProductJoinIndex hX hY p) {b : ℤ} (hb : b < a) :
    coeffL (O p i j) b = 0 := by
  have he := h.1 p i j (b - a) (by omega)
  change coeffL (piPow (-a) * O p i j) (b - a) = 0 at he
  rwa [coeffL_piPow_mul, show b - a - (-a) = b by omega] at he

/-- The least attained coefficient order is unique. -/
theorem ProductHasOrder.unique {O : ProductLaurentTables ι κ E hX hY} {a b : ℤ}
    (h₁ : ProductHasOrder O a) (h₂ : ProductHasOrder O b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · obtain ⟨i, j, hi⟩ := h₁.2
    exact (hi (h₂.coeff_zero_of_lt (.base, .base) i j hab)).elim
  · exact hab
  · obtain ⟨i, j, hi⟩ := h₂.2
    exact (hi (h₁.coeff_zero_of_lt (.base, .base) i j hba)).elim

section Scaling

variable {D : Type} [DivisionRing D] [Algebra E D] {α : Type*} [Fintype α] [DecidableEq α]

private theorem activeOutput_rowScale (a : ℤ) (u v : Fin s → Laur E)
    (A : Matrix (Fin s × α) (Fin s × α) (Laur D)) :
    repeatRow (mapL (algebraMap E D) ∘ fun i => piPow a * u i) * A *
        repeatCol (mapL (algebraMap E D) ∘ v) =
      piScale a (repeatRow (mapL (algebraMap E D) ∘ u) * A *
          repeatCol (mapL (algebraMap E D) ∘ v)) := by
  have he : repeatRow (α := α) (mapL (algebraMap E D) ∘ fun i => piPow a * u i) =
      piScale a (repeatRow (mapL (algebraMap E D) ∘ u)) := by
    refine Matrix.ext fun i j => ?_
    simp only [repeatRow, Function.comp_apply, piScale, Matrix.of_apply, map_mul, mapL_piPow,
        mul_ite, mul_zero]
  rw [he, piScale_mul_endpoint, piScale_mul_endpoint]

omit [Algebra E D] [Fintype α] [DecidableEq α] in
private theorem isIntMat_piScale_neg_of_order {p q : Type*} (a : ℤ) (M : Matrix p q (Laur D))
    (h : ∀ i j, (a : WithTop ℤ) ≤ ordL (M i j)) : IsIntMat (piScale (-a) M) := by
  intro i j
  change IsIntL (piPow (-a) * M i j)
  by_cases hz : M i j = 0
  · rw [hz, mul_zero]
    exact isIntL_zero
  · have hp : (piPow (-a) : Laur D) ≠ 0 := piPow_ne_zero' _
    have hij := h i j
    rw [ordL_of_ne hz, WithTop.coe_le_coe] at hij
    apply (isIntL_iff_ordZ (mul_ne_zero hp hz)).mpr
    rw [(ordZ_mul hp hz).1, ordZ_piPow]
    omega

end Scaling

section Uniformity

variable {D S : Type} [DivisionRing D] [Field S] [Algebra E D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {h bound fixed active : ℕ}

/-- The nonzero generic active scalar order is the common least output order
at the fixed product points. -/
theorem productHasOrder_of_genericScalar
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (ψ : E →+* S)
    (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : κ → D) (hh : 0 < h)
    (hPassive : PreservesFullness ψ (optLetter fun l => ρ (Y l)) bound)
    (hPassSize : 2 * hX * s + 1 ≤ bound)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E)
    (hActive : PreservesFullness (RingHom.id D)
        (fun l => (optLetter TX l).map (algebraMap E D)) active)
    (hActiveSize : s + 1 ≤ active)
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) fixed)
    (hFixedSize : 2 * hX * s + 1 ≤ fixed)
    (J : (Matrix (Fin s) (Fin s) (Laur (MNSeries (CostGroup ι 0) D)))ˣ)
    (hJ : J.val = letterPencilLaur (activeXCoeffs C Y))
    (hg : genericScalarOutput J (mapL (algebraMap E D) ∘ u) (mapL (algebraMap E D) ∘ v) ≠ 0) :
    ProductHasOrder (productLaurOutput C TX TY eX eY u v)
      (ordZ (genericScalarOutput J (mapL (algebraMap E D) ∘ u) (mapL (algebraMap E D) ∘ v))) := by
  let uD := mapL (algebraMap E D) ∘ u
  let vD := mapL (algebraMap E D) ∘ v
  let f := genericScalarOutput J uD vD
  let a := ordZ f
  let O := productLaurOutput C TX TY eX eY u v
  have hActiveUnit (x : JoinPoint ι) :=
    activeJoin_isUnit_of_generic TX eX x hActive (by omega : s ≤ active) (activeXCoeffs C Y)
        (hJ ▸ J.isUnit)
  let A := fun x => (hActiveUnit x).unit
  let Q : ∀ x : JoinPoint ι, Matrix (x.Index hX) (x.Index hX) (Laur D) :=
    fun x => repeatRow uD * ((A x)⁻¹).val * repeatCol vD
  have hProf (x : JoinPoint ι) : ScalarOutputProfile f (Q x) :=
    fixedTuple_scalar_profile (joinPointTuple TX eX x) (x.finIndex hX) (joinPointTuple_none TX eX x)
      (joinPointTuple_map_preservesFullness TX eX x hActive) hActiveSize (activeXCoeffs C Y)
      uD vD J hJ (A x) (hActiveUnit x).unit_spec
  have hLead (x : JoinPoint ι) : IsUnit (laurCoeffMat (Q x) a) ∧ ∀ i j, (a : WithTop ℤ) ≤
      ordL (Q x i j) := by
    rcases hProf x with ⟨hz, -⟩ | ⟨_, hi, ho⟩
    · exact (hg hz).elim
    · exact ⟨hi, ho⟩
  have hSize (x : JoinPoint ι) : Fintype.card (Fin s × x.Index hX) ≤ 2 * hX * s := by
    have hc : Fintype.card (x.Index hX) = x.size hX :=
      (Fintype.card_congr (x.finIndex hX).symm).trans (Fintype.card_fin _)
    have hb : x.size hX ≤ 2 * hX := by cases x <;> simp only [JoinPoint.size] <;> omega
    simp only [Fintype.card_prod, Fintype.card_fin, hc]
    exact (Nat.mul_le_mul_left s hb).trans_eq (Nat.mul_comm _ _)
  have hShift (d : ℤ) (p : JoinPoint ι × JoinPoint κ) :
      IsIntMat (piScale d (Q p.1)) ↔ IsIntMat (piScale d (O p)) := by
    have he := productOutput_integral_iff ρ ψ hφ Y hh hPassive C TX TY eX eY p.1 p.2
      (fun i => piPow d * u i) v hFixed (by have := hSize p.1; omega) (by have := hSize p.1; omega)
      (A p.1) (hActiveUnit p.1).unit_spec
    rw [activeOutput_rowScale, productLaurOutput_rowScale] at he
    exact he
  have hInt (p : JoinPoint ι × JoinPoint κ) : IsIntMat (piScale (-a) (O p)) :=
    (hShift (-a) p).mp (isIntMat_piScale_neg_of_order a (Q p.1) (hLead p.1).2)
  refine ⟨hInt, ?_⟩
  by_contra hn
  push Not at hn
  have hShifted : IsIntMat (piScale (-(a + 1)) (O (.base, .base))) := by
    intro i j d hd
    change coeffL (piPow (-(a + 1)) * O (.base, .base) i j) d = 0
    rw [coeffL_piPow_mul]
    by_cases h : d - (-(a + 1)) = a
    · rw [h]
      exact hn i j
    · have hz := hInt (.base, .base) i j (d + 1) (by omega)
      change coeffL (piPow (-a) * O (.base, .base) i j) (d + 1) = 0 at hz
      rw [coeffL_piPow_mul, show d + 1 - (-a) = d - (-(a + 1)) by omega] at hz
      exact hz
  have hBad := (hShift (-(a + 1)) (.base, .base)).mpr hShifted
  have hZero : laurCoeffMat (Q .base) a = 0 := by
    refine Matrix.ext fun i j => ?_
    have hz := hBad i j (-1) (by omega)
    change coeffL (piPow (-(a + 1)) * Q .base i j) (-1) = 0 at hz
    rw [coeffL_piPow_mul, show -1 - (-(a + 1)) = a by omega] at hz
    exact hz
  have : Nonempty ((JoinPoint.base : JoinPoint ι).Index hX) := ⟨eX⟩
  exact not_isUnit_zero (hZero ▸ (hLead .base).1)

end Uniformity

end Counting.FixedJoin
