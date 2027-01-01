module

public import SchubertCounting.Paper.CountingOrderInterpPencil
public import SchubertCounting.Paper.CountingLetterRankTwoGroup
public import SchubertCounting.SkewFields.FreeExtensionScaleEquiv

/-! # The sample is a constant rescaling of the old pencil -/

@[expose] public section

namespace Counting

open Matrix SkewFields

variable {k K ι κ : Type*} [Field k] [Field K] [Algebra k K]
  [LinearOrder ι] [WellFoundedLT ι] [LinearOrder κ] [WellFoundedLT κ]

local notation "D" => TwoGroupField k ι κ
local notation "E" => TwoGroupField K ι κ
local notation "φ" => (TwoGroupField.extend (algebraMap k K) : D →+* E)

/-- A constant ground-field element commutes with the entire Laurent division ring. -/
theorem sampleLaurConst_central (l : K) (a : Laur E) :
    Commute (MNSeries.C (TwoGroupField.const l) : Laur E) a := by
  apply laur_ext
  intro j
  rw [coeffL_C_mul, coeffL_mul_C]
  exact (TwoGroupField.const_central l (coeffL a j)).eq

/-- The sample `l` raised to the signed digit `d - 1`, as a unit. -/
def sampleScaleUnit (l : K) (h : l ≠ 0) (d : Fin 3) : Kˣ :=
  Units.mk0 (l ^ ((d.val : ℤ) - 1)) (zpow_ne_zero _ h)

/-- The letter rescaling determined by the auxiliary constant sample and the signed digits. -/
noncomputable def sampleGroupRescale (l : K) (h : l ≠ 0) (d : ι ⊕ κ → Fin 3) :
    E ≃+* E :=
  TwoGroupField.rescale (fun i => sampleScaleUnit l h (d (.inl i)))
    (fun j => sampleScaleUnit l h (d (.inr j)))

/-- Each letter is scaled by the sample raised to the corresponding signed digit. -/
theorem sampleGroupRescale_letter (l : K) (h : l ≠ 0) (d : ι ⊕ κ → Fin 3) (t : ι ⊕ κ) :
    sampleGroupRescale l h d (TwoGroupField.letter t : E) =
      TwoGroupField.const (l ^ (((d t).val : ℤ) - 1)) * TwoGroupField.letter t := by
  cases t with
  | inl i => exact TwoGroupField.rescale_firstLetter _ _ i
  | inr j => exact TwoGroupField.rescale_secondLetter _ _ j

/-- Include each old affine term with its corresponding free letter. -/
noncomputable def sampleGroupTerms {s : ℕ} (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur k)) :
    Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur D)
  | none => (C none).map (mapL TwoGroupField.const)
  | some t => fun i j => mapL TwoGroupField.const (C (some t) i j) *
      MNSeries.C (TwoGroupField.letter t)

variable [Fintype ι] [Fintype κ]

/-- The uncleared sample pencil is the old evaluated pencil with its letters rescaled. -/
theorem sampleDigitPencilAt_sample {s : ℕ}
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur k))
    (d : ι ⊕ κ → Fin 3) (l : K) (h : l ≠ 0) :
    sampleDigitPencilAt (sampleGroupTerms C) d (mapL φ)
      (MNSeries.C (TwoGroupField.const l)) =
      (twoGroupPencilLaur C).map (mapL ((sampleGroupRescale l h d).toRingHom.comp φ)) := by
  let ρ := sampleGroupRescale l h d
  let α : Laur D →+* Laur E := mapL φ
  let β : Laur D →+* Laur E := mapL (ρ.toRingHom.comp φ)
  let c : Laur k →+* Laur D := mapL TwoGroupField.const
  let X : ι ⊕ κ → Laur D := fun t => MNSeries.C (TwoGroupField.letter t)
  let Y : ι ⊕ κ → Laur E := fun t => MNSeries.C (TwoGroupField.letter t)
  let L : K →+* Laur E := (MNSeries.C : E →+* Laur E).comp TwoGroupField.const
  have hConst (a : Laur k) : α (c a) = β (c a) := by
    apply laur_ext
    intro j
    simp only [α, c, β, coeffL_mapL, RingHom.comp_apply, TwoGroupField.extend_const]
    exact (TwoGroupField.rescale_const _ _ _).symm
  have hα (t : ι ⊕ κ) : α (X t) = Y t := by
    simp only [α, X, Y, mapL_C, TwoGroupField.extend_letter]
  have hβ (t : ι ⊕ κ) : β (X t) = L (l ^ (((d t).val : ℤ) - 1)) * Y t := by
    simp only [β, X, L, Y, mapL_C, RingHom.comp_apply, TwoGroupField.extend_letter]
    change MNSeries.C (sampleGroupRescale l h d (TwoGroupField.letter t : E)) = _
    rw [sampleGroupRescale_letter, map_mul]
  refine Matrix.ext fun i j => ?_
  change α (c (C none i j)) + (∑ t, α (c (C (some t) i j) * X t) *
      (L l) ^ (((d t).val : ℤ) - 1)) =
    β (c (C none i j) + ∑ t, c (C (some t) i j) * X t)
  simp only [map_add, map_sum, map_mul, hConst, hα, hβ]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← map_zpow₀ L, mul_assoc]
  exact congrArg (β (c (C (some t) i j)) * ·)
    (sampleLaurConst_central (l ^ (((d t).val : ℤ) - 1)) (Y t)).eq.symm

end Counting
