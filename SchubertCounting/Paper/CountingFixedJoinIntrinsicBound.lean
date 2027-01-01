module

public import SchubertCounting.Paper.CountingFixedJoinSplitBorder

/-! # The intrinsic one-digit scalar order bound after ordinary splitting -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix MvPolynomial SkewFields

section Transfer

variable {D k J ι : Type*} [DivisionRing D] [Field k]
  [Fintype J] [DecidableEq J] [Nonempty J] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  {h bound : ℕ}

/-- The normalized split order comparison, including singular pencils. -/
theorem detOrder_splitLaurentPencil_eq (ρ : D →+* Matrix J J k)
    (Y : Option ι → Matrix (Fin h) (Fin h) k) (hh : 0 < h)
    (hFull : SplitPreservesFullness ρ Y bound) {m : Type*} [Fintype m] [DecidableEq m]
    (hm : Fintype.card m ≤ bound) (C : Option ι → Matrix m m (Laur D)) :
    detOrder (splitLaurentPencil ρ Y C) =
      scaleDetOrder (h * Fintype.card J) (detOrder (letterPencilLaur C)) := by
  by_cases hC : IsUnit (letterPencilLaur C)
  · obtain ⟨d, hd⟩ := exists_isOrdDet hC
    rw [detOrder_splitLaurentPencil_index ρ Y hFull hm C hd, detOrder_eq_finite hd]
    change ((h * (Fintype.card J * d) : ℤ) : WithTop ℤ) =
      (((h * Fintype.card J : ℕ) : ℤ) * d : ℤ)
    simp [Nat.cast_mul, mul_assoc]
  · rw [detOrder_eq_top_iff.mpr (splitLaurentPencil_singular_index ρ Y hh C hC),
      detOrder_eq_top_iff.mpr hC]
    rfl

private theorem scaleDetOrder_top_iff (r : ℕ) (d : WithTop ℤ) :
    scaleDetOrder r d = ⊤ ↔ d = ⊤ := by
  cases d using WithTop.recTopCoe with
  | top => rfl
  | coe a =>
    change (((r : ℤ) * a : ℤ) : WithTop ℤ) = ⊤ ↔ (a : WithTop ℤ) = ⊤
    exact iff_of_false WithTop.coe_ne_top WithTop.coe_ne_top

/-- The determinant order on a one-element index is the order of its entry. -/
theorem detOrder_unitIndex (A : Matrix Unit Unit (Laur D)) :
    detOrder A = ordL (A () ()) := by
  let e : Fin 1 ≃ Unit := Equiv.ofUnique _ _
  have he : A.submatrix e e = CostChange.scalarMat (A () ()) := by
    refine Matrix.ext fun i j => ?_
    change A (e i) (e j) = A () ()
    cases e i
    cases e j
    rfl
  rw [← detOrder_submatrix_equiv _ e, he]
  by_cases hA : A () () = 0
  · rw [hA]
    have hz : CostChange.scalarMat (0 : Laur D) = 0 := Matrix.ext fun _ _ => rfl
    rw [hz, detOrder_eq_top_iff.mpr not_isUnit_zero]
    simp [ordL]
  · rw [detOrder_eq_finite (CostChange.isOrdDet_scalarMat hA), ordL_of_ne hA]

end Transfer

section Bound

variable {D : Type} {k J ι : Type*} [DivisionRing D] [Field k]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {h s bound : ℕ}

local notation "slot" => (splitGenericSlot (h := h))
local notation "Y" => (splitGenericTuple (k := k) (h := h) (ι := ι))
local notation "G" => MNSeries (CostGroup ι 0) D
local notation "inc" => (mapL (MNSeries.C : D →+* G))
local notation "vG" => (HahnSeries.addVal ℤ k)

/-- Scaling any subset of affine coefficients by the uniformizer keeps the defining
pencil full, preserves the zero status of its scalar output, and changes the nonzero
output order by at most the number of states. -/
theorem intrinsicScalar_bit_bound (ρ : D →+* Matrix J J k) (hh : 0 < h) (hs : 0 < s)
    (hFull : SplitPreservesFullness (splitGenericExtend (h := h) (ι := ι) ρ) Y bound)
    (hsize : s + 1 ≤ bound) (b : Option ι → Bool)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur D))
    (U : Matrix Unit (Fin s) (Laur D)) (V : Matrix (Fin s) Unit (Laur D))
    (A : (Matrix (Fin s) (Fin s) (Laur G))ˣ) (hA : A.val = letterPencilLaur C) :
    let C' := fun i => piScale ((b i).toNat : ℤ) (C i)
    let f := (U.map inc * (A⁻¹).val * V.map inc : Matrix Unit Unit (Laur G)) () ()
    ∃ A' : (Matrix (Fin s) (Fin s) (Laur G))ˣ, A'.val = letterPencilLaur C' ∧
      let f' := (U.map inc * (A'⁻¹).val * V.map inc : Matrix Unit Unit (Laur G)) () ()
      (f' = 0 ↔ f = 0) ∧ (f ≠ 0 → |ordZ f' - ordZ f| ≤ (s : ℤ)) := by
  let C' := fun i => piScale ((b i).toNat : ℤ) (C i)
  let ρ' := splitGenericExtend (h := h) (ι := ι) ρ
  let copies := h * Fintype.card J
  have hCopies : 0 < copies := Nat.mul_pos hh Fintype.card_pos
  have hsz : Fintype.card (Fin s) ≤ bound := by simp; omega
  let C₀ := splitGenericCoeffs (h := h) ρ C
  have hC₁ : splitGenericCoeffs (h := h) ρ C' = ordinaryBitCoeffs b C₀ :=
    splitGenericCoeffs_bit ρ b C
  let M₀ := ordinaryAffine C₀ slot
  let M₁ := ordinaryAffine (ordinaryBitCoeffs b C₀) slot
  have hSQ := ordinaryAffine_det_bit C₀ slot Prod.fst (fun _ _ _ => rfl) b
  change M₁.det.support = M₀.det.support ∧ _ at hSQ
  have hOldOrd := detOrder_splitLaurentPencil_eq ρ' Y hh hFull hsz C
  have hNewOrd := detOrder_splitLaurentPencil_eq ρ' Y hh hFull hsz C'
  have hM₀ : gaussFun vG M₀.det = scaleDetOrder copies (detOrder (letterPencilLaur C)) :=
    (gaussOrder_ordinarySplit (h := h) ρ C).trans hOldOrd
  have hM₁ : gaussFun vG M₁.det = scaleDetOrder copies (detOrder (letterPencilLaur C')) := by
    have h := (gaussOrder_ordinarySplit (h := h) ρ C').trans hNewOrd
    rwa [hC₁] at h
  obtain ⟨d₀, hd₀⟩ := exists_isOrdDet A.isUnit
  have hA' : IsUnit (letterPencilLaur C') := by
    by_contra hn
    have hMZero : gaussFun vG M₁.det = ⊤ := by
      rw [hM₁, scaleDetOrder_top_iff, detOrder_eq_top_iff]
      exact hn
    have hSupport : M₁.det = 0 ↔ M₀.det = 0 := by
      rw [← support_eq_empty, ← support_eq_empty, hSQ.1]
    have hOldZero : gaussFun vG M₀.det = ⊤ :=
      gaussFun_eq_top_iff.mpr (hSupport.mp (gaussFun_eq_top_iff.mp hMZero))
    rw [hM₀, scaleDetOrder_top_iff, ← hA, detOrder_eq_top_iff] at hOldZero
    exact hOldZero A.isUnit
  obtain ⟨A', hA'⟩ := hA'
  obtain ⟨d₁, hd₁⟩ := exists_isOrdDet A'.isUnit
  refine ⟨A', hA', ?_⟩
  let F₀ : Matrix Unit Unit (Laur G) := U.map inc * (A⁻¹).val * V.map inc
  let F₁ : Matrix Unit Unit (Laur G) := U.map inc * (A'⁻¹).val * V.map inc
  let V' := splitBorderEnd (h := h) ρ V
  let U' := splitBorderEnd (h := h) ρ U
  let R₀ := fromBlocks M₀ (V'.map MvPolynomial.C) (U'.map MvPolynomial.C) 0
  let R₁ := fromBlocks M₁ (V'.map MvPolynomial.C) (U'.map MvPolynomial.C) 0
  have hm : Fintype.card ((Fin s × J) × Fin h) = s * copies := by
    simp only [copies, Fintype.card_prod, Fintype.card_fin]
    ac_rfl
  have hn : Fintype.card ((Unit × J) × Fin h) = copies := by
    simp [copies, Nat.mul_comm]
  have hle : Fintype.card ((Unit × J) × Fin h) ≤ Fintype.card ((Fin s × J) × Fin h) := by
    rw [hm, hn]
    exact Nat.le_mul_of_pos_left copies hs
  have hR := ordinaryAffine_border_bit C₀ slot Prod.fst (fun _ _ _ => rfl) b V' U' hle
  change R₁.det.support = R₀.det.support ∧ _ at hR
  have hbsize : Fintype.card (Fin s ⊕ Unit) ≤ bound := by simpa using hsize
  have hB₀ : gaussFun vG R₀.det = scaleDetOrder copies ((d₀ : WithTop ℤ) + ordL (F₀ () ())) := by
    rw [show gaussFun vG R₀.det = detOrder (splitLaurentPencil ρ' Y (borderPencil C V U 0)) from
        gaussOrder_ordinarySplitBorder ρ C V U,
      detOrder_splitLaurentPencil_eq ρ' Y hh hFull hbsize,
      letterPencilLaur_border, ← hA, Matrix.map_zero _ (map_zero _), detOrder_inverse_border A hd₀]
    rw [detOrder_unitIndex]
  have hB₁ : gaussFun vG R₁.det = scaleDetOrder copies ((d₁ : WithTop ℤ) + ordL (F₁ () ())) := by
    have h := gaussOrder_ordinarySplitBorder (h := h) ρ C' V U
    rw [hC₁] at h
    change gaussFun vG R₁.det = _ at h
    rw [h, detOrder_splitLaurentPencil_eq ρ' Y hh hFull hbsize,
      letterPencilLaur_border, ← hA', Matrix.map_zero _ (map_zero _),
          detOrder_inverse_border A' hd₁]
    rw [detOrder_unitIndex]
  have hz' (d : ℤ) (f : Laur G) : scaleDetOrder copies ((d : WithTop ℤ) + ordL f) = ⊤ ↔ f = 0 := by
    rw [scaleDetOrder_top_iff]
    by_cases hf : f = 0
    · simp [hf, ordL]
    · rw [ordL_of_ne hf, ← WithTop.coe_add]
      simp [hf]
  have hZero : F₁ () () = 0 ↔ F₀ () () = 0 := by
    rw [← hz' d₁, ← hz' d₀, ← hB₁, ← hB₀, gaussFun_eq_top_iff, gaussFun_eq_top_iff,
      ← support_eq_empty, ← support_eq_empty, hR.1]
  refine ⟨hZero, fun hf => ?_⟩
  change F₀ () () ≠ 0 at hf
  have hf' : F₁ () () ≠ 0 := fun hz => hf (hZero.mp hz)
  have hM₀' : gaussFun vG M₀.det = ((copies * d₀ : ℤ) : WithTop ℤ) := by
    rw [hM₀, ← hA, detOrder_eq_finite hd₀]
    rfl
  have hM₁' : gaussFun vG M₁.det = ((copies * d₁ : ℤ) : WithTop ℤ) := by
    rw [hM₁, ← hA', detOrder_eq_finite hd₁]
    rfl
  rw [ordL_of_ne hf, ← WithTop.coe_add] at hB₀
  rw [ordL_of_ne hf', ← WithTop.coe_add] at hB₁
  have hB₀' : gaussFun vG R₀.det = ((copies * (d₀ + ordZ (F₀ () ())) : ℤ) : WithTop ℤ) := hB₀
  have hB₁' : gaussFun vG R₁.det = ((copies * (d₁ + ordZ (F₁ () ())) : ℤ) : WithTop ℤ) := hB₁
  have hsq := hSQ.2
  have hbr := hR.2
  rw [hM₀', hM₁', hm, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe] at hsq
  rw [hB₀', hB₁', ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe] at hbr
  have hb : ((Fintype.card ((Fin s × J) × Fin h) - Fintype.card ((Unit × J) × Fin h) : ℕ) : ℤ) ≤
      (s : ℤ) * copies := by
    exact_mod_cast (Nat.sub_le _ _).trans_eq hm
  exact normalizedScalar_bit_bound s copies hCopies hsq.1 (by simpa using hsq.2) hbr.1
    (hbr.2.trans (add_le_add le_rfl hb))

end Bound

end Counting.FixedJoin
