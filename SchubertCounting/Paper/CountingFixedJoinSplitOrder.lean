module

public import SchubertCounting.Paper.CountingFixedJoinSchurOrder
public import SchubertCounting.Paper.CountingDetOrderRegular
public import SchubertCounting.Paper.CountingFixedJoinLaurentModel

/-! # Laurent determinant order at an ordinary split tensor point -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

section Reindex

variable {D m : Type*} [DivisionRing D] [Fintype m] [DecidableEq m]

private theorem isOrdDet_of_finite {A : Matrix m m (Laur D)} {d : ℤ}
    (h : detOrder A = (d : WithTop ℤ)) : IsOrdDet A d := by
  have hu : IsUnit A := by
    by_contra hn
    rw [detOrder_eq_top_iff.mpr hn] at h
    exact WithTop.top_ne_coe h
  obtain ⟨e, he⟩ := exists_isOrdDet hu
  rw [detOrder_eq_finite he, WithTop.coe_eq_coe] at h
  exact h ▸ he

private theorem isOrdDet_rankKronR {A : Matrix m m (Laur D)} {d : ℤ}
    (hA : IsOrdDet A d) (h : ℕ) : IsOrdDet (rankKronR (h := h) A) (h * d) := by
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let e' := Equiv.prodCongr e (Equiv.refl (Fin h))
  have h' : IsOrdDet ((rankKronR (h := h) A).submatrix e' e') (h * d) :=
    (hA.submatrix e).kronId
  apply isOrdDet_of_finite
  rw [← detOrder_submatrix_equiv _ e', detOrder_eq_finite h']

end Reindex

section Split

variable {D K J ι : Type*} [DivisionRing D] [Field K] [Fintype J] [DecidableEq J]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {h bound : ℕ}

/-- Split a ground-coefficient matrix on each state pair. -/
def splitCoeffs (ρ : D →+* Matrix J J K) {m n : Type*} (A : Matrix m n D) :
    Matrix (m × J) (n × J) K :=
  flatMat (A.map ρ)

/-- Apply a central tuple to coefficient-wise split Laurent matrices. -/
noncomputable def splitLaurentPencil (ρ : D →+* Matrix J J K)
    (Y : Option ι → Matrix (Fin h) (Fin h) K) {m : Type*}
    (C : Option ι → Matrix m m (Laur D)) :
    Matrix ((m × J) × Fin h) ((m × J) × Fin h) (Laur K) :=
  letterTensorLaur (RingHom.id K) (fun i => laurRegularFlat ρ (C i)) Y

/-- The split tuple preserves fullness in the original state bound. -/
def SplitPreservesFullness (ρ : D →+* Matrix J J K)
    (Y : Option ι → Matrix (Fin h) (Fin h) K) (bound : ℕ) : Prop :=
  ∀ {s : ℕ}, s ≤ bound → ∀ C : Option ι → Matrix (Fin s) (Fin s) D,
    IsUnit (evalDivisionPencil MNSeries.C C magnusLetter) →
      IsUnit (divisionPencilTensor (RingHom.id K) (fun i => splitCoeffs ρ (C i)) Y)

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] in
private theorem redMat_laurRegularFlat (ρ : D →+* Matrix J J K) {m : Type*}
    (A : Matrix m m (Laur D)) :
    redMat (laurRegularFlat ρ A) = splitCoeffs ρ (redMat A) :=
  Matrix.ext fun i j => coeff_laurRegularFlat ρ A i j 0

omit [LinearOrder ι] [WellFoundedLT ι] in
private theorem splitLaurentPencil_change (ρ : D →+* Matrix J J K)
    (Y : Option ι → Matrix (Fin h) (Fin h) K) {m : Type*} [Fintype m] [DecidableEq m]
    (C : Option ι → Matrix m m (Laur D)) (P Q : Matrix m m (Laur D)) :
    splitLaurentPencil ρ Y (fun i => P * C i * Q) =
      rankKronR ((laurRegularFlat ρ P).map (mapL (RingHom.id K))) *
        splitLaurentPencil ρ Y C *
        rankKronR ((laurRegularFlat ρ Q).map (mapL (RingHom.id K))) := by
  unfold splitLaurentPencil letterTensorLaur
  simp only [laurRegularFlat_mul]
  have hC (f : Option ι) (p q : Fin h) (x : Laur K) :
      Commute ((Y f).map MNSeries.C p q) (mapL (RingHom.id K) x) := by
    change MNSeries.C (Y f p q) * mapL (RingHom.id K) x =
      mapL (RingHom.id K) x * MNSeries.C (Y f p q)
    apply laur_ext
    intro j
    rw [coeffL_C_mul, coeffL_mul_C, mul_comm]
  exact divisionPencilTensor_change _ _ _ hC _ _

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] in
private theorem isOrdDet_splitCopies [Nonempty J] (ρ : D →+* Matrix J J K) {m : Type*}
    [Fintype m] [DecidableEq m] {A : Matrix m m (Laur D)} {d : ℤ}
    (hA : IsOrdDet A d) :
    IsOrdDet (rankKronR (h := h) ((laurRegularFlat ρ A).map (mapL (RingHom.id K))))
      (h * (Fintype.card J * d)) := by
  apply isOrdDet_rankKronR _ h
  apply IsOrdDet.mapL
  apply isOrdDet_of_finite
  rw [detOrder_laurRegularFlat, detOrder_eq_finite hA]
  rfl

/-- After a fullness-preserving split evaluation, the determinant order is the intrinsic
order times the active copy size and the degree of the coefficient representation. -/
theorem detOrder_splitLaurentPencil [Nonempty J] (ρ : D →+* Matrix J J K)
    (Y : Option ι → Matrix (Fin h) (Fin h) K)
    (hFull : SplitPreservesFullness ρ Y bound) {s : ℕ} (hs : s ≤ bound)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur D)) {d : ℤ}
    (hd : IsOrdDet (letterPencilLaur C) d) :
    IsOrdDet (splitLaurentPencil ρ Y C) (h * (Fintype.card J * d)) := by
  obtain ⟨P, Q, hP, hQ, hInt, hRed⟩ := letterPencilLaur_normalize C hd.isUnit
  obtain ⟨p, hp⟩ := exists_isOrdDet hP
  obtain ⟨q, hq⟩ := exists_isOrdDet hQ
  let C' := fun i => P * C i * Q
  have hOldRed : IsUnit (redMat (letterPencilLaur C')) := by
    rw [redMat_letterPencilLaur C' hInt]
    exact hRed
  have hSum : p + d + q = 0 := by
    have hg := ((hp.mapL (φ := MNSeries.C)).mul hd).mul (hq.mapL (φ := MNSeries.C))
    rw [← letterPencilLaur_change] at hg
    exact isOrdDet_unique hg
        (isIntUnit_of_isUnit_redMat (isIntMat_letterPencilLaur C' hInt) hOldRed).isOrdDet
  have hNewInt : IsIntMat (splitLaurentPencil ρ Y C') := by
    exact isIntMat_letterTensorLaur _ _ _ fun i => laurRegularFlat_isIntMat ρ (hInt i)
  have hNewRed : IsUnit (redMat (splitLaurentPencil ρ Y C')) := by
    unfold splitLaurentPencil
    rw [redMat_letterTensorLaur _ _ _ (fun i => laurRegularFlat_isIntMat ρ (hInt i))]
    simp only [redMat_laurRegularFlat]
    exact hFull hs _ hRed
  have hNorm := (isIntUnit_of_isUnit_redMat hNewInt hNewRed).isOrdDet
  change IsOrdDet (splitLaurentPencil ρ Y (fun i => P * C i * Q)) 0 at hNorm
  rw [splitLaurentPencil_change] at hNorm
  have hp' := isOrdDet_splitCopies (h := h) ρ hp
  have hq' := isOrdDet_splitCopies (h := h) ρ hq
  have hu := isUnit_of_mul_mul hp'.isUnit hq'.isUnit hNorm.isUnit
  obtain ⟨a, ha⟩ := exists_isOrdDet hu
  have hh : (h : ℤ) * (Fintype.card J * p) + a + h * (Fintype.card J * q) = 0 :=
    isOrdDet_unique ((hp'.mul ha).mul hq') hNorm
  have hh' : (h : ℤ) * (Fintype.card J * p) + h * (Fintype.card J * d) +
        h * (Fintype.card J * q) = 0 := by
    calc
      _ = (h : ℤ) * (Fintype.card J * (p + d + q)) := by ring
      _ = 0 := by rw [hSum, mul_zero, mul_zero]
  have he : a = (h : ℤ) * (Fintype.card J * d) := by omega
  exact he ▸ ha

end Split

section Singular

variable {D K J ι : Type*} [DivisionRing D] [Field K] [Fintype J] [DecidableEq J]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {h s : ℕ}

private theorem exists_shrinking_block (C : Option ι → Matrix (Fin s) (Fin s) (Laur D))
    (h : ¬ IsUnit (letterPencilLaur C)) :
    ∃ (P T : Matrix (Fin s) (Fin s) (Laur D)) (I O : Finset (Fin s)),
      IsUnit P ∧ IsUnit T ∧ O.card < I.card ∧
      ∀ f i j, i ∉ O → j ∈ I → (P * C f * T : Matrix (Fin s) (Fin s) (Laur D)) i j = 0 := by
  have hN : rightNullity (letterPencilLaur C) ≠ 0 :=
    fun hz => h ((isUnit_iff_rightNullity_eq_zero _).mpr hz)
  obtain ⟨V, hV⟩ := (letterNullity_outer (0 : ι → ℤ) C).1
  change (rightNullity (letterPencilLaur C) : ℤ) =
    (Module.finrank (Laur D)ᵐᵒᵖ V : ℤ) -
      Module.finrank (Laur D)ᵐᵒᵖ (divisionPencilImage C V) at hV
  obtain ⟨T, I, hT, hI, hl, -⟩ := exists_adapted V
  obtain ⟨S, O, hS, hO, -, hR⟩ := exists_adapted (divisionPencilImage C V)
  obtain ⟨S, rfl⟩ := hS
  let P := (S⁻¹).val
  have hPS : P * S.val = 1 := S.inv_mul
  have hDim : (rightNullity (letterPencilLaur C) : ℤ) = (I.card : ℤ) - O.card := by
    exact hV.trans (congrArg₂ (fun a b : ℤ => a - b)
      (congrArg (fun a : ℕ => (a : ℤ)) hI.symm)
      (congrArg (fun a : ℕ => (a : ℤ)) hO.symm))
  refine ⟨P, T, I, O, (S⁻¹).isUnit, hT, by omega, ?_⟩
  intro f i j hi hj
  have hMem : C f *ᵥ (fun r => T r j) ∈ divisionPencilImage C V :=
    Submodule.mem_iSup_of_mem f ⟨(fun r => T r j), hl j hj, rfl⟩
  obtain ⟨v, hv, he⟩ := hR _ hMem
  calc
    _ = ((P * (C f * T) : Matrix (Fin s) (Fin s) (Laur D)) i j) := by rw [Matrix.mul_assoc]
    _ = (P *ᵥ (C f *ᵥ fun r => T r j)) i := rfl
    _ = (P *ᵥ (S.val *ᵥ v)) i := by rw [he]
    _ = 0 := by rw [Matrix.mulVec_mulVec, hPS, Matrix.one_mulVec, hv i hi]

private theorem det_zero_of_shrinking_block {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix m m R) (I O : Finset m) (hc : O.card < I.card)
    (h : ∀ i j, i ∉ O → j ∈ I → A i j = 0) : A.det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have hj : ∃ j ∈ I, τ j ∉ O := by
    by_contra hh
    push Not at hh
    exact (not_le_of_gt hc) (Finset.card_le_card_of_injOn τ hh τ.injective.injOn)
  obtain ⟨j, hjI, hjO⟩ := hj
  have hz : (∏ t : m, A (τ t) t) = 0 :=
    Finset.prod_eq_zero (f := fun t => A (τ t) t) (Finset.mem_univ j) (h (τ j) j hjO hjI)
  rw [hz, smul_zero]

/-- The coefficient defect remains a dimension loss after both taking the split
representation and adjoining the active copies. -/
theorem splitLaurentPencil_singular [Nonempty J] (ρ : D →+* Matrix J J K)
    (Y : Option ι → Matrix (Fin h) (Fin h) K) (hh : 0 < h)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur D))
    (hC : ¬ IsUnit (letterPencilLaur C)) : ¬ IsUnit (splitLaurentPencil ρ Y C) := by
  obtain ⟨P, T, I, O, hP, hT, hIO, h0⟩ := exists_shrinking_block C hC
  obtain ⟨p, hp⟩ := exists_isOrdDet hP
  obtain ⟨t, ht⟩ := exists_isOrdDet hT
  let C' := fun i => P * C i * T
  let Z := splitLaurentPencil ρ Y C'
  intro hFull
  have hUnit : IsUnit Z := by
    unfold Z C'
    rw [splitLaurentPencil_change]
    exact ((isOrdDet_splitCopies ρ hp).isUnit.mul hFull).mul (isOrdDet_splitCopies ρ ht).isUnit
  let I' := (I ×ˢ (Finset.univ : Finset J)) ×ˢ (Finset.univ : Finset (Fin h))
  let O' := (O ×ˢ (Finset.univ : Finset J)) ×ˢ (Finset.univ : Finset (Fin h))
  have hCard : O'.card < I'.card := by
    simp only [I', O', Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hIO Fintype.card_pos) hh
  have hZero (i j : (Fin s × J) × Fin h) (hi : i ∉ O') (hj : j ∈ I') : Z i j = 0 := by
    have hi' : i.1.1 ∉ O := by simpa [O'] using hi
    have hj' : j.1.1 ∈ I := by simpa [I'] using hj
    change ∑ f, mapL (RingHom.id K) (laurRegularFlat ρ (C' f) i.1 j.1) *
      MNSeries.C (Y f i.2 j.2) = 0
    refine Finset.sum_eq_zero fun f _ => ?_
    have hz : laurRegularFlat ρ (C' f) i.1 j.1 = 0 := by
      apply laur_ext
      intro a
      rw [coeff_laurRegularFlat]
      change ρ (coeffL ((P * C f * T : Matrix (Fin s) (Fin s) (Laur D)) i.1.1 j.1.1)
          a) i.1.2 j.1.2 =
        coeffL (0 : Laur K) a
      rw [h0 f _ _ hi' hj', coeffL_zero, map_zero, Matrix.zero_apply, coeffL_zero]
    rw [hz, map_zero, zero_mul]
  have hDet : (laurToHahn.mapMatrix Z).det = 0 :=
    det_zero_of_shrinking_block _ I' O' hCard
      (fun i j hi hj => by rw [RingHom.mapMatrix_apply, Matrix.map_apply,
          hZero i j hi hj, map_zero])
  have hu := (hUnit.map (laurToHahn (k := K)).mapMatrix).map Matrix.detMonoidHom
  change IsUnit ((laurToHahn.mapMatrix Z).det) at hu
  rw [hDet] at hu
  exact not_isUnit_zero hu

end Singular

end Counting.FixedJoin
