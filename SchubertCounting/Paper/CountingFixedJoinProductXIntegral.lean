module

public import SchubertCounting.Paper.CountingFixedJoinWitnessCyclicRight
public import SchubertCounting.Paper.CountingFixedJoinWitnessCyclicLeft
public import SchubertCounting.Paper.CountingFixedJoinProductWitnessReindex
public import SchubertCounting.Paper.CountingFixedJoinProductXFull
public import SchubertCounting.Paper.CountingFixedJoinProductXOrder

/-! # Exact integral factors for the first-list product congruence -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S ι κ : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h bound fixed : ℕ}

omit [WellFoundedLT ι] in
/-- Specialize the two families of minimum-order minor solves and assemble them
as the integral factors of the first-list scalar congruence. -/
theorem productX_integralFactors
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (ψ : E →+* S)
    (hφ : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : κ → D) (hh : 0 < h)
    (hPassive : PreservesFullness ψ (optLetter fun l => ρ (Y l)) bound)
    (hPassiveSize : 7 * hX * s + 1 ≤ bound)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ)
    (u v : Fin s → Laur E) (bit : Option ι → Bool) (b : ℕ)
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) fixed)
    (hFixedSize : 4 * hX * s ≤ fixed)
    (Jc : (Matrix (Fin s × Fin hX) (Fin s × Fin hX) (Laur D))ˣ)
    (Ac : (Matrix (Fin s × x.Index hX) (Fin s × x.Index hX) (Laur D))ˣ)
    (hJc : Jc.val = tensMat (activeXCoeffs C Y) (optLetter TX))
    (hAc : Ac.val = tensMat (activeXCoeffs (productXBitCoeffs bit C) Y) (joinPointTuple TX eX x))
    (hRight : ∀ a : x.Index hX, columnOrderDominates
      (rightSlice eX ((Jc⁻¹).val * repeatCol (mapL (algebraMap E D) ∘ v)))
      ((piScale b ((Ac⁻¹).val * repeatCol (mapL (algebraMap E D) ∘ v))).submatrix
          (fun i => (i, a)) id))
    (hLeft : ∀ a : x.Index hX, rowOrderDominates
      (leftSlice eX (repeatRow (mapL (algebraMap E D) ∘ u) * (Jc⁻¹).val))
      ((piScale b (repeatRow (mapL (algebraMap E D) ∘ u) * (Ac⁻¹).val)).submatrix id
          (fun i => (i, a))))
    (J : (Matrix (Fin (s * y.size hY) × Fin hX) (Fin (s * y.size hY) × Fin hX) (Laur E))ˣ)
    (A : (Matrix (Fin (s * y.size hY) × x.Index hX) (Fin (s * y.size hY) × x.Index hX) (Laur E))ˣ)
    (hJ : J.val = tensMat (productYCoeffs (swapProductCoeffs C) TY eY y) (optLetter TX))
    (hA : A.val = tensMat (fun l => piScale ((bit l).toNat : ℤ)
      (productYCoeffs (swapProductCoeffs C) TY eY y l)) (joinPointTuple TX eX x)) :
    let u₀ := fun a : y.Index hY => productYEnd y a u
    let v₀ := fun c : y.Index hY => productYEnd y c v
    let F₀ := fun a => leftSlice eX (repeatRow (u₀ a) * (J⁻¹).val)
    let Q₀ := fun c => rightSlice eX ((J⁻¹).val * repeatCol (v₀ c))
    let F := passiveFactorLeft (β := x.Index hX) F₀
    let Q := passiveFactorRight (β := x.Index hX) Q₀
    let U := passiveEndpointLeft (β := x.Index hX) u₀
    let V := passiveEndpointRight (β := x.Index hX) v₀
    ∃ (R : Matrix ((Fin hX × x.Index hX) × y.Index hY) (x.Index hX × y.Index hY) (Laur E))
      (L : Matrix (x.Index hX × y.Index hY) ((Fin hX × x.Index hX) × y.Index hY) (Laur E)),
      IsIntMat R ∧ IsIntMat L ∧ Q * R = piScale b ((A⁻¹).val * V) ∧
        L * F = piScale b (U * (A⁻¹).val) := by
  let C₀ := passiveXCoeffs C (optLetter TX)
  let Cnew := productXBitCoeffs bit C
  let C₁ := passiveXCoeffs Cnew (joinPointTuple TX eX x)
  let f := y.finIndex hY
  let Z := fun l => (joinPointTuple TY eY y l).submatrix f f
  let e₀ : ((Fin s × Fin hX) × Fin (y.size hY)) ≃ (Fin (s * y.size hY) × Fin hX) :=
    passiveSectionIndex (s := s) (hX := hX) (hY := hY) (.base : JoinPoint ι) y
  let e₁ := passiveSectionIndex (s := s) (hX := hX) (hY := hY) x y
  let eS := passiveStateIndex (s := s) (hY := hY) y
  let eR := Equiv.prodCongr (Equiv.refl (x.Index hX)) f
  let eB := Equiv.prodCongr (Equiv.refl (Fin hX)) f
  let P : (Matrix ((Fin s × Fin hX) × Fin (y.size hY))
      ((Fin s × Fin hX) × Fin (y.size hY)) (Laur E))ˣ :=
    J.map (Matrix.reindexRingEquiv (Laur E) e₀.symm).toMonoidHom
  let A₀ := A.map (Matrix.reindexRingEquiv (Laur E) e₁.symm).toMonoidHom
  let u₀ := fun a : y.Index hY => productYEnd y a u
  let v₀ := fun c : y.Index hY => productYEnd y c v
  let F₀ := fun a => leftSlice eX (repeatRow (u₀ a) * (J⁻¹).val)
  let Q₀ := fun c => rightSlice eX ((J⁻¹).val * repeatCol (v₀ c))
  let U := passiveEndpointLeft (β := x.Index hX) u₀
  let V := passiveEndpointRight (β := x.Index hX) v₀
  have hJ' : Jc.val = evalDivisionPencil (mapL (algebraMap E D)) C₀ (fun l => MNSeries.C (Y l)) :=
    hJc.trans (evalDivisionPencil_passiveXCoeffs C (optLetter TX) rfl Y).symm
  have hA' : Ac.val = evalDivisionPencil (mapL (algebraMap E D)) C₁ (fun l => MNSeries.C (Y l)) :=
    hAc.trans (evalDivisionPencil_passiveXCoeffs Cnew (joinPointTuple TX eX x)
      (joinPointTuple_none TX eX x) Y).symm
  have hP : P.val = letterTensorLaur (RingHom.id E) C₀ Z := by
    change J.val.submatrix e₀ e₀ = _
    rw [hJ]
    exact productXSection_reindex_eval C TX TY eX eY .base y
  have hSection : A.val = tensMat (productYCoeffs (swapProductCoeffs Cnew) TY eY y)
      (joinPointTuple TX eX x) := by
    change A.val = tensMat (productYCoeffs (swapProductCoeffs (productXBitCoeffs bit C)) TY eY y)
      (joinPointTuple TX eX x)
    rw [swapProductCoeffs_productXBitCoeffs, productYCoeffs_bit]
    exact hA
  have hA₀ : A₀.val = letterTensorLaur (RingHom.id E) C₁ Z := by
    change A.val.submatrix e₁ e₁ = _
    rw [hSection]
    exact productXSection_reindex_eval Cnew TX TY eX eY x y
  have hFixed' : PreservesFullness (RingHom.id E) Z fixed :=
    joinPointTuple_preservesFullness TY eY y hFixed
  have hZ0 : Z none = 1 := by
    change (joinPointTuple TY eY y none).submatrix f f = 1
    rw [joinPointTuple_none, Matrix.submatrix_one_equiv]
  have hZ (l : Option κ) (a c : Fin (y.size hY)) (z : E) : Commute (Z l a c) ((RingHom.id E) z) :=
    mul_comm _ _
  have hα : Fintype.card (x.Index hX) ≤ hX + hX := by
    rw [Fintype.card_congr (x.finIndex hX).symm, Fintype.card_fin]
    cases x <;> simp only [JoinPoint.size] <;> omega
  have hPInv : (P⁻¹).val = (J⁻¹).val.submatrix e₀ e₀ := rfl
  have hAInv : (A₀⁻¹).val = (A⁻¹).val.submatrix e₁ e₁ := rfl
  obtain ⟨X, hXInt, hXEq⟩ := passiveRightWitness_of_blocks Q₀ (piScale b ((A⁻¹).val * V)) (by
    intro a
    obtain ⟨X, hInt, hEq⟩ := specializeCyclicRightBlocks ρ (algebraMap E D) ψ hφ Y hh hPassive
      hPassiveSize (RingHom.id E) Z hZ0 hZ hFixed' hFixedSize hα C₀ C₁ eX v b Jc Ac hJ' hA' hRight
      P A₀ hP hA₀ a
    refine integral_right_solve_of_reindex (passiveRightBlock Q₀)
      ((piScale b ((A⁻¹).val * V)).submatrix (fun i => (i, a)) id) eS eB eR X hInt ?_
    simp only [matrix_mapL_id, hPInv, hAInv] at hEq
    have hBase : rankKronR (h := y.size hY) (rowPick (fun i : Fin s => (i, eX))) *
        (J⁻¹).val.submatrix e₀ e₀ * rankKronR (h := y.size hY) (repeatCol (α := Fin hX) v) =
        (passiveRightBlock Q₀).submatrix eS eB := by
      have h := passiveRightSlice_reindex (hX := hX) (hY := hY) (.base : JoinPoint ι)
          y eX (J⁻¹).val v
      exact h.trans (congrArg
          (fun M : Matrix (Fin (s * y.size hY)) (Fin hX × y.Index hY) (Laur E) =>
        M.submatrix eS eB) (passiveRightBlock_eq y eX (J⁻¹).val v)).symm
    have hTarget : rankKronR (h := y.size hY) (rowPick (fun i : Fin s => (i, a))) *
        (A⁻¹).val.submatrix e₁ e₁ * rankKronR (h := y.size hY) (repeatCol (α := x.Index hX) v) =
        ((A⁻¹).val * V).submatrix (fun i => (eS i, a)) eR :=
      passiveRightSlice_reindex x y a (A⁻¹).val v
    rw [hBase, rankKronR_piScale_endpoint, piScale_mul_endpoint, piScale_mul_endpoint,
        hTarget] at hEq
    exact hEq)
  obtain ⟨X', hX'Int, hX'⟩ := passiveLeftWitness_of_blocks F₀ (piScale b (U * (A⁻¹).val)) (by
    intro a
    obtain ⟨X', hInt, hEq⟩ := specializeCyclicLeftBlocks ρ (algebraMap E D) ψ hφ Y hh hPassive
      hPassiveSize (RingHom.id E) Z hZ0 hZ hFixed' hFixedSize hα C₀ C₁ eX u b Jc Ac hJ' hA' hLeft
      P A₀ hP hA₀ a
    refine integral_left_solve_of_reindex (passiveLeftBlock F₀)
      ((piScale b (U * (A⁻¹).val)).submatrix id (fun i => (i, a))) eR eB eS X' hInt ?_
    simp only [matrix_mapL_id, hPInv, hAInv] at hEq
    have hBase : rankKronR (h := y.size hY) (repeatRow (α := Fin hX) u) *
        (J⁻¹).val.submatrix e₀ e₀ *
            rankKronR (h := y.size hY) (rowPick (fun i : Fin s => (i, eX))).transpose =
        (passiveLeftBlock F₀).submatrix eB eS := by
      have h := passiveLeftSlice_reindex (hX := hX) (hY := hY) (.base : JoinPoint ι)
          y eX (J⁻¹).val u
      exact h.trans (congrArg
          (fun M : Matrix (Fin hX × y.Index hY) (Fin (s * y.size hY)) (Laur E) =>
        M.submatrix eB eS) (passiveLeftBlock_eq y eX (J⁻¹).val u)).symm
    have hTarget : rankKronR (h := y.size hY) (repeatRow (α := x.Index hX) u) *
        (A⁻¹).val.submatrix e₁ e₁ *
            rankKronR (h := y.size hY) (rowPick (fun i : Fin s => (i, a))).transpose =
        (U * (A⁻¹).val).submatrix eR (fun j => (eS j, a)) :=
      passiveLeftSlice_reindex x y a (A⁻¹).val u
    rw [hBase, rankKronR_piScale_endpoint, piScale_mul_endpoint, piScale_mul_endpoint,
        hTarget] at hEq
    exact hEq)
  exact ⟨X, X', hXInt, hX'Int, hXEq, hX'⟩

end Counting.FixedJoin
