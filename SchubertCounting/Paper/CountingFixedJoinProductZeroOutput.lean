module

public import SchubertCounting.Paper.CountingFixedJoinProductUniformOrder

/-! # Zero intrinsic scalar outputs at all fixed product points -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S ι κ : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h bound fixed active : ℕ}

private theorem shiftActiveRow {α : Type*} [DecidableEq α]
    (u : Fin s → Laur E) (d : ℤ) :
    repeatRow (α := α) (mapL (algebraMap E D) ∘ fun i => piPow d * u i) =
      piScale d (repeatRow (mapL (algebraMap E D) ∘ u)) := by
  refine Matrix.ext fun i j => ?_
  simp only [repeatRow, Function.comp_apply, piScale, Matrix.of_apply, map_mul, mapL_piPow,
      mul_ite, mul_zero]

/-- If the intrinsic scalar is zero, each fixed product output is zero. Arbitrarily
large negative row shifts detect any Laurent coefficient that could survive. -/
theorem productLaurOutput_eq_zero_of_generic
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
    (hg : genericScalarOutput J (mapL (algebraMap E D) ∘ u) (mapL (algebraMap E D) ∘ v) = 0)
    (p : JoinPoint ι × JoinPoint κ) :
    productLaurOutput C TX TY eX eY u v p = 0 := by
  let x := p.1
  let y := p.2
  let uD := mapL (algebraMap E D) ∘ u
  let vD := mapL (algebraMap E D) ∘ v
  obtain ⟨A, hA⟩ := activeJoin_isUnit_of_generic TX eX x hActive (by omega : s ≤ active)
    (activeXCoeffs C Y) (hJ ▸ J.isUnit)
  have hProf := fixedTuple_scalar_profile (joinPointTuple TX eX x) (x.finIndex hX)
      (joinPointTuple_none TX eX x)
    (joinPointTuple_map_preservesFullness TX eX x hActive) hActiveSize (activeXCoeffs C Y)
    uD vD J hJ A hA
  have hQ : repeatRow (α := x.Index hX) uD * (A⁻¹).val * repeatCol (α := x.Index hX) vD = 0 := by
    rcases hProf with ⟨_, hq⟩ | ⟨hn, -⟩
    · exact hq
    · exact (hn hg).elim
  have hSize : Fintype.card (Fin s × x.Index hX) ≤ 2 * hX * s := by
    have hc : Fintype.card (x.Index hX) = x.size hX :=
      (Fintype.card_congr (x.finIndex hX).symm).trans (Fintype.card_fin _)
    have hb : x.size hX ≤ 2 * hX := by cases x <;> simp only [JoinPoint.size] <;> omega
    simp only [Fintype.card_prod, Fintype.card_fin, hc]
    exact (Nat.mul_le_mul_left s hb).trans_eq (Nat.mul_comm _ _)
  refine Matrix.ext fun i j => laur_ext fun a => ?_
  let d := -a - 1
  have he := productOutput_integral_iff ρ ψ hφ Y hh hPassive C TX TY eX eY x y
    (fun i => piPow d * u i) v hFixed (by omega) (by omega) A hA
  rw [shiftActiveRow (α := x.Index hX), piScale_mul_endpoint, piScale_mul_endpoint, hQ,
    productLaurOutput_rowScale] at he
  have ho := he.mp (by
    intro a b
    change IsIntL (piPow d * (0 : Laur D))
    rw [mul_zero]
    exact isIntL_zero)
  have hz := ho i j (-1) (by omega)
  change coeffL (piPow d * productLaurOutput C TX TY eX eY u v p i j) (-1) = 0 at hz
  rw [coeffL_piPow_mul, show (-1 : ℤ) - d = a by dsimp [d]; omega] at hz
  simpa only [Matrix.zero_apply, coeffL_zero] using hz

end Counting.FixedJoin
