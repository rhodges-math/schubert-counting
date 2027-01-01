module

public import SchubertCounting.Paper.CountingFixedJoinProductXSection

/-! # Affine pencils in the passive letters after the first factor is fixed -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields
open scoped Kronecker

variable {E : Type} [Field E] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {α : Type*} [Fintype α] [DecidableEq α] {s hX hY : ℕ}

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α] in
/-- Fix the first-list copy matrices and leave an affine pencil in the passive letters. -/
noncomputable def passiveXCoeffs (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (H : Option ι → Matrix α α E) : Option κ → Matrix (Fin s × α) (Fin s × α) (Laur E)
  | none => Matrix.of fun i j =>
    ∑ l : Option ι, C (l.map Sum.inl) i.1 j.1 * MNSeries.C (H l i.2 j.2)
  | some l => Matrix.of fun i j =>
    if i.2 = j.2 then C (some (Sum.inr l)) i.1 j.1 else 0

/-- Evaluate the passive letters in a coefficient division ring. From the perspective of
the active pencil, these terms belong to its constant coefficient. -/
noncomputable def activeXCoeffs {D : Type} [DivisionRing D] [Algebra E D]
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)) (Y : κ → D) :
    Option ι → Matrix (Fin s) (Fin s) (Laur D)
  | none => evalDivisionPencil (mapL (algebraMap E D)) (fun l => C (l.map Sum.inr))
      (fun l => MNSeries.C (Y l))
  | some l => (C (some (Sum.inl l))).map (mapL (algebraMap E D))

omit [DecidableEq ι] [DecidableEq κ] [Fintype α] in
/-- Evaluating a passive affine pencil in a division ring equals the central tensor
evaluation of the active pencil with those passive coefficients. -/
theorem evalDivisionPencil_passiveXCoeffs {D : Type} [DivisionRing D] [Algebra E D]
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)) (H : Option ι → Matrix α α E)
    (hH : H none = 1) (Y : κ → D) :
    evalDivisionPencil (mapL (algebraMap E D)) (passiveXCoeffs C H) (fun i => MNSeries.C (Y i)) =
      tensMat (activeXCoeffs C Y) H := by
  refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  let φ := mapL (algebraMap E D)
  change φ (∑ l : Option ι, C (l.map Sum.inl) i j * MNSeries.C (H l a b)) +
      ∑ l : κ, φ (if a = b then C (some (Sum.inr l)) i j else 0) * MNSeries.C (Y l) =
    ∑ l : Option ι, activeXCoeffs C Y l i j * MNSeries.C ((algebraMap E D) (H l a b))
  simp only [Fintype.sum_option, activeXCoeffs, evalDivisionPencil, Matrix.map_apply,
      Option.map_none,
    Option.map_some, hH, map_add, map_sum, map_mul]
  by_cases hab : a = b <;> simp [hab, Matrix.one_apply, φ, mapL_C]
  abel

/-- The passive affine coefficients give the original product pencil at any second-list point. -/
theorem letterTensorLaur_passiveXCoeffs
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ) :
    let e := (Equiv.prodCongr (Equiv.refl (Fin s × x.Index hX)) (y.finIndex hY)).trans
      (Equiv.prodAssoc (Fin s) (x.Index hX) (y.Index hY))
    (productLaurPencil C TX TY eX eY (x, y)).submatrix e e =
      letterTensorLaur (RingHom.id E) (passiveXCoeffs C (joinPointTuple TX eX x))
        (fun l => (joinPointTuple TY eY y l).submatrix (y.finIndex hY) (y.finIndex hY)) := by
  let X := joinPointTuple TX eX x
  let Y := joinPointTuple TY eY y
  let f := y.finIndex hY
  have hid (z : Laur E) : mapL (RingHom.id E) z = z :=
    laur_ext fun j => coeffL_mapL (φ := RingHom.id E) z j
  refine Matrix.ext fun ⟨⟨i, a⟩, b⟩ ⟨⟨j, c⟩, d⟩ => ?_
  change (∑ l, C l i j * MNSeries.C (productJoinLetter TX TY eX eY (x, y) l (a, f b) (c, f d))) =
    ∑ l : Option κ, (mapL (RingHom.id E)) (passiveXCoeffs C X l (i, a) (j, c)) *
        MNSeries.C (Y l (f b) (f d))
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [productJoinLetter, Matrix.kronecker_apply, hid, passiveXCoeffs, Matrix.of_apply]
  rw [Fintype.sum_option]
  have hX : X none = 1 := joinPointTuple_none TX eX x
  have hY : Y none = 1 := joinPointTuple_none TY eY y
  change _ = (C none i j * MNSeries.C (X none a c) + ∑ l, C (some (Sum.inl l)) i j *
      MNSeries.C (X (some l) a c)) * MNSeries.C (Y none (f b) (f d)) +
    ∑ l, (if a = c then C (some (Sum.inr l)) i j else 0) * MNSeries.C (Y (some l) (f b) (f d))
  rw [hX, hY]
  by_cases hac : a = c <;> by_cases hbd : f b = f d <;>
    simp [X, Y, Matrix.one_apply, Prod.ext_iff, hac, hbd]
  abel

end Counting.FixedJoin
