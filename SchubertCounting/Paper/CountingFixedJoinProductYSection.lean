module

public import SchubertCounting.Paper.CountingFixedJoinProductLaurent

/-! # The second-list affine sections of the exact Laurent product output -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields
open scoped Kronecker

variable {E : Type} [Field E] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {s hX hY : ℕ}

/-- Enumerate the state and fixed first factor as one state index. -/
def productYStateIndex (x : JoinPoint ι) : Fin (s * x.size hX) ≃ Fin s × x.Index hX :=
  coefficientProductIndex (Equiv.refl _) (x.finIndex hX)

/-- At a fixed first-list point, the first-list terms enter the constant coefficient in the
second-list pencil. -/
noncomputable def productYCoeffs (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (eX : Fin hX) (x : JoinPoint ι) :
    Option κ → Matrix (Fin (s * x.size hX)) (Fin (s * x.size hX)) (Laur E)
  | none => Matrix.of fun i j =>
    let p := productYStateIndex x i
    let q := productYStateIndex x j
    ∑ l : Option ι, C (l.map Sum.inl) p.1 q.1 * MNSeries.C (joinPointTuple TX eX x l p.2 q.2)
  | some l => Matrix.of fun i j =>
    let p := productYStateIndex x i
    let q := productYStateIndex x j
    if p.2 = q.2 then C (some (Sum.inr l)) p.1 q.1 else 0

/-- A digit of the second list scales its entire effective constant coefficient. -/
noncomputable def productYBitCoeffs (bit : Option κ → Bool)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)) :
    Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E) :=
  fun l => piScale
      ((l.elim (bit none) (Sum.elim (fun _ => bit none) (fun i => bit (some i)))).toNat : ℤ) (C l)

omit [Fintype κ] [DecidableEq κ] in
/-- Scaling the full second-list constant coefficient commutes with fixing the first list. -/
theorem productYCoeffs_bit (bit : Option κ → Bool)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (eX : Fin hX) (x : JoinPoint ι) :
    productYCoeffs (productYBitCoeffs bit C) TX eX x =
      fun l => piScale ((bit l).toNat : ℤ) (productYCoeffs C TX eX x l) := by
  funext l
  refine Matrix.ext fun i j => ?_
  cases l with
  | none =>
    simp only [productYCoeffs, Matrix.of_apply, productYBitCoeffs, piScale,
        Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases k <;> rfl
  | some l =>
    simp only [productYCoeffs, Matrix.of_apply, productYBitCoeffs, Option.elim_some,
        Sum.elim_inr, piScale]
    split_ifs <;> simp

/-- The constant letter is the identity at the base and both kinds of joins. -/
theorem joinPointTuple_none {F ρ : Type*} [Field F] [DecidableEq ρ] {h : ℕ}
    (T : ρ → Matrix (Fin h) (Fin h) F) (e : Fin h) (p : JoinPoint ρ) :
    joinPointTuple T e p none = 1 := by
  cases p with
  | base => rfl
  | individual k => exact Matrix.fromBlocks_one
  | simultaneous => exact Matrix.fromBlocks_one

/-- Group the Laurent product state with its fixed first factor. -/
def productYSectionIndex (x : JoinPoint ι) (y : JoinPoint κ) :
    Fin (s * x.size hX) × y.Index hY ≃ Fin s × ProductJoinIndex hX hY (x, y) :=
  (Equiv.prodCongr (productYStateIndex x) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

/-- The section pencil at a second-list point is exactly the reindexed product pencil. -/
theorem productYCoeffs_eval (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ) :
    (productLaurPencil C TX TY eX eY (x, y)).submatrix (productYSectionIndex x y)
        (productYSectionIndex x y) =
      tensMat (productYCoeffs C TX eX x) (joinPointTuple TY eY y) := by
  refine Matrix.ext fun i j => ?_
  let p := productYStateIndex (s := s) (hX := hX) x i.1
  let q := productYStateIndex (s := s) (hX := hX) x j.1
  change (∑ l, C l p.1 q.1 *
      MNSeries.C (productJoinLetter TX TY eX eY (x, y) l (p.2, i.2) (q.2, j.2))) =
    ∑ l, productYCoeffs C TX eX x l i.1 j.1 * MNSeries.C (joinPointTuple TY eY y l i.2 j.2)
  have hX₁ := joinPointTuple_none TX eX x
  have hY₁ := joinPointTuple_none TY eY y
  simp only [Fintype.sum_option, Fintype.sum_sum_type, productJoinLetter, Matrix.kronecker_apply]
  change C none p.1 q.1 *
      MNSeries.C ((1 : Matrix (ProductJoinIndex hX hY (x, y)) _ E) (p.2, i.2) (q.2, j.2)) +
      ((∑ l, C (some (Sum.inl l)) p.1 q.1 *
        MNSeries.C (joinPointTuple TX eX x (some l) p.2 q.2 *
            (1 : Matrix (y.Index hY) _ E) i.2 j.2)) +
      (∑ l, C (some (Sum.inr l)) p.1 q.1 *
        MNSeries.C ((1 : Matrix (x.Index hX) _ E) p.2 q.2 *
            joinPointTuple TY eY y (some l) i.2 j.2))) =
    ((∑ l : Option ι, C (l.map Sum.inl) p.1 q.1 * MNSeries.C (joinPointTuple TX eX x l p.2 q.2)) *
      MNSeries.C (joinPointTuple TY eY y none i.2 j.2)) +
      ∑ l, (if p.2 = q.2 then C (some (Sum.inr l)) p.1 q.1 else 0) *
        MNSeries.C (joinPointTuple TY eY y (some l) i.2 j.2)
  rw [Fintype.sum_option, hX₁, hY₁]
  by_cases hpq : p.2 = q.2 <;> by_cases hij : i.2 = j.2
  all_goals simp [Matrix.one_apply, Prod.ext_iff, hpq, hij]
  abel

/-- The section endpoint selects one entry of the fixed first-factor output block. -/
def productYEnd (x : JoinPoint ι) (a : x.Index hX) (u : Fin s → Laur E) :
    Fin (s * x.size hX) → Laur E :=
  fun i => let p := productYStateIndex x i
    if p.2 = a then u p.1 else 0

/-- The row and column sections give exactly the selected first-factor entry of a product
output, for every fixed second-list point. -/
theorem productYSection_output
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ)
    (u v : Fin s → Laur E) (a b : x.Index hX)
    (J : (Matrix (Fin (s * x.size hX) × y.Index hY) (Fin (s * x.size hX) × y.Index hY) (Laur E))ˣ)
    (hJ : J.val = tensMat (productYCoeffs C TX eX x) (joinPointTuple TY eY y))
    (hProd : IsUnit (productLaurPencil C TX TY eX eY (x, y))) :
    repeatRow (productYEnd x a u) * (J⁻¹).val * repeatCol (productYEnd x b v) =
      (productLaurOutput C TX TY eX eY u v (x, y)).submatrix (fun j => (a, j))
          (fun j => (b, j)) := by
  obtain ⟨A, hA⟩ := hProd
  let e := productYSectionIndex (s := s) (hX := hX) (hY := hY) x y
  let eRing := Matrix.reindexRingEquiv (Laur E) e.symm
  have hAJ : A.map eRing.toMonoidHom = J := by
    apply Units.ext
    change A.val.submatrix e e = J.val
    rw [hA, hJ]
    exact productYCoeffs_eval C TX TY eX eY x y
  have hInv : (productLaurPencil C TX TY eX eY (x, y))⁻¹ = (A⁻¹).val := by
    apply Matrix.inv_eq_left_inv
    rw [← hA, A.inv_mul]
  have hJInv : (A⁻¹).val.submatrix e e = (J⁻¹).val := by
    rw [← hAJ]
    rfl
  unfold productLaurOutput
  rw [hInv, ← Matrix.submatrix_mul_equiv _ _ (fun j => (a, j)) e (fun j => (b, j)),
    ← Matrix.submatrix_mul_equiv _ _ (fun j => (a, j)) e e, hJInv]
  have hLeft : (repeatRow u).submatrix (fun j : y.Index hY => (a, j)) e =
      repeatRow (productYEnd x a u) := by
    refine Matrix.ext fun i j => ?_
    change (if (a, i) = ((productYStateIndex x j.1).2, j.2) then
        u (productYStateIndex x j.1).1 else 0) =
      if i = j.2 then
          (if (productYStateIndex x j.1).2 = a then u (productYStateIndex x j.1).1 else 0) else 0
    by_cases h : (productYStateIndex x j.1).2 = a
    · subst a
      simp [Prod.ext_iff]
    · simp [h, Ne.symm h, Prod.ext_iff]
  have hRight : (repeatCol v).submatrix e (fun j : y.Index hY => (b, j)) =
      repeatCol (productYEnd x b v) := by
    refine Matrix.ext fun i j => ?_
    change (if ((productYStateIndex x i.1).2, i.2) = (b, j) then
        v (productYStateIndex x i.1).1 else 0) =
      if i.2 = j then
          (if (productYStateIndex x i.1).2 = b then v (productYStateIndex x i.1).1 else 0) else 0
    by_cases h : (productYStateIndex x i.1).2 = b <;> simp [h, Prod.ext_iff]
  rw [hLeft, hRight]

end Counting.FixedJoin
