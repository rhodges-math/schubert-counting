module

public import SchubertCounting.FPFields.TabField

/-!
# The code of the fields given by tables

`FPFields.robCode` is the `FPLinearAlgebra.FieldCode` of the finite fields given by tables, for a
polynomial-time prime `P z` (unary), degree `N z ≥ 1` (unary) and table `T z` read from the input
`z`. Elements are written by coordinates, products go through the forced table
(`FPFields.forceTab`), the inverse of `a ≠ 0` solves the system of multiplication by `a` over
`𝔽_p`. At an input with a valid table (`FPFields.ValidTab`) the field is `GaloisField (P z) (N z)`
with the coordinates of the basis of the table; at other inputs it is `𝔽_p`, with the codes `a e₀`
(`FPFields.primEnc`), which are closed under the operations for any table. The same code thus
serves all inputs, as the loops over field towers need.
-/

@[expose] public section

namespace FPFields

open Complexity LinearProgramming FPLinearAlgebra Finset

variable (P Nn : List Bool → ℕ) (T : List Bool → List Bool) [hF : ∀ z, Fact (P z).Prime]

/-- **The inverse on prime field codes.** -/
theorem tinv_primEnc (hP : UnaryFn P) (z : List Bool) (hN : 0 < Nn z) (a : ZMod (P z)) :
    tinv P Nn (ftab P Nn T) hP z (primEnc (P z) (Nn z) a) = primEnc (P z) (Nn z) a⁻¹ := by
  classical
  set F := zmodCode P hP fun z => (hF z).out
  have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
  by_cases ha : a = 0
  · subst ha
    simp only [tinv, isZeroS_primEnc hN, decide_true, ↓reduceIte, inv_zero, zeroVecS_primEnc]
  let A : ℕ → ℕ → ZMod (P z) := fun l j => if l = j then a else 0
  let y : ℕ → ZMod (P z) := fun l => if l = 0 then 1 else 0
  have hA : tmat (P z) (Nn z) (ftab P Nn T z) (primEnc (P z) (Nn z) a) =
      F.matEnc z A (Nn z) (Nn z) := by
    refine List.flatMap_congr fun s hs => ?_
    have hs' := List.mem_range.mp hs
    have hk : s % Nn z < Nn z := Nat.mod_lt _ hN
    have hl : s / Nn z < Nn z := Nat.div_lt_of_lt_mul hs'
    show _ = ucode (P z) (A (s / Nn z) (s % Nn z)).val
    rw [Finset.sum_eq_single 0 (fun i hi hi0 => by
        rw [cv_primEnc a (Finset.mem_range.mp hi), ite_eq_right hi0, zero_mul])
        (fun h => absurd (Finset.mem_range.mpr hN) h),
      cv_primEnc a hN, ftab, forceTab_eq, tv_tabEnc _ hN hk hl, ite_eq_left rfl, ite_eq_left rfl]
    simp only [A]
    by_cases hlk : s / Nn z = s % Nn z
    · rw [ite_eq_left hlk.symm, ite_eq_left hlk, ZMod.val_one_eq_one_mod, Nat.mul_mod_mod,
        mul_one, Nat.mod_eq_of_lt (ZMod.val_lt a)]
    · rw [ite_eq_right (Ne.symm hlk), ite_eq_right hlk, ZMod.val_zero, mul_zero, Nat.zero_mod]
  have hy : oneVecS (P z) (Nn z) = F.vecEnc z y (Nn z) := by
    refine List.flatMap_congr fun l _ => ?_
    show _ = ucode (P z) (y l).val
    simp only [y]
    split_ifs
    · rw [ZMod.val_one_eq_one_mod]
    · rw [ZMod.val_zero]
  have hrow : ∀ (x : ℕ → ZMod (P z)) l, l < Nn z →
      ∑ j ∈ range (Nn z), A l j * x j = a * x l := fun x l hl => by
    rw [Finset.sum_eq_single l (fun j _ hj => by simp only [A, ite_eq_right (Ne.symm hj),
      zero_mul]) (fun h => absurd (Finset.mem_range.mpr hl) h)]
    simp only [A, ite_eq_left rfl]
  have hsol : Solves (K := ZMod (P z)) A (Nn z) (Nn z) (fun j => if j = 0 then a⁻¹ else 0) y :=
    fun l hl => by
      rw [hrow _ l hl]
      simp only [y]
      split_ifs
      · exact mul_inv_cancel₀ ha
      · exact mul_zero a
  have hfree : pivAt (gjRun (Nn z) (Nn z + 1) (augMat (K := ZMod (P z)) A y (Nn z))) (Nn z + 1)
      (rowStart (gjRun (Nn z) (Nn z + 1) (augMat (K := ZMod (P z)) A y (Nn z))) (Nn z)
        (Nn z + 1)) (Nn z) = rowStart (gjRun (Nn z) (Nn z + 1)
          (augMat (K := ZMod (P z)) A y (Nn z))) (Nn z) (Nn z + 1) := by
    by_contra hne
    exact not_solves_of_piv _ _ _ _ hne _ hsol
  have hx := solves_of_free _ _ _ _ hfree
  set x := solveVec (gjRun (Nn z) (Nn z + 1) (augMat (K := ZMod (P z)) A y (Nn z))) (Nn z)
    (rowStart (gjRun (Nn z) (Nn z + 1) (augMat (K := ZMod (P z)) A y (Nn z))) (Nn z) (Nn z + 1))
  simp only [tinv, isZeroS_primEnc hN, decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
  rw [hA, hy, F.solveS_enc A y, List.singleton_append, List.drop_succ_cons, List.drop_zero]
  refine List.flatMap_congr fun l hl => ?_
  have hl' := List.mem_range.mp hl
  have h2 := hx l hl'
  rw [hrow x l hl'] at h2
  have hxl : x l = if l = 0 then a⁻¹ else 0 := by
    refine mul_left_cancel₀ ha (h2.trans ?_)
    simp only [y]
    split_ifs
    · exact (mul_inv_cancel₀ ha).symm
    · exact (mul_zero a).symm
  show ucode (P z) (x l).val = _
  rw [hxl]
  split_ifs
  · rfl
  · rw [ZMod.val_zero]

/-- The degree of the field at `z`: `N z` for a valid table, `1` otherwise. -/
noncomputable def robDeg (z : List Bool) : ℕ :=
  @ite _ (ValidTab (P z) (Nn z) (T z)) (Classical.propDecidable _) (Nn z) 1

/-- A basis transported along an equality of degrees. -/
noncomputable def castB {p N n m : ℕ} [Fact p.Prime] (h : n = m)
    (b : Module.Basis (Fin N) (ZMod p) (GaloisField p n)) :
    Module.Basis (Fin N) (ZMod p) (GaloisField p m) :=
  cast (congrArg (fun k => Module.Basis (Fin N) (ZMod p) (GaloisField p k)) h) b

/-- Transport keeps the vector `0` equal to `1`. -/
theorem castB_one {p N n m : ℕ} [Fact p.Prime] (h : n = m)
    (b : Module.Basis (Fin N) (ZMod p) (GaloisField p n)) (h1 : bv b 0 = 1) :
    bv (castB h b) 0 = 1 := by
  subst h; exact h1

/-- Transport keeps the structure constants. -/
theorem castB_tab {p N n m : ℕ} [Fact p.Prime] (h : n = m)
    (b : Module.Basis (Fin N) (ZMod p) (GaloisField p n)) : tabOf (castB h b) = tabOf b := by
  subst h; rfl

variable {P Nn T} in
/-- The degree at a valid table. -/
theorem robDeg_of_valid {z : List Bool} (hv : ValidTab (P z) (Nn z) (T z)) :
    robDeg P Nn T z = Nn z := by
  unfold robDeg; rw [ite_eq_left hv]

variable {P Nn T} in
/-- The degree at an invalid table. -/
theorem robDeg_of_not {z : List Bool} (hv : ¬ValidTab (P z) (Nn z) (T z)) :
    robDeg P Nn T z = 1 := by
  unfold robDeg; rw [ite_eq_right hv]

variable {P Nn T} in
/-- The basis at a valid table. -/
noncomputable def robBasis {z : List Bool} (hv : ValidTab (P z) (Nn z) (T z)) :
    Module.Basis (Fin (Nn z)) (ZMod (P z)) (GaloisField (P z) (robDeg P Nn T z)) :=
  castB (robDeg_of_valid hv).symm (Classical.choose hv)

variable {P Nn T} in
/-- The basis vector `0` is `1`. -/
theorem robBasis_one {z : List Bool} (hv : ValidTab (P z) (Nn z) (T z)) :
    bv (robBasis hv) 0 = 1 :=
  castB_one _ _ (Classical.choose_spec hv).1

variable {P Nn T} in
/-- The table is the code of the structure constants. -/
theorem robBasis_tab {z : List Bool} (hv : ValidTab (P z) (Nn z) (T z)) :
    T z = tabEnc (P z) (Nn z) (tabOf (robBasis hv)) := by
  rw [robBasis, castB_tab]; exact (Classical.choose_spec hv).2

variable {P Nn T} in
/-- The forced table is the code of the structure constants. -/
theorem robBasis_ftab {z : List Bool} (hv : ValidTab (P z) (Nn z) (T z)) :
    ftab P Nn T z = tabEnc (P z) (Nn z) (tabOf (robBasis hv)) := by
  have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
  rw [ftab, robBasis_tab hv, forceTab_tabEnc _ (robBasis_one hv)]

variable {P Nn T} in
/-- The field at an invalid table is the prime field. -/
noncomputable def robEquiv {z : List Bool} (hv : ¬ValidTab (P z) (Nn z) (T z)) :
    GaloisField (P z) (robDeg P Nn T z) ≃ₐ[ZMod (P z)] ZMod (P z) :=
  cast (congrArg (fun k => GaloisField (P z) k ≃ₐ[ZMod (P z)] ZMod (P z)) (robDeg_of_not hv).symm)
    (GaloisField.equivZmodP (P z))

/-- The code of an element: coordinates for a valid table, `a e₀` otherwise. -/
noncomputable def robEnc (z : List Bool) (a : GaloisField (P z) (robDeg P Nn T z)) : List Bool :=
  @dite _ (ValidTab (P z) (Nn z) (T z)) (Classical.propDecidable _)
    (fun hv => eltEnc (P z) (robBasis hv) a) (fun hv => primEnc (P z) (Nn z) (robEquiv hv a))

variable {P Nn T} in
/-- The code at a valid table. -/
theorem robEnc_of_valid {z : List Bool} (hv : ValidTab (P z) (Nn z) (T z)) (a) :
    robEnc P Nn T z a = eltEnc (P z) (robBasis hv) a := by
  unfold robEnc; rw [dite_eq_left hv]

variable {P Nn T} in
/-- The code at an invalid table. -/
theorem robEnc_of_not {z : List Bool} (hv : ¬ValidTab (P z) (Nn z) (T z)) (a) :
    robEnc P Nn T z a = primEnc (P z) (Nn z) (robEquiv hv a) := by
  unfold robEnc; rw [dite_eq_right hv]

variable (hNpos : ∀ z, 0 < Nn z) (hP : UnaryFn P) (hN : UnaryFn Nn) (hT : T ∈ FP)

/-- **The code of the fields given by tables**: at an input `z` with a valid table `T z` the
field `GaloisField (P z) (N z)` in the coordinates of its basis, at other inputs the prime field;
the operations on codes do not look at the validity. -/
noncomputable def robCode : FieldCode where
  K z := GaloisField (P z) (robDeg P Nn T z)
  field _ := inferInstance
  decEq _ := Classical.decEq _
  w z := Nn z * P z
  enc := robEnc P Nn T
  sub z := subS (P z) (Nn z)
  mul z := tmul (P z) (Nn z) (ftab P Nn T z)
  inv := tinv P Nn (ftab P Nn T) hP
  isZero z := isZeroS (P z) (Nn z)
  zero z := zeroVecS (P z) (Nn z)
  one z := oneVecS (P z) (Nn z)
  w_unary := hN.mul hP
  sub_FP hC hX hY := subS_FP hP hN hC hX hY
  mul_FP hC hX hY := tmul_FP (hP.comp hC) (hN.comp hC)
    (mem_FP_comp hC (forceTab_FP hP hN hT)) hX hY
  inv_FP hC hX := FPPred.ite_mem_FP (isZeroS_pred hP hN hC hX) (zeroVecS_FP hP hN hC)
    (drop_mem_FP ((zmodCode P hP fun z => (hF z).out).solveS_FP hC
      (tmat_FP (hP.comp hC) (hN.comp hC) (mem_FP_comp hC (forceTab_FP hP hN hT)) hX)
      (oneVecS_FP hP hN hC) (hN.comp hC) (hN.comp hC)) (UnaryFn.const 1))
  isZero_FP hC hX := isZeroS_FP hP hN hC hX
  zero_FP := zeroVecS_FP hP hN id_mem_FP
  one_FP := oneVecS_FP hP hN id_mem_FP
  length_enc z a := by
    have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
    by_cases hv : ValidTab (P z) (Nn z) (T z)
    · rw [robEnc_of_valid hv]; exact length_eltEnc _ a
    · rw [robEnc_of_not hv]; exact length_primEnc _
  sub_enc z a b := by
    have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
    by_cases hv : ValidTab (P z) (Nn z) (T z)
    · rw [robEnc_of_valid hv, robEnc_of_valid hv, robEnc_of_valid hv]; exact subS_eltEnc _ a b
    · rw [robEnc_of_not hv, robEnc_of_not hv, robEnc_of_not hv, map_sub]; exact subS_primEnc _ _
  mul_enc z a b := by
    have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
    by_cases hv : ValidTab (P z) (Nn z) (T z)
    · rw [robEnc_of_valid hv, robEnc_of_valid hv, robEnc_of_valid hv, robBasis_ftab hv]
      exact tmul_enc _ a b
    · rw [robEnc_of_not hv, robEnc_of_not hv, robEnc_of_not hv, map_mul]
      exact tmul_primEnc (T z) _ _
  inv_enc z a := by
    have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
    by_cases hv : ValidTab (P z) (Nn z) (T z)
    · rw [robEnc_of_valid hv, robEnc_of_valid hv]
      exact tinv_eltEnc P Nn T hP z _ (robBasis_one hv) (robBasis_ftab hv) a
    · rw [robEnc_of_not hv, robEnc_of_not hv, map_inv₀]
      exact tinv_primEnc P Nn T hP z (hNpos z) _
  isZero_enc z a := by
    classical
    have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
    by_cases hv : ValidTab (P z) (Nn z) (T z)
    · rw [robEnc_of_valid hv]; exact isZeroS_eltEnc _ a
    · rw [robEnc_of_not hv, isZeroS_primEnc (hNpos z)]
      exact decide_eq_decide.mpr (map_eq_zero_iff _ (robEquiv hv).injective)
  zero_eq z := by
    have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
    by_cases hv : ValidTab (P z) (Nn z) (T z)
    · rw [robEnc_of_valid hv]; exact zeroVecS_eltEnc _
    · rw [robEnc_of_not hv, map_zero]; exact zeroVecS_primEnc
  one_eq z := by
    have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
    by_cases hv : ValidTab (P z) (Nn z) (T z)
    · rw [robEnc_of_valid hv]
      exact oneVecS_eltEnc _ (pos_of_bv (robBasis_one hv)) (robBasis_one hv)
    · rw [robEnc_of_not hv, map_one]; exact oneVecS_primEnc

end FPFields
