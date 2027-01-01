module

public import SchubertCounting.FPFields.TabIdentity
public import SchubertCounting.FPFields.TabOneBasis
public import SchubertCounting.LinearProgramming.Vectors.Search

/-! # Binary field table normalization on codes -/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming

/-- The first nonzero coordinate of the field identity. -/
def tableIdentityPivot (n : ℕ) (tab : List Bool) : ℕ :=
  firstIdx (fun i => cv 2 (tableIdentityS n tab) i ≠ 0) n

/-- The pivot of the field identity is a polynomial-time unary natural. -/
theorem tableIdentityPivot_unary {N : List Bool → ℕ} {T : List Bool → List Bool}
    (hN : UnaryFn N) (hT : T ∈ FP) :
    UnaryFn (fun z => tableIdentityPivot (N z) (T z)) := by
  have hu := mem_FP_comp pairFst_mem_FP (tableIdentityS_FP hN hT)
  exact UnaryFn.firstIdx_of_iff hN
    ((FPPred.eq (cv_unary (UnaryFn.const 2) hu UnaryFn.index) (UnaryFn.const 0)).not)
    (fun z i _ => by
      simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate])

/-- Swapping the pivot with the first slot. -/
def binaryBasisSwap (p i : ℕ) : ℕ :=
  if i = 0 then p else if i = p then 0 else i

/-- Swapping the pivot with the first slot is polynomial-time in unary arguments. -/
theorem binaryBasisSwap_unary {P I : List Bool → ℕ} (hP : UnaryFn P) (hI : UnaryFn I) :
    UnaryFn (fun z => binaryBasisSwap (P z) (I z)) :=
  UnaryFn.ite (FPPred.eq hI (UnaryFn.const 0)) hP
    (UnaryFn.ite (FPPred.eq hI hP) (UnaryFn.const 0) hI)

/-- `FPFields.binaryBasisSwap` is the transposition of `0` and the pivot. -/
theorem binaryBasisSwap_fin {n : ℕ} (hn : 0 < n) (p i : Fin n) :
    binaryBasisSwap p.val i.val = (Equiv.swap (⟨0, hn⟩ : Fin n) p i).val := by
  unfold binaryBasisSwap
  rw [Equiv.swap_apply_def]
  by_cases hi : i = ⟨0, hn⟩
  · subst i
    simp
  · have h₀ : i.val ≠ 0 := fun h => hi (Fin.ext h)
    by_cases hp : i = p
    · subst i
      simp [hi, h₀]
    · have hₚ : i.val ≠ p.val := fun h => hp (Fin.ext h)
      simp [hi, hp, h₀, hₚ]

/-- Read one coordinate after changing from the given basis to the identity-first basis. -/
def binaryOneCoord (p : ℕ) (u x : List Bool) (i : ℕ) : ℕ :=
  let j := binaryBasisSwap p i
  if j = p then cv 2 x p else (cv 2 x j + cv 2 u j * cv 2 x p) % 2

/-- Reading one coordinate in the identity-first basis is polynomial-time in unary arguments. -/
theorem binaryOneCoord_unary {P I : List Bool → ℕ} {U X : List Bool → List Bool}
    (hP : UnaryFn P) (hI : UnaryFn I) (hU : U ∈ FP) (hX : X ∈ FP) :
    UnaryFn (fun z => binaryOneCoord (P z) (U z) (X z) (I z)) := by
  have hj := binaryBasisSwap_unary hP hI
  have hXp := cv_unary (UnaryFn.const 2) hX hP
  have hXj := cv_unary (UnaryFn.const 2) hX hj
  have hUj := cv_unary (UnaryFn.const 2) hU hj
  exact UnaryFn.ite (FPPred.eq hj hP) hXp ((hXj.add (hUj.mul hXp)).mod (UnaryFn.const 2))

/-- `FPFields.binaryOneCoord` reads the coordinates in the identity-first basis. -/
theorem binaryOneCoord_spec {n : ℕ} {R : Type*} [Field R] [Algebra (ZMod 2) R]
    (b : Module.Basis (Fin n) (ZMod 2) R) (p : Fin n) (hn : 0 < n) (x : R) (i : Fin n) :
    binaryOneCoord p.val (eltEnc 2 b 1) (eltEnc 2 b x) i.val =
      ((binaryOneBasis b p hn).repr x i).val := by
  let j := Equiv.swap (⟨0, hn⟩ : Fin n) p i
  rw [binaryOneBasis_repr]
  dsimp only [binaryOneCoord]
  rw [binaryBasisSwap_fin hn p i]
  change (if j.val = p.val then cv 2 (eltEnc 2 b x) p.val else
    (cv 2 (eltEnc 2 b x) j.val + cv 2 (eltEnc 2 b 1) j.val * cv 2 (eltEnc 2 b x) p.val) % 2) =
      (binaryUnitShear p (b.equivFun 1) (b.equivFun x) j).val
  rw [cv_eltEnc b x p.isLt, cv_eltEnc b x j.isLt, cv_eltEnc b 1 j.isLt]
  simp only [crd, dite_eq_left p.isLt, dite_eq_left j.isLt, binaryUnitShear,
    Module.Basis.equivFun_apply]
  by_cases h : j = p
  · rw [ite_eq_left h, ite_eq_left (congrArg Fin.val h)]
  · have hv : j.val ≠ p.val := fun h' => h (Fin.ext h')
    rw [ite_eq_right h, ite_eq_right hv, ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]

/-- Express one field element in the identity-first basis. -/
def binaryOneCoordsS (n p : ℕ) (u x : List Bool) : List Bool :=
  (List.range n).flatMap fun i => ucode 2 (binaryOneCoord p u x i)

/-- Expressing an element in the identity-first basis is polynomial-time. -/
theorem binaryOneCoordsS_FP {N P : List Bool → ℕ} {U X : List Bool → List Bool}
    (hN : UnaryFn N) (hP : UnaryFn P) (hU : U ∈ FP) (hX : X ∈ FP) :
    (fun z => binaryOneCoordsS (N z) (P z) (U z) (X z)) ∈ FP :=
  flatMap_range_mem_FP' hN (ucode_FP (UnaryFn.const 2)
    (binaryOneCoord_unary hP.lift UnaryFn.index
      (mem_FP_comp pairFst_mem_FP hU) (mem_FP_comp pairFst_mem_FP hX)))

/-- `FPFields.binaryOneCoordsS` turns the code in `b` into the code in the identity-first basis. -/
theorem binaryOneCoordsS_eltEnc {n : ℕ} {R : Type*} [Field R] [Algebra (ZMod 2) R]
    (b : Module.Basis (Fin n) (ZMod 2) R) (p : Fin n) (hn : 0 < n) (x : R) :
    binaryOneCoordsS n p.val (eltEnc 2 b 1) (eltEnc 2 b x) =
      eltEnc 2 (binaryOneBasis b p hn) x := by
  refine List.flatMap_congr fun i hi => ?_
  have h := List.mem_range.mp hi
  rw [binaryOneCoord_spec b p hn x ⟨i, h⟩]
  rw [crd, dite_eq_left h]

/-- The pivot read from a table is an index at which the coordinate of the identity is `1`. -/
theorem tableIdentityPivot_spec {n : ℕ} {R : Type*} [Field R] [Algebra (ZMod 2) R]
    (b : Module.Basis (Fin n) (ZMod 2) R) (hn : 0 < n) :
    ∃ hp : tableIdentityPivot n (tabEnc 2 n (tabOf b)) < n,
      b.repr 1 ⟨tableIdentityPivot n (tabEnc 2 n (tabOf b)), hp⟩ = 1 := by
  let tab := tabEnc 2 n (tabOf b)
  have hu : tableIdentityS n tab = eltEnc 2 b 1 := tableIdentityS_eltEnc b hn
  have hExists : ∃ i < n, cv 2 (tableIdentityS n tab) i ≠ 0 := by
    by_contra! h
    have h₀ : (1 : R) = 0 := by
      refine eq_of_crd b fun i hi => ?_
      have hv := h i hi
      rw [hu, cv_eltEnc b 1 hi] at hv
      have hc : crd b 1 i = 0 := ZMod.val_injective _ (hv.trans ZMod.val_zero.symm)
      simpa [crd, hi] using hc
    exact one_ne_zero h₀
  have hp : tableIdentityPivot n tab < n := firstIdx_lt_iff.mpr hExists
  refine ⟨hp, ?_⟩
  have hv : cv 2 (tableIdentityS n tab) (tableIdentityPivot n tab) ≠ 0 :=
    firstIdx_spec hp
  rw [hu, cv_eltEnc b 1 hp, crd, dite_eq_left hp] at hv
  apply ZMod.val_injective 2
  have h₂ := ZMod.val_lt (b.repr 1 ⟨tableIdentityPivot n tab, hp⟩)
  change (b.repr 1 ⟨tableIdentityPivot n tab, hp⟩).val = 1
  omega

end FPFields
