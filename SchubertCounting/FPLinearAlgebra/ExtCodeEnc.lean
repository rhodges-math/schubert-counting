module

public import SchubertCounting.FPLinearAlgebra.ExtField
public import SchubertCounting.FPLinearAlgebra.ExtCodeStr
public import Mathlib.RingTheory.AdjoinRoot
public import Init.Data.Repr
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# The fields `𝔽_p[X]/(q)` on coordinates

For a prime `p` and `q = X^e + c_{e-1} X^(e-1) + ⋯ + c_0` irreducible over `𝔽_p`
(`FPLinearAlgebra.extPoly`), the elements of `AdjoinRoot q` are written by their coordinates in
the basis `1, θ, …, θ^(e-1)` (`FPLinearAlgebra.extBasis`, `FPLinearAlgebra.extEnc`). This file
proves that the string operations of `FPLinearAlgebra.ExtCodeStr` compute on these codes: the
powers of `θ` (`FPLinearAlgebra.powT_extEnc`), differences, products, the zero test, and the
matrix of multiplication by an element.
-/

@[expose] public section

namespace FPLinearAlgebra

open Polynomial Finset LinearProgramming

/-- The polynomial `X^e + c_{e-1} X^(e-1) + ⋯ + c_0` over `ZMod p`. -/
noncomputable def extPoly (p e : ℕ) (c : ℕ → ℕ) : (ZMod p)[X] :=
  X ^ e + ∑ l ∈ range e, C (c l : ZMod p) * X ^ l

variable (p e : ℕ) (c : ℕ → ℕ)

/-- The lower part has degree below `e`. -/
theorem degree_extPoly_low : degree (∑ l ∈ range e, C (c l : ZMod p) * X ^ l) < e := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => C (c l : ZMod p) * X ^ l)]
  exact degree_sum_fin_lt fun i : Fin e => (c i : ZMod p)

/-- `extPoly` is monic. -/
theorem extPoly_monic : (extPoly p e c).Monic := monic_X_pow_add (degree_extPoly_low p e c)

/-- `extPoly` has degree `e`. -/
theorem natDegree_extPoly [Fact p.Prime] : (extPoly p e c).natDegree = e := by
  rw [extPoly, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_extPoly_low p e c

/-- The basis `1, θ, …, θ^(e-1)` of `AdjoinRoot (extPoly p e c)`. -/
noncomputable def extBasis [Fact p.Prime] :
    Module.Basis (Fin e) (ZMod p) (AdjoinRoot (extPoly p e c)) :=
  (AdjoinRoot.powerBasis' (extPoly_monic p e c)).basis.reindex
    (finCongr (natDegree_extPoly p e c))

/-- The basis consists of the powers of the root. -/
theorem extBasis_apply [Fact p.Prime] (i : Fin e) :
    extBasis p e c i = AdjoinRoot.root (extPoly p e c) ^ (i : ℕ) := by
  rw [extBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

variable [Fact p.Prime]

/-- The relation of the root: `θ^e = -(c₀ + ⋯ + c_{e-1} θ^(e-1))`. -/
theorem root_pow_extPoly :
    AdjoinRoot.root (extPoly p e c) ^ e =
      -combo (AdjoinRoot.root (extPoly p e c)) e fun l => (c l : ZMod p) := by
  set θ := AdjoinRoot.root (extPoly p e c)
  have h0 : aeval θ (extPoly p e c) = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h1 : aeval θ (X ^ e + ∑ l ∈ range e, C (c l : ZMod p) * X ^ l) = 0 := h0
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h1
  rw [eq_neg_iff_add_eq_zero, combo]
  simp only [Algebra.smul_def]
  exact h1

variable [NeZero p]


/-- The code of an element: its `e` coordinates as unary codes of width `p`. -/
noncomputable def extEnc (a : AdjoinRoot (extPoly p e c)) : List Bool :=
  (List.range e).flatMap fun l => ucode p (crd (extBasis p e c) a l).val

variable {p e c}

/-- The codes have length `e p`. -/
theorem length_extEnc (a : AdjoinRoot (extPoly p e c)) : (extEnc p e c a).length = e * p :=
  length_flatMap_range_const _ _ _ fun _ => length_ucode (ZMod.val_lt _).le

/-- Reading a coordinate of a code. -/
theorem cv_extEnc (a : AdjoinRoot (extPoly p e c)) {l : ℕ} (hl : l < e) :
    cv p (extEnc p e c a) l = (crd (extBasis p e c) a l).val := by
  rw [cv, extEnc, blockOf_flatMap (fun _ => length_ucode (ZMod.val_lt _).le) _ _ hl, uval_ucode]

omit [NeZero p] in
/-- The basis property in the form used by `FPLinearAlgebra.ExtField`. -/
theorem extBasis_pow (i : Fin e) :
    extBasis p e c i = AdjoinRoot.root (extPoly p e c) ^ (i : ℕ) := extBasis_apply p e c i

omit [NeZero p] in
/-- The code of `1`. -/
theorem oneVecS_eq (he : 0 < e) : oneVecS p e = extEnc p e c 1 := by
  refine List.flatMap_congr fun l _ => ?_
  rw [crd_one extBasis_pow he]
  split_ifs
  · rw [ZMod.val_one_eq_one_mod]
  · rw [ZMod.val_zero]

omit [NeZero p] in
/-- The code of `0`. -/
theorem zeroVecS_eq : zeroVecS p e = extEnc p e c 0 := by
  refine List.flatMap_congr fun l _ => ?_
  have : crd (extBasis p e c) (0 : AdjoinRoot (extPoly p e c)) l = 0 := by
    unfold crd; split_ifs <;> simp
  rw [this, ZMod.val_zero]

/-- **The powers of `θ` on codes.** -/
theorem powT_extEnc (he : 0 < e) (k : ℕ) :
    powT p e c k = extEnc p e c (AdjoinRoot.root (extPoly p e c) ^ k) := by
  induction k with
  | zero => rw [pow_zero, ← oneVecS_eq he]; rfl
  | succ k ih =>
    rw [powT, loopN_succ, ← powT, ih]
    unfold tStep
    refine List.flatMap_congr fun l hl => ?_
    have hl' := List.mem_range.mp hl
    have hprev : (if l = 0 then 0 else cv p (extEnc p e c (AdjoinRoot.root (extPoly p e c) ^ k))
        (l - 1)) = (if l = 0 then (0 : ZMod p) else
          crd (extBasis p e c) (AdjoinRoot.root (extPoly p e c) ^ k) (l - 1)).val := by
      split_ifs
      · rw [ZMod.val_zero]
      · rw [cv_extEnc _ (by omega)]
    rw [hprev, crd_pow_succ extBasis_pow he (root_pow_extPoly p e c) k hl', val_sub_eq,
      cv_extEnc _ (by omega), ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]

/-- **Differences on codes.** -/
theorem subS_extEnc (a b : AdjoinRoot (extPoly p e c)) :
    subS p e (extEnc p e c a) (extEnc p e c b) = extEnc p e c (a - b) := by
  refine List.flatMap_congr fun l hl => ?_
  have hl' := List.mem_range.mp hl
  rw [cv_extEnc _ hl', cv_extEnc _ hl', crd_sub, val_sub_eq]

/-- A value of `ZMod n` given as the cast of a number. -/
theorem val_of_eq_cast {n : ℕ} {x : ZMod n} {m : ℕ} (h : x = m) : x.val = m % n := by
  rw [h, ZMod.val_natCast]

/-- **Products on codes.** -/
theorem mulS_extEnc (he : 0 < e) (a b : AdjoinRoot (extPoly p e c)) :
    mulS p e c (extEnc p e c a) (extEnc p e c b) = extEnc p e c (a * b) := by
  refine List.flatMap_congr fun l hl => ?_
  have hl' := List.mem_range.mp hl
  set B := extBasis p e c
  set θ := AdjoinRoot.root (extPoly p e c)
  have hs : ∑ i ∈ range e, ∑ j ∈ range e, cv p (extEnc p e c a) i * cv p (extEnc p e c b) j *
      cv p (powT p e c (i + j)) l = ∑ i ∈ range e, ∑ j ∈ range e,
        (crd B a i).val * (crd B b j).val * (crd B (θ ^ (i + j)) l).val :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      rw [cv_extEnc _ (Finset.mem_range.mp hi), cv_extEnc _ (Finset.mem_range.mp hj),
        powT_extEnc he, cv_extEnc _ hl']
  rw [hs, ← val_of_eq_cast]
  rw [crd_mul extBasis_pow]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  rfl

/-- **The matrix of multiplication by `a` on codes**: entry `(l, j)` is coordinate `l` of
`a θ^j`. -/
theorem maS_extEnc (he : 0 < e) (a : AdjoinRoot (extPoly p e c)) :
    maS p e c (extEnc p e c a) = (List.range (e * e)).flatMap fun t =>
      ucode p (crd (extBasis p e c) (a * AdjoinRoot.root (extPoly p e c) ^ (t % e))
        (t / e)).val := by
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have hm : t % e < e := Nat.mod_lt _ he
  have hd : t / e < e := Nat.div_lt_of_lt_mul ht'
  set B := extBasis p e c
  set θ := AdjoinRoot.root (extPoly p e c)
  have hs : ∑ i ∈ range e, cv p (extEnc p e c a) i * cv p (powT p e c (i + t % e)) (t / e) =
      ∑ i ∈ range e, (crd B a i).val * (crd B (θ ^ (i + t % e)) (t / e)).val :=
    Finset.sum_congr rfl fun i hi => by
      rw [cv_extEnc _ (Finset.mem_range.mp hi), powT_extEnc he, cv_extEnc _ hd]
  rw [hs, ← val_of_eq_cast]
  rw [crd_mul_pow extBasis_pow a hm]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  rfl

/-- **The zero test on codes.** -/
theorem isZeroS_extEnc (a : AdjoinRoot (extPoly p e c)) :
    isZeroS p e (extEnc p e c a) = decide (a = 0) := by
  unfold isZeroS
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h l hl => ?_⟩
  · refine crd_ext extBasis_pow fun l hl => ?_
    have h1 := h l hl
    rw [cv_extEnc _ hl, ZMod.val_eq_zero] at h1
    rw [h1]
    simp [crd]
  · rw [cv_extEnc _ hl, h, ZMod.val_eq_zero]
    simp [crd]

end FPLinearAlgebra
