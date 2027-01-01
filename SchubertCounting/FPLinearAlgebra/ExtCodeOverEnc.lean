module

public import SchubertCounting.FPLinearAlgebra.ExtField
public import SchubertCounting.FPLinearAlgebra.ExtCodeOverStr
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
# Simple extensions of a coded field on coordinates

For a field `K` and `q = X^e + c_{e-1} X^(e-1) + ⋯ + c_0` (`FPLinearAlgebra.xsPoly`), the
elements of `AdjoinRoot q` are written by their coordinates in the basis `1, θ, …, θ^(e-1)`
(`FPLinearAlgebra.xsBasis`). For a `FPLinearAlgebra.FieldCode` `F` and `K = F.K z`, the code of
an element is the string of the codes of its coordinates (`FieldCode.xsEnc`). This file proves
that the string operations of `FPLinearAlgebra.ExtCodeOverStr` compute on these codes: the
powers of `θ`, differences, products, the zero test, the matrix of multiplication by an element,
and (when `q` is irreducible) the inverse.
-/

@[expose] public section

namespace FPLinearAlgebra

open Polynomial Finset LinearProgramming

section Poly

variable {K : Type*} [Field K] (e : ℕ) (c : ℕ → K)

/-- The monic polynomial `X^e + c_{e-1} X^(e-1) + ⋯ + c_0` over a field. -/
noncomputable def xsPoly : K[X] := X ^ e + ∑ l ∈ range e, C (c l) * X ^ l

/-- The lower part has degree below `e`. -/
theorem degree_xsPoly_low : degree (∑ l ∈ range e, C (c l) * X ^ l) < e := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => C (c l) * X ^ l)]
  exact degree_sum_fin_lt fun i : Fin e => c i

/-- `xsPoly` is monic. -/
theorem xsPoly_monic : (xsPoly e c).Monic := monic_X_pow_add (degree_xsPoly_low e c)

/-- `xsPoly` has degree `e`. -/
theorem natDegree_xsPoly : (xsPoly e c).natDegree = e := by
  rw [xsPoly, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_xsPoly_low e c

/-- The basis `1, θ, …, θ^(e-1)` of `AdjoinRoot (xsPoly e c)`. -/
noncomputable def xsBasis : Module.Basis (Fin e) K (AdjoinRoot (xsPoly e c)) :=
  (AdjoinRoot.powerBasis' (xsPoly_monic e c)).basis.reindex (finCongr (natDegree_xsPoly e c))

/-- The basis consists of the powers of the root. -/
theorem xsBasis_apply (i : Fin e) : xsBasis e c i = AdjoinRoot.root (xsPoly e c) ^ (i : ℕ) := by
  rw [xsBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

/-- The relation of the root: `θ^e = -(c₀ + ⋯ + c_{e-1} θ^(e-1))`. -/
theorem root_pow_xsPoly :
    AdjoinRoot.root (xsPoly e c) ^ e = -combo (AdjoinRoot.root (xsPoly e c)) e c := by
  have h0 : aeval (AdjoinRoot.root (xsPoly e c)) (xsPoly e c) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h1 : aeval (AdjoinRoot.root (xsPoly e c)) (X ^ e + ∑ l ∈ range e, C (c l) * X ^ l) = 0 :=
    h0
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h1
  rw [eq_neg_iff_add_eq_zero, combo]
  simp only [Algebra.smul_def]
  exact h1

end Poly

namespace FieldCode

variable (F : FieldCode) (z : List Bool) (e : ℕ) (c : ℕ → F.K z)

/-- The code of an element of `AdjoinRoot (xsPoly e c)`: the codes of its `e` coordinates. -/
noncomputable def xsEnc (a : AdjoinRoot (xsPoly e c)) : List Bool :=
  F.vecEnc z (crd (xsBasis e c) a) e

variable {F z e c}

/-- The codes have length `e w`. -/
theorem length_xsEnc (a : AdjoinRoot (xsPoly e c)) : (F.xsEnc z e c a).length = e * F.w z :=
  F.length_vecEnc _ _ _

/-- Reading a coordinate of a vector of codes. -/
theorem blk_vecEnc {n : ℕ} (h : ℕ → F.K z) {l : ℕ} (hl : l < n) :
    F.blk z (F.vecEnc z h n) l = F.enc z (h l) :=
  F.blockOf_vecEnc z h hl

/-- The coordinates of `1`. -/
theorem xsOne_eq (he : 0 < e) : F.xsOne z e = F.xsEnc z e c 1 := by
  refine List.flatMap_congr fun l _ => ?_
  rw [crd_one (xsBasis_apply e c) he]
  split_ifs
  · exact F.one_eq z
  · exact F.zero_eq z

/-- The coordinates of `0`. -/
theorem xsZero_eq : F.xsZero z e = F.xsEnc z e c 0 := by
  refine List.flatMap_congr fun l _ => ?_
  have : crd (xsBasis e c) (0 : AdjoinRoot (xsPoly e c)) l = 0 := by
    unfold crd; split_ifs <;> simp
  rw [this, F.zero_eq]

variable {cs : List Bool}

/-- **The powers of `θ` on codes.** -/
theorem xsPow_enc (he : 0 < e) (hcs : cs = F.vecEnc z c e) (k : ℕ) :
    F.xsPow z e cs k = F.xsEnc z e c (AdjoinRoot.root (xsPoly e c) ^ k) := by
  induction k with
  | zero => rw [pow_zero, ← xsOne_eq he]; rfl
  | succ k ih =>
    show F.xsStep z e cs (F.xsPow z e cs k) = _
    rw [ih]
    unfold xsStep
    conv_rhs => rw [xsEnc, vecEnc]
    refine List.flatMap_congr fun l hl => ?_
    have hl' := List.mem_range.mp hl
    have hprev : (if l = 0 then F.zero z else
        F.blk z (F.xsEnc z e c (AdjoinRoot.root (xsPoly e c) ^ k)) (l - 1)) =
        F.enc z (if l = 0 then 0 else
          crd (xsBasis e c) (AdjoinRoot.root (xsPoly e c) ^ k) (l - 1)) := by
      split_ifs
      · exact F.zero_eq z
      · exact blk_vecEnc _ (by omega)
    rw [hprev, xsEnc, blk_vecEnc _ (by omega), hcs, blk_vecEnc _ hl', F.mul_enc, F.sub_enc,
      fitTo_of_length (F.length_enc _ _),
      crd_pow_succ (xsBasis_apply e c) he (root_pow_xsPoly e c) k hl']

/-- **Differences on codes.** -/
theorem xsSub_enc (a b : AdjoinRoot (xsPoly e c)) :
    F.xsSub z e (F.xsEnc z e c a) (F.xsEnc z e c b) = F.xsEnc z e c (a - b) := by
  refine List.flatMap_congr fun l hl => ?_
  have hl' := List.mem_range.mp hl
  rw [xsEnc, blk_vecEnc _ hl', xsEnc, blk_vecEnc _ hl', F.sub_enc, crd_sub]

/-- **Products on codes.** -/
theorem xsMul_enc (he : 0 < e) (hcs : cs = F.vecEnc z c e) (a b : AdjoinRoot (xsPoly e c)) :
    F.xsMul z e cs (F.xsEnc z e c a) (F.xsEnc z e c b) = F.xsEnc z e c (a * b) := by
  refine List.flatMap_congr fun l hl => ?_
  have hl' := List.mem_range.mp hl
  set B := xsBasis e c
  set θ := AdjoinRoot.root (xsPoly e c)
  rw [crd_mul (xsBasis_apply e c)]
  refine F.sumC_enc z fun i hi => F.sumC_enc z fun j hj => ?_
  rw [xsEnc, blk_vecEnc _ hi, xsEnc, blk_vecEnc _ hj, xsPow_enc he hcs, xsEnc, blk_vecEnc _ hl',
    F.mul_enc, F.mul_enc]

/-- **The matrix of multiplication by `a` on codes**: entry `(l, j)` is coordinate `l` of
`a θ^j`. -/
theorem xsMat_enc (he : 0 < e) (hcs : cs = F.vecEnc z c e) (a : AdjoinRoot (xsPoly e c)) :
    F.xsMat z e cs (F.xsEnc z e c a) = F.matEnc z (fun l j =>
      crd (xsBasis e c) (a * AdjoinRoot.root (xsPoly e c) ^ j) l) e e := by
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have hm : t % e < e := Nat.mod_lt _ he
  have hd : t / e < e := Nat.div_lt_of_lt_mul ht'
  show _ = F.enc z (crd (xsBasis e c) (a * AdjoinRoot.root (xsPoly e c) ^ (t % e)) (t / e))
  rw [crd_mul_pow (xsBasis_apply e c) a hm]
  refine F.sumC_enc z fun i hi => ?_
  rw [xsEnc, blk_vecEnc _ hi, xsPow_enc he hcs, xsEnc, blk_vecEnc _ hd, F.mul_enc]

/-- **The zero test on codes.** -/
theorem xsIsZero_enc (a : AdjoinRoot (xsPoly e c)) :
    F.xsIsZero z e (F.xsEnc z e c a) = decide (a = 0) := by
  unfold xsIsZero
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h l hl => ?_⟩
  · refine crd_ext (xsBasis_apply e c) fun l hl => ?_
    have h1 := h l hl
    rw [xsEnc, blk_vecEnc _ hl, F.isZero_enc_iff] at h1
    rw [h1]
    simp [crd]
  · rw [xsEnc, blk_vecEnc _ hl, F.isZero_enc_iff, h]
    simp [crd]

/-- The coordinates of `1` as a vector of codes. -/
theorem xsOne_vecEnc : F.xsOne z e = F.vecEnc z (fun l => if l = 0 then 1 else 0) e := by
  refine List.flatMap_congr fun l _ => ?_
  show _ = F.enc z (if l = 0 then 1 else 0)
  split_ifs
  · exact F.one_eq z
  · exact F.zero_eq z

/-- **The inverse on codes computes the inverse**, for `q` irreducible. -/
theorem xsInv_enc (he : 0 < e) (hcs : cs = F.vecEnc z c e) [Fact (Irreducible (xsPoly e c))]
    (a : AdjoinRoot (xsPoly e c)) :
    F.xsInv z e cs (F.xsEnc z e c a) = F.xsEnc z e c a⁻¹ := by
  by_cases ha : a = 0
  · subst ha
    simp only [xsInv, xsIsZero_enc, decide_true, ↓reduceIte, inv_zero, xsZero_eq (c := c)]
  set B := xsBasis e c
  set θ := AdjoinRoot.root (xsPoly e c)
  set A : ℕ → ℕ → F.K z := fun l j => crd B (a * θ ^ j) l
  set y : ℕ → F.K z := fun l => if l = 0 then 1 else 0
  have hsol : Solves A e e (fun j => crd B a⁻¹ j) y :=
    fun l hl => solves_of_mul_eq_one (xsBasis_apply e c) he (mul_inv_cancel₀ ha) l hl
  have hfree : pivAt (gjRun e (e + 1) (augMat A y e)) (e + 1)
      (rowStart (gjRun e (e + 1) (augMat A y e)) e (e + 1)) e =
        rowStart (gjRun e (e + 1) (augMat A y e)) e (e + 1) := by
    by_contra hne
    exact not_solves_of_piv _ _ _ _ hne _ hsol
  have hx := solves_of_free _ _ _ _ hfree
  set x := solveVec (gjRun e (e + 1) (augMat A y e)) e
    (rowStart (gjRun e (e + 1) (augMat A y e)) e (e + 1))
  have hinv : combo θ e x = a⁻¹ := eq_inv_of_mul_eq_one_right
    (mul_combo_of_solves (xsBasis_apply e c) he a fun l hl => hx l hl)
  simp only [xsInv, xsIsZero_enc, decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
  rw [xsMat_enc he hcs, xsOne_vecEnc, F.solveS_enc A y, List.singleton_append,
    List.drop_succ_cons, List.drop_zero]
  refine List.flatMap_congr fun l hl => ?_
  rw [← hinv, crd_combo (xsBasis_apply e c) x (List.mem_range.mp hl)]

end FieldCode

end FPLinearAlgebra
