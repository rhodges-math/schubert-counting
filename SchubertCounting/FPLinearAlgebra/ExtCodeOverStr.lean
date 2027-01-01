module

public import SchubertCounting.FPLinearAlgebra.ExtCodeArith
public import SchubertCounting.FPLinearAlgebra.GaussJordanSolveS

/-!
# String arithmetic for simple extensions of a coded field

Let `F` be a `FPLinearAlgebra.FieldCode` and `q = X^e + c_{e-1} X^(e-1) + ⋯ + c_0` a monic
polynomial over `F.K z`, given by the string `cs` of the codes of `c_0, …, c_{e-1}`. An element of
`F.K z[X]/(q)` is written by its `e` coordinates in the basis `1, θ, …, θ^(e-1)`, each a code of
`F`. This file defines the string operations on such vectors of codes and proves them
polynomial-time; `FPLinearAlgebra.ExtCodeOverEnc` proves what they compute.
* `FieldCode.xsPow`: the coordinates of `θ^k`, by `k` steps of `FieldCode.xsStep`
  (multiplication by `θ`);
* `FieldCode.xsSub`, `FieldCode.xsMul`: difference and product (the product through the
  coordinates of `θ^(i+j)`);
* `FieldCode.xsMat`: the matrix of multiplication by an element;
* `FieldCode.xsInv`: the inverse, by solving the system of multiplication with right side the
  coordinates of `1` (`FieldCode.solveS` over `F`).
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming

namespace FieldCode

variable (F : FieldCode)

/-- Block `l` of width `w z` of the string `x`: coordinate `l`. -/
def blk (z x : List Bool) (l : ℕ) : List Bool := blockOf (F.w z) x l

/-- Multiplication by `θ` on coordinates: coordinate `l` of `θ v` is
`v_{l-1} - v_{e-1} c_l` (with `v_{-1} = 0`). -/
def xsStep (z : List Bool) (e : ℕ) (cs v : List Bool) : List Bool :=
  (List.range e).flatMap fun l => fitTo (F.w z)
    (F.sub z (if l = 0 then F.zero z else F.blk z v (l - 1))
      (F.mul z (F.blk z v (e - 1)) (F.blk z cs l)))

/-- The coordinates of `1`. -/
def xsOne (z : List Bool) (e : ℕ) : List Bool :=
  (List.range e).flatMap fun l => if l = 0 then F.one z else F.zero z

/-- The coordinates of `0`. -/
def xsZero (z : List Bool) (e : ℕ) : List Bool := (List.range e).flatMap fun _ => F.zero z

/-- The coordinates of `θ^k`. -/
def xsPow (z : List Bool) (e : ℕ) (cs : List Bool) (k : ℕ) : List Bool :=
  loopN (fun _ v => F.xsStep z e cs v) k (F.xsOne z e)

/-- The difference on coordinates. -/
def xsSub (z : List Bool) (e : ℕ) (x y : List Bool) : List Bool :=
  (List.range e).flatMap fun l => F.sub z (F.blk z x l) (F.blk z y l)

/-- The product on coordinates: coordinate `l` is `∑_{i,j<e} x_i y_j (θ^(i+j))_l`. -/
def xsMul (z : List Bool) (e : ℕ) (cs x y : List Bool) : List Bool :=
  (List.range e).flatMap fun l => F.sumC z (fun i => F.sumC z (fun j =>
    F.mul z (F.mul z (F.blk z x i) (F.blk z y j)) (F.blk z (F.xsPow z e cs (i + j)) l)) e) e

/-- The matrix of multiplication by `x`: entry `(l, j)` is coordinate `l` of `x θ^j`, that is
`∑_{i<e} x_i (θ^(i+j))_l`. -/
def xsMat (z : List Bool) (e : ℕ) (cs x : List Bool) : List Bool :=
  (List.range (e * e)).flatMap fun t => F.sumC z (fun i =>
    F.mul z (F.blk z x i) (F.blk z (F.xsPow z e cs (i + t % e)) (t / e))) e

/-- The zero test on coordinates. -/
def xsIsZero (z : List Bool) (e : ℕ) (x : List Bool) : Bool :=
  decide (∀ l < e, F.isZero z (F.blk z x l) = true)

/-- The inverse on coordinates: `0` on `0`, otherwise the solution of the system of
multiplication by `x` with right side the coordinates of `1`. -/
def xsInv (z : List Bool) (e : ℕ) (cs x : List Bool) : List Bool :=
  if F.xsIsZero z e x then F.xsZero z e else
    (F.solveS z e e (F.xsMat z e cs x) (F.xsOne z e)).drop 1

/-! ### Lengths -/

/-- One step of the powers has length `e w`. -/
theorem length_xsStep (z : List Bool) (e : ℕ) (cs v : List Bool) :
    (F.xsStep z e cs v).length = e * F.w z :=
  length_flatMap_range_const _ _ _ fun _ => length_fitTo _ _

/-- The coordinates of `1` have length `e w`. -/
theorem length_xsOne (z : List Bool) (e : ℕ) : (F.xsOne z e).length = e * F.w z :=
  length_flatMap_range_const _ _ _ fun l => by
    split_ifs
    · exact F.length_one z
    · exact F.length_zero z

/-! ### Polynomial time -/

variable {Z CS : List Bool → List Bool} {Ee : List Bool → ℕ}

/-- Reading a coordinate is polynomial-time. -/
theorem blk_FP {X : List Bool → List Bool} {L : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hL : UnaryFn L) : (fun q => F.blk (Z q) (X q) (L q)) ∈ FP :=
  blockOf_mem_FP (F.w_unary.comp hZ) hX hL

variable (hZ : Z ∈ FP) (hE : UnaryFn Ee) (hCS : CS ∈ FP)
include hZ hE

include hCS in
/-- One step of the powers is polynomial-time. -/
theorem xsStep_FP {V : List Bool → List Bool} (hV : V ∈ FP) :
    (fun q => F.xsStep (Z q) (Ee q) (CS q) (V q)) ∈ FP := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hV1 : (fun y => V (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hV
  have hC1 : (fun y => CS (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hCS
  have hE1 := hE.comp pairFst_mem_FP
  exact flatMap_range_mem_FP' hE (fitTo_mem_FP (F.w_unary.comp hZ1) (F.sub_FP hZ1
    (FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx (UnaryFn.const 0)) (F.zero_FP' hZ1)
      (F.blk_FP hZ1 hV1 (UnaryFn.idx.sub (UnaryFn.const 1))))
    (F.mul_FP hZ1 (F.blk_FP hZ1 hV1 (hE1.sub (UnaryFn.const 1)))
      (F.blk_FP hZ1 hC1 UnaryFn.idx))))

/-- The coordinates of `1` are polynomial-time. -/
theorem xsOne_FP : (fun q => F.xsOne (Z q) (Ee q)) ∈ FP := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  exact flatMap_range_mem_FP' hE (FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx (UnaryFn.const 0))
    (F.one_FP' hZ1) (F.zero_FP' hZ1))

/-- The coordinates of `0` are polynomial-time. -/
theorem xsZero_FP : (fun q => F.xsZero (Z q) (Ee q)) ∈ FP :=
  flatMap_range_mem_FP' hE (F.zero_FP' (mem_FP_comp pairFst_mem_FP hZ))

include hCS in
/-- The coordinates of the powers of `θ` are polynomial-time. -/
theorem xsPow_FP {Kk : List Bool → ℕ} (hK : UnaryFn Kk) :
    (fun q => F.xsPow (Z q) (Ee q) (CS q) (Kk q)) ∈ FP := by
  have hZ2 : (fun y => Z (pairFst (pairFst y))) ∈ FP := mem_FP_comp ctx₂_mem_FP hZ
  exact loopN_mem_FP (step := fun q _ v => F.xsStep (Z q) (Ee q) (CS q) v)
    (F.xsStep_FP hZ2 (hE.comp ctx₂_mem_FP) (mem_FP_comp ctx₂_mem_FP hCS)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
    (F.xsOne_FP hZ hE) hK (hE.mul (F.w_unary.comp hZ)) (fun _ _ _ _ => F.length_xsStep _ _ _ _)
    fun q => F.length_xsOne _ _

/-- The difference on coordinates is polynomial-time. -/
theorem xsSub_FP {X Y : List Bool → List Bool} (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun q => F.xsSub (Z q) (Ee q) (X q) (Y q)) ∈ FP := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  exact flatMap_range_mem_FP' hE (F.sub_FP hZ1
    (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx)
    (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hY) UnaryFn.idx))

include hCS in
/-- The product on coordinates is polynomial-time. -/
theorem xsMul_FP {X Y : List Bool → List Bool} (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun q => F.xsMul (Z q) (Ee q) (CS q) (X q) (Y q)) ∈ FP := by
  -- contexts: `y₀ = pair q 1^l`, `y₁ = pair y₀ 1^i`, `y₂ = pair y₁ 1^j`
  have c3 : (fun y : List Bool => pairFst (pairFst (pairFst y))) ∈ FP :=
    mem_FP_comp ctx₂_mem_FP pairFst_mem_FP
  have hZ3 := mem_FP_comp c3 hZ
  have hl : UnaryFn fun y : List Bool => (pairSnd (pairFst (pairFst y))).length :=
    UnaryFn.length (mem_FP_comp ctx₂_mem_FP pairSnd_mem_FP)
  have hterm : (fun y => F.mul (Z (pairFst (pairFst (pairFst y))))
      (F.mul (Z (pairFst (pairFst (pairFst y))))
        (F.blk (Z (pairFst (pairFst (pairFst y)))) (X (pairFst (pairFst (pairFst y))))
          (pairSnd (pairFst y)).length)
        (F.blk (Z (pairFst (pairFst (pairFst y)))) (Y (pairFst (pairFst (pairFst y))))
          (pairSnd y).length))
      (F.blk (Z (pairFst (pairFst (pairFst y))))
        (F.xsPow (Z (pairFst (pairFst (pairFst y)))) (Ee (pairFst (pairFst (pairFst y))))
          (CS (pairFst (pairFst (pairFst y))))
          ((pairSnd (pairFst y)).length + (pairSnd y).length))
        (pairSnd (pairFst (pairFst y))).length)) ∈ FP :=
    F.mul_FP hZ3 (F.mul_FP hZ3 (F.blk_FP hZ3 (mem_FP_comp c3 hX) UnaryFn.idxOuter)
        (F.blk_FP hZ3 (mem_FP_comp c3 hY) UnaryFn.idx))
      (F.blk_FP hZ3 (F.xsPow_FP hZ3 (hE.comp c3) (mem_FP_comp c3 hCS)
        (UnaryFn.idxOuter.add UnaryFn.idx)) hl)
  have hinner := F.sumC_FP (Z := fun y₁ => Z (pairFst (pairFst y₁)))
    (Kk := fun y₁ => Ee (pairFst (pairFst y₁)))
    (g := fun y₁ j => F.mul (Z (pairFst (pairFst y₁)))
      (F.mul (Z (pairFst (pairFst y₁)))
        (F.blk (Z (pairFst (pairFst y₁))) (X (pairFst (pairFst y₁))) (pairSnd y₁).length)
        (F.blk (Z (pairFst (pairFst y₁))) (Y (pairFst (pairFst y₁))) j))
      (F.blk (Z (pairFst (pairFst y₁)))
        (F.xsPow (Z (pairFst (pairFst y₁))) (Ee (pairFst (pairFst y₁)))
          (CS (pairFst (pairFst y₁))) ((pairSnd y₁).length + j))
        (pairSnd (pairFst y₁)).length))
    (mem_FP_comp ctx₂_mem_FP hZ) (hE.comp ctx₂_mem_FP) hterm
  have houter := F.sumC_FP (Z := fun y₀ => Z (pairFst y₀)) (Kk := fun y₀ => Ee (pairFst y₀))
    (g := fun y₀ i => F.sumC (Z (pairFst y₀)) (fun j => F.mul (Z (pairFst y₀))
      (F.mul (Z (pairFst y₀)) (F.blk (Z (pairFst y₀)) (X (pairFst y₀)) i)
        (F.blk (Z (pairFst y₀)) (Y (pairFst y₀)) j))
      (F.blk (Z (pairFst y₀)) (F.xsPow (Z (pairFst y₀)) (Ee (pairFst y₀)) (CS (pairFst y₀))
        (i + j)) (pairSnd y₀).length)) (Ee (pairFst y₀)))
    (mem_FP_comp pairFst_mem_FP hZ) (hE.comp pairFst_mem_FP) hinner
  exact flatMap_range_mem_FP' hE houter

include hCS in
/-- The matrix of multiplication is polynomial-time. -/
theorem xsMat_FP {X : List Bool → List Bool} (hX : X ∈ FP) :
    (fun q => F.xsMat (Z q) (Ee q) (CS q) (X q)) ∈ FP := by
  have hZ2 : (fun y => Z (pairFst (pairFst y))) ∈ FP := mem_FP_comp ctx₂_mem_FP hZ
  have he2 := hE.comp ctx₂_mem_FP
  have hterm : (fun y => F.mul (Z (pairFst (pairFst y)))
      (F.blk (Z (pairFst (pairFst y))) (X (pairFst (pairFst y))) (pairSnd y).length)
      (F.blk (Z (pairFst (pairFst y)))
        (F.xsPow (Z (pairFst (pairFst y))) (Ee (pairFst (pairFst y))) (CS (pairFst (pairFst y)))
          ((pairSnd y).length + (pairSnd (pairFst y)).length % Ee (pairFst (pairFst y))))
        ((pairSnd (pairFst y)).length / Ee (pairFst (pairFst y))))) ∈ FP :=
    F.mul_FP hZ2 (F.blk_FP hZ2 (mem_FP_comp ctx₂_mem_FP hX) UnaryFn.idx)
      (F.blk_FP hZ2 (F.xsPow_FP hZ2 he2 (mem_FP_comp ctx₂_mem_FP hCS)
        (UnaryFn.idx.add (UnaryFn.idxOuter.mod he2))) (UnaryFn.idxOuter.div he2))
  have hsum := F.sumC_FP (Z := fun y₀ => Z (pairFst y₀)) (Kk := fun y₀ => Ee (pairFst y₀))
    (g := fun y₀ i => F.mul (Z (pairFst y₀)) (F.blk (Z (pairFst y₀)) (X (pairFst y₀)) i)
      (F.blk (Z (pairFst y₀)) (F.xsPow (Z (pairFst y₀)) (Ee (pairFst y₀)) (CS (pairFst y₀))
        (i + (pairSnd y₀).length % Ee (pairFst y₀))) ((pairSnd y₀).length / Ee (pairFst y₀))))
    (mem_FP_comp pairFst_mem_FP hZ) (hE.comp pairFst_mem_FP) hterm
  exact flatMap_range_mem_FP' (hE.mul hE) hsum

/-- The zero test on coordinates is a polynomial-time predicate. -/
theorem xsIsZero_pred {X : List Bool → List Bool} (hX : X ∈ FP) :
    FPPred fun q => F.xsIsZero (Z q) (Ee q) (X q) = true := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  refine (fpPred_forall_bool (g := fun q l => F.isZero (Z q) (F.blk (Z q) (X q) l)) hE
    (F.isZero_FP hZ1 (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx))).of_iff
    fun q => ?_
  simp only [xsIsZero, decide_eq_true_eq]

/-- The zero test on coordinates is polynomial-time. -/
theorem xsIsZero_FP {X : List Bool → List Bool} (hX : X ∈ FP) :
    (fun q => [F.xsIsZero (Z q) (Ee q) (X q)]) ∈ FP :=
  mem_FP_of_eq (F.xsIsZero_pred hZ hE hX).flag_mem_FP fun q => by simp

include hCS in
/-- The inverse on coordinates is polynomial-time. -/
theorem xsInv_FP {X : List Bool → List Bool} (hX : X ∈ FP) :
    (fun q => F.xsInv (Z q) (Ee q) (CS q) (X q)) ∈ FP :=
  FPPred.ite_mem_FP (F.xsIsZero_pred hZ hE hX) (F.xsZero_FP hZ hE)
    (drop_mem_FP (F.solveS_FP hZ (F.xsMat_FP hZ hE hCS hX) (F.xsOne_FP hZ hE) hE hE)
      (UnaryFn.const 1))

end FieldCode

end FPLinearAlgebra
