module

public import SchubertCounting.FPLinearAlgebra.ZModCode
public import SchubertCounting.FPLinearAlgebra.GaussJordanSolveS

/-!
# String arithmetic for the fields `𝔽_p[X]/(q)`

An element of `𝔽_p[X]/(q)`, `q = X^e + c_{e-1} X^(e-1) + ⋯ + c_0`, is written by its `e`
coordinates in the basis `1, θ, …, θ^(e-1)`, each as a unary code of width `p`
(`FPLinearAlgebra.ucode`). This file defines the string operations and proves them
polynomial-time; `FPLinearAlgebra.ExtCode` proves what they compute.
* `FPLinearAlgebra.powT`: the coordinates of `θ^k`, by `k` steps of `FPLinearAlgebra.tStep`;
* `FPLinearAlgebra.subS`, `FPLinearAlgebra.mulS`: difference and product (the product through
  the coordinates of `θ^(i+j)`);
* `FPLinearAlgebra.maS`: the matrix of multiplication by an element, whose system with right
  side the coordinates of `1` gives the inverse.
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming

/-- The value of coordinate `l` of the code `x`. -/
def cv (p : ℕ) (x : List Bool) (l : ℕ) : ℕ := uval (blockOf p x l)

/-- One step of the coordinates of the powers of `θ`: multiplication by `θ`. -/
def tStep (p e : ℕ) (c : ℕ → ℕ) (v : List Bool) : List Bool :=
  (List.range e).flatMap fun l =>
    ucode p (((if l = 0 then 0 else cv p v (l - 1)) + (p - cv p v (e - 1) * c l % p)) % p)

/-- The coordinates of `1`. -/
def oneVecS (p e : ℕ) : List Bool :=
  (List.range e).flatMap fun l => ucode p (if l = 0 then 1 % p else 0)

/-- The coordinates of `0`. -/
def zeroVecS (p e : ℕ) : List Bool := (List.range e).flatMap fun _ => ucode p 0

/-- The coordinates of `θ^k`. -/
def powT (p e : ℕ) (c : ℕ → ℕ) (k : ℕ) : List Bool :=
  loopN (fun _ v => tStep p e c v) k (oneVecS p e)

/-- The difference on coordinates. -/
def subS (p e : ℕ) (x y : List Bool) : List Bool :=
  (List.range e).flatMap fun l => ucode p ((cv p x l + (p - cv p y l)) % p)

/-- The product on coordinates. -/
def mulS (p e : ℕ) (c : ℕ → ℕ) (x y : List Bool) : List Bool :=
  (List.range e).flatMap fun l => ucode p ((∑ i ∈ Finset.range e, ∑ j ∈ Finset.range e,
    cv p x i * cv p y j * cv p (powT p e c (i + j)) l) % p)

/-- The matrix of multiplication by `x`: entry `(l, j)` is coordinate `l` of `x θ^j`. -/
def maS (p e : ℕ) (c : ℕ → ℕ) (x : List Bool) : List Bool :=
  (List.range (e * e)).flatMap fun t => ucode p ((∑ i ∈ Finset.range e,
    cv p x i * cv p (powT p e c (i + t % e)) (t / e)) % p)

/-- The zero test on coordinates. -/
def isZeroS (p e : ℕ) (x : List Bool) : Bool := decide (∀ l < e, cv p x l = 0)

/-! ### Lengths -/

/-- A unary code of a reduced value has width `p`. -/
theorem length_ucode_mod {p : ℕ} (hp : 0 < p) (x : ℕ) : (ucode p (x % p)).length = p :=
  length_ucode (Nat.mod_lt _ hp).le

/-- One power step keeps the length `e p`. -/
theorem length_tStep {p : ℕ} (hp : 0 < p) (e : ℕ) (c : ℕ → ℕ) (v : List Bool) :
    (tStep p e c v).length = e * p :=
  length_flatMap_range_const _ _ _ fun _ => length_ucode_mod hp _

/-- The coordinates of `1` have length `e p`. -/
theorem length_oneVecS {p : ℕ} (hp : 0 < p) (e : ℕ) : (oneVecS p e).length = e * p :=
  length_flatMap_range_const _ _ _ fun l => length_ucode (by
    split_ifs
    · exact (Nat.mod_le 1 p).trans hp
    · exact Nat.zero_le p)

/-! ### Polynomial time -/

/-- Sums over a polynomial-time range of polynomial-time numbers. -/
theorem unary_sum' {n : List Bool → ℕ} {f : List Bool → ℕ → ℕ} (hn : UnaryFn n)
    (hf : UnaryFn fun y => f (pairFst y) (pairSnd y).length) :
    UnaryFn fun z => ∑ i ∈ Finset.range (n z), f z i :=
  (UnaryFn.sum hn hf).of_eq fun z => Finset.sum_congr rfl fun i _ => by
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Coordinate values of polynomial-time codes are polynomial-time numbers. -/
theorem cv_unary {Pp L : List Bool → ℕ} {X : List Bool → List Bool} (hP : UnaryFn Pp)
    (hX : X ∈ FP) (hL : UnaryFn L) : UnaryFn fun q => cv (Pp q) (X q) (L q) :=
  uval_unary (blockOf_mem_FP hP hX hL)

/-- A coefficient family read through a polynomial-time context. -/
theorem coef_unary {c : List Bool → ℕ → ℕ} (hc : UnaryFn fun y => c (pairFst y) (pairSnd y).length)
    {Q : List Bool → List Bool} {L : List Bool → ℕ} (hQ : Q ∈ FP) (hL : UnaryFn L) :
    UnaryFn fun q => c (Q q) (L q) :=
  (hc.comp (mem_FP_pair hQ (hL.replicate_mem_FP true))).of_eq fun q => by
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

variable {Pp Ee : List Bool → ℕ} {c : List Bool → ℕ → ℕ} (hP : UnaryFn Pp) (hE : UnaryFn Ee)
  (hc : UnaryFn fun y => c (pairFst y) (pairSnd y).length)
include hP hE hc

/-- One power step is polynomial-time. -/
theorem tStep_FP {Q V : List Bool → List Bool} (hQ : Q ∈ FP) (hV : V ∈ FP) :
    (fun q => tStep (Pp (Q q)) (Ee (Q q)) (c (Q q)) (V q)) ∈ FP := by
  have hQ1 : (fun y => Q (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hQ
  have hV1 : (fun y => V (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hV
  have hp1 := hP.comp hQ1
  have he1 := hE.comp hQ1
  have hprev : UnaryFn fun y => if (pairSnd y).length = 0 then 0
      else cv (Pp (Q (pairFst y))) (V (pairFst y)) ((pairSnd y).length - 1) :=
    UnaryFn.ite (FPPred.eq UnaryFn.idx (UnaryFn.const 0)) (UnaryFn.const 0)
      (cv_unary hp1 hV1 (UnaryFn.idx.sub (UnaryFn.const 1)))
  have hlast := cv_unary hp1 hV1 (he1.sub (UnaryFn.const 1))
  have hcl := coef_unary hc hQ1 UnaryFn.idx
  exact flatMap_range_mem_FP' (hE.comp hQ) (ucode_FP hp1
    ((hprev.add (hp1.sub ((hlast.mul hcl).mod hp1))).mod hp1))

omit hc in
/-- The coordinates of `1` are polynomial-time. -/
theorem oneVecS_FP {Q : List Bool → List Bool} (hQ : Q ∈ FP) :
    (fun q => oneVecS (Pp (Q q)) (Ee (Q q))) ∈ FP := by
  have hp := hP.comp hQ
  exact flatMap_range_mem_FP' (hE.comp hQ) (ucode_FP (hp.comp pairFst_mem_FP)
    (UnaryFn.ite (FPPred.eq UnaryFn.idx (UnaryFn.const 0))
      ((UnaryFn.const 1).mod (hp.comp pairFst_mem_FP)) (UnaryFn.const 0)))

omit hc in
/-- The coordinates of `0` are polynomial-time. -/
theorem zeroVecS_FP {Q : List Bool → List Bool} (hQ : Q ∈ FP) :
    (fun q => zeroVecS (Pp (Q q)) (Ee (Q q))) ∈ FP :=
  flatMap_range_mem_FP' (hE.comp hQ) (ucode_FP ((hP.comp hQ).comp pairFst_mem_FP)
    (UnaryFn.const 0))

/-- The coordinates of the powers of `θ` are polynomial-time. -/
theorem powT_FP (hpos : ∀ q, 0 < Pp q) {Q : List Bool → List Bool} {K : List Bool → ℕ}
    (hQ : Q ∈ FP) (hK : UnaryFn K) :
    (fun q => powT (Pp (Q q)) (Ee (Q q)) (c (Q q)) (K q)) ∈ FP := by
  have hQ2 : (fun y => Q (pairFst (pairFst y))) ∈ FP := mem_FP_comp ctx₂_mem_FP hQ
  have hp := hP.comp hQ
  refine loopN_mem_FP (step := fun q _ v => tStep (Pp (Q q)) (Ee (Q q)) (c (Q q)) v)
    (tStep_FP hP hE hc hQ2 (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)) ?_ hK
    ((hE.comp hQ).mul hp) (fun q _ _ _ => length_tStep (hpos (Q q)) _ _ _)
    (fun q => length_oneVecS (hpos (Q q)) _)
  exact oneVecS_FP hP hE hQ

omit hc in
/-- The difference on coordinates is polynomial-time. -/
theorem subS_FP {Q X Y : List Bool → List Bool} (hQ : Q ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun q => subS (Pp (Q q)) (Ee (Q q)) (X q) (Y q)) ∈ FP := by
  have hp1 := hP.comp (mem_FP_comp pairFst_mem_FP hQ)
  exact flatMap_range_mem_FP' (hE.comp hQ) (ucode_FP hp1 (((cv_unary hp1
    (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx).add (hp1.sub (cv_unary hp1
      (mem_FP_comp pairFst_mem_FP hY) UnaryFn.idx))).mod hp1))

/-- The product on coordinates is polynomial-time. -/
theorem mulS_FP (hpos : ∀ q, 0 < Pp q) {Q X Y : List Bool → List Bool} (hQ : Q ∈ FP)
    (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun q => mulS (Pp (Q q)) (Ee (Q q)) (c (Q q)) (X q) (Y q)) ∈ FP := by
  -- contexts: `y₀ = pair q 1^l`, `y₁ = pair y₀ 1^i`, `y₂ = pair y₁ 1^j`
  have c1 : (fun y : List Bool => pairFst y) ∈ FP := pairFst_mem_FP
  have c3 : (fun y : List Bool => pairFst (pairFst (pairFst y))) ∈ FP :=
    mem_FP_comp ctx₂_mem_FP pairFst_mem_FP
  have hQ3 : (fun y => Q (pairFst (pairFst (pairFst y)))) ∈ FP := mem_FP_comp c3 hQ
  have hp3 := hP.comp hQ3
  have hl : UnaryFn fun y : List Bool => (pairSnd (pairFst (pairFst y))).length :=
    UnaryFn.length (mem_FP_comp ctx₂_mem_FP pairSnd_mem_FP)
  have hterm : UnaryFn fun y => cv (Pp (Q (pairFst (pairFst (pairFst y)))))
      (X (pairFst (pairFst (pairFst y)))) (pairSnd (pairFst y)).length *
      cv (Pp (Q (pairFst (pairFst (pairFst y))))) (Y (pairFst (pairFst (pairFst y))))
        (pairSnd y).length *
      cv (Pp (Q (pairFst (pairFst (pairFst y))))) (powT (Pp (Q (pairFst (pairFst (pairFst y)))))
        (Ee (Q (pairFst (pairFst (pairFst y))))) (c (Q (pairFst (pairFst (pairFst y)))))
        ((pairSnd (pairFst y)).length + (pairSnd y).length))
        (pairSnd (pairFst (pairFst y))).length :=
    ((cv_unary hp3 (mem_FP_comp c3 hX) UnaryFn.idxOuter).mul
      (cv_unary hp3 (mem_FP_comp c3 hY) UnaryFn.idx)).mul
      (cv_unary hp3 (powT_FP hP hE hc hpos hQ3 (UnaryFn.idxOuter.add UnaryFn.idx)) hl)
  have hinner := unary_sum' (f := fun y₁ j => cv (Pp (Q (pairFst (pairFst y₁))))
      (X (pairFst (pairFst y₁))) (pairSnd y₁).length *
      cv (Pp (Q (pairFst (pairFst y₁)))) (Y (pairFst (pairFst y₁))) j *
      cv (Pp (Q (pairFst (pairFst y₁)))) (powT (Pp (Q (pairFst (pairFst y₁))))
        (Ee (Q (pairFst (pairFst y₁)))) (c (Q (pairFst (pairFst y₁))))
        ((pairSnd y₁).length + j)) (pairSnd (pairFst y₁)).length)
    (hE.comp (mem_FP_comp ctx₂_mem_FP hQ)) hterm
  have houter := unary_sum' (f := fun y₀ i => ∑ j ∈ Finset.range (Ee (Q (pairFst y₀))),
      cv (Pp (Q (pairFst y₀))) (X (pairFst y₀)) i * cv (Pp (Q (pairFst y₀))) (Y (pairFst y₀)) j *
      cv (Pp (Q (pairFst y₀))) (powT (Pp (Q (pairFst y₀))) (Ee (Q (pairFst y₀)))
        (c (Q (pairFst y₀))) (i + j)) (pairSnd y₀).length)
    (hE.comp (mem_FP_comp c1 hQ)) hinner
  have hp1 := hP.comp (mem_FP_comp c1 hQ)
  exact flatMap_range_mem_FP' (hE.comp hQ) (ucode_FP hp1 (houter.mod hp1))

/-- The matrix of multiplication is polynomial-time. -/
theorem maS_FP (hpos : ∀ q, 0 < Pp q) {Q X : List Bool → List Bool} (hQ : Q ∈ FP)
    (hX : X ∈ FP) : (fun q => maS (Pp (Q q)) (Ee (Q q)) (c (Q q)) (X q)) ∈ FP := by
  have hQ2 : (fun y => Q (pairFst (pairFst y))) ∈ FP := mem_FP_comp ctx₂_mem_FP hQ
  have hp2 := hP.comp hQ2
  have he2 := hE.comp hQ2
  have hterm : UnaryFn fun y => cv (Pp (Q (pairFst (pairFst y)))) (X (pairFst (pairFst y)))
      (pairSnd y).length * cv (Pp (Q (pairFst (pairFst y)))) (powT (Pp (Q (pairFst (pairFst y))))
        (Ee (Q (pairFst (pairFst y)))) (c (Q (pairFst (pairFst y))))
        ((pairSnd y).length + (pairSnd (pairFst y)).length % Ee (Q (pairFst (pairFst y)))))
        ((pairSnd (pairFst y)).length / Ee (Q (pairFst (pairFst y)))) :=
    (cv_unary hp2 (mem_FP_comp ctx₂_mem_FP hX) UnaryFn.idx).mul (cv_unary hp2
      (powT_FP hP hE hc hpos hQ2 (UnaryFn.idx.add (UnaryFn.idxOuter.mod he2)))
      (UnaryFn.idxOuter.div he2))
  have hsum := unary_sum' (f := fun y₀ i => cv (Pp (Q (pairFst y₀))) (X (pairFst y₀)) i *
      cv (Pp (Q (pairFst y₀))) (powT (Pp (Q (pairFst y₀))) (Ee (Q (pairFst y₀)))
        (c (Q (pairFst y₀))) (i + (pairSnd y₀).length % Ee (Q (pairFst y₀))))
        ((pairSnd y₀).length / Ee (Q (pairFst y₀))))
    (hE.comp (mem_FP_comp pairFst_mem_FP hQ)) hterm
  have hp1 := hP.comp (mem_FP_comp pairFst_mem_FP hQ)
  exact flatMap_range_mem_FP' ((hE.comp hQ).mul (hE.comp hQ)) (ucode_FP hp1 (hsum.mod hp1))

omit hc in
/-- The zero test on coordinates is a polynomial-time predicate. -/
theorem isZeroS_pred {Q X : List Bool → List Bool} (hQ : Q ∈ FP) (hX : X ∈ FP) :
    FPPred fun q => isZeroS (Pp (Q q)) (Ee (Q q)) (X q) = true := by
  have hp1 := hP.comp (mem_FP_comp pairFst_mem_FP hQ)
  have h := FPPred.forall_lt (hE.comp hQ) (FPPred.eq (cv_unary hp1
    (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx) (UnaryFn.const 0))
  exact h.of_iff fun q => by
    simp only [isZeroS, decide_eq_true_eq, Function.comp_apply, pairFst_pair, pairSnd_pair,
      List.length_replicate]

omit hc in
/-- The zero test on coordinates is polynomial-time. -/
theorem isZeroS_FP {Q X : List Bool → List Bool} (hQ : Q ∈ FP) (hX : X ∈ FP) :
    (fun q => [isZeroS (Pp (Q q)) (Ee (Q q)) (X q)]) ∈ FP :=
  mem_FP_of_eq (isZeroS_pred hP hE hQ hX).flag_mem_FP fun q => by simp

end FPLinearAlgebra
