module

public import SchubertCounting.FPFields.TabBasis
public import SchubertCounting.FPLinearAlgebra.ExtCodeEnc

/-!
# Arithmetic on coordinates through structure constants

An element of an algebra `R` over `𝔽_p` with a basis `b` of size `N` is written by its `N`
coordinates, each a unary code of width `p` (`FPFields.eltEnc`); the structure constants of `b`
are written as `N³` such codes (`FPFields.tabEnc`). This file gives the string operations and
proves what they compute:
* `FPFields.tmul`: the product (`FPFields.tmul_enc`);
* `FPFields.tmat`: the matrix of multiplication by an element (`FPFields.tmat_enc`);
* `FPFields.tpow`: powers with an exponent given in unary (`FPFields.tpow_enc`);
* `FPFields.tfrob`: the `k`-fold iterate of the `p`-th power map (`FPFields.tfrob_enc`).
-/

@[expose] public section

namespace FPFields

open Complexity LinearProgramming FPLinearAlgebra Finset

variable {R : Type*} [CommRing R] {p N : ℕ} [Algebra (ZMod p) R]

/-- The code of an element: its `N` coordinates, unary codes of width `p`. -/
noncomputable def eltEnc (p : ℕ) [Algebra (ZMod p) R] (b : Module.Basis (Fin N) (ZMod p) R)
    (x : R) : List Bool :=
  (List.range N).flatMap fun i => ucode p (crd b x i).val

/-- The code of a table of structure constants, entry `(i, j, k)` at position `(i N + j) N + k`. -/
def tabEnc (p N : ℕ) (T : ℕ → ℕ → ℕ → ZMod p) : List Bool :=
  (List.range (N * N * N)).flatMap fun t => ucode p (T (t / N / N) (t / N % N) (t % N)).val

/-- The value of entry `(i, j, k)` of a table code. -/
def tv (p N : ℕ) (t : List Bool) (i j k : ℕ) : ℕ := cv p t ((i * N + j) * N + k)

/-- The product on codes. -/
def tmul (p N : ℕ) (t x y : List Bool) : List Bool :=
  (List.range N).flatMap fun k => ucode p ((∑ i ∈ range N, ∑ j ∈ range N,
    cv p x i * cv p y j * tv p N t i j k) % p)

/-- The matrix of multiplication by `x`: entry `(l, j)` is coordinate `l` of `x bⱼ`. -/
def tmat (p N : ℕ) (t x : List Bool) : List Bool :=
  (List.range (N * N)).flatMap fun s => ucode p ((∑ i ∈ range N,
    cv p x i * tv p N t i (s % N) (s / N)) % p)

/-- The power `x^m` on codes, by `m` products. -/
def tpow (p N : ℕ) (t x : List Bool) (m : ℕ) : List Bool :=
  loopN (fun _ y => tmul p N t y x) m (oneVecS p N)

/-- The `k`-fold iterate of the `p`-th power map on codes. -/
def tfrob (p N : ℕ) (t x : List Bool) (k : ℕ) : List Bool :=
  loopN (fun _ y => tpow p N t y p) k (fitTo (N * p) x)

/-! ### Lengths and reading -/

/-- An element code over a basis of size `N` has length `N * p`. -/
theorem length_eltEnc (b : Module.Basis (Fin N) (ZMod p) R) [NeZero p] (x : R) :
    (eltEnc p b x).length = N * p :=
  length_flatMap_range_const _ _ _ fun _ => length_ucode (ZMod.val_lt _).le

/-- Reading a coordinate of a code. -/
theorem cv_eltEnc (b : Module.Basis (Fin N) (ZMod p) R) [NeZero p] (x : R) {i : ℕ}
    (hi : i < N) : cv p (eltEnc p b x) i = (crd b x i).val := by
  rw [cv, eltEnc, blockOf_flatMap (fun _ => length_ucode (ZMod.val_lt _).le) _ _ hi,
    uval_ucode]

/-- The row-major position of a table entry. -/
theorem tpos_div_mod {i j k : ℕ} (hj : j < N) (hk : k < N) :
    ((i * N + j) * N + k) / N / N = i ∧ ((i * N + j) * N + k) / N % N = j ∧
      ((i * N + j) * N + k) % N = k := by
  have h1 := FieldCode.div_mod_pos (a := i * N + j) hk
  have h2 := FieldCode.div_mod_pos (a := i) hj
  rw [h1.1, h2.1, h2.2, h1.2]
  exact ⟨rfl, rfl, rfl⟩

/-- Reading an entry of a table code. -/
theorem tv_tabEnc [NeZero p] (T : ℕ → ℕ → ℕ → ZMod p) {i j k : ℕ} (hi : i < N) (hj : j < N)
    (hk : k < N) : tv p N (tabEnc p N T) i j k = (T i j k).val := by
  have hpos : (i * N + j) * N + k < N * N * N := by
    have : i * N + j < N * N := by nlinarith
    nlinarith
  rw [tv, cv, tabEnc, blockOf_flatMap (fun _ => length_ucode (ZMod.val_lt _).le) _ _ hpos,
    uval_ucode, (tpos_div_mod hj hk).1, (tpos_div_mod hj hk).2.1, (tpos_div_mod hj hk).2.2]

/-- A product has length `N p`. -/
theorem length_tmul (hp : 0 < p) (t x y : List Bool) : (tmul p N t x y).length = N * p :=
  length_flatMap_range_const _ _ _ fun _ => length_ucode_mod hp _

/-- A power has length `N p`. -/
theorem length_tpow (hp : 0 < p) (t x : List Bool) (m : ℕ) : (tpow p N t x m).length = N * p :=
  length_loopN (fun _ _ _ => length_tmul hp _ _ _) (length_oneVecS hp N) m

/-! ### What the operations compute -/

variable [NeZero p] (b : Module.Basis (Fin N) (ZMod p) R)

/-- **Products on codes.** -/
theorem tmul_enc (x y : R) :
    tmul p N (tabEnc p N (tabOf b)) (eltEnc p b x) (eltEnc p b y) = eltEnc p b (x * y) := by
  refine List.flatMap_congr fun k hk => ?_
  have hk' := List.mem_range.mp hk
  have hs : ∑ i ∈ range N, ∑ j ∈ range N, cv p (eltEnc p b x) i * cv p (eltEnc p b y) j *
      tv p N (tabEnc p N (tabOf b)) i j k = ∑ i ∈ range N, ∑ j ∈ range N,
        ((crd b x i).val * (crd b y j).val * (tabOf b i j k).val) :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      rw [cv_eltEnc b x (Finset.mem_range.mp hi), cv_eltEnc b y (Finset.mem_range.mp hj),
        tv_tabEnc _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hk']
  rw [hs, crd_mul_tab, ← ZMod.val_natCast]
  congr 2
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-- **The matrix of multiplication on codes**: entry `(l, j)` is coordinate `l` of `x bⱼ`. -/
theorem tmat_enc (x : R) :
    tmat p N (tabEnc p N (tabOf b)) (eltEnc p b x) = (List.range (N * N)).flatMap fun s =>
      ucode p (crd b (x * bv b (s % N)) (s / N)).val := by
  refine List.flatMap_congr fun s hs => ?_
  have hs' := List.mem_range.mp hs
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hs'; omega
    · exact h
  have hm : s % N < N := Nat.mod_lt _ hN
  have hd : s / N < N := Nat.div_lt_of_lt_mul hs'
  have hsum : ∑ i ∈ range N, cv p (eltEnc p b x) i * tv p N (tabEnc p N (tabOf b)) i (s % N)
      (s / N) = ∑ i ∈ range N, ((crd b x i).val * (tabOf b i (s % N) (s / N)).val) :=
    Finset.sum_congr rfl fun i hi => by
      rw [cv_eltEnc b x (Finset.mem_range.mp hi), tv_tabEnc _ (Finset.mem_range.mp hi) hm hd]
  rw [hsum, crd_mul_bv b x hm, ← ZMod.val_natCast]
  congr 2
  push_cast
  simp only [ZMod.natCast_zmod_val]

omit [NeZero p] in
/-- The code of `1` when `1` is basis vector `0`. -/
theorem oneVecS_eltEnc (hN : 0 < N) (h1 : bv b 0 = 1) : oneVecS p N = eltEnc p b 1 := by
  refine List.flatMap_congr fun l _ => ?_
  rw [crd_one_of b hN h1]
  split_ifs
  · rw [ZMod.val_one_eq_one_mod]
  · rw [ZMod.val_zero]

omit [NeZero p] in
/-- The code of `0`. -/
theorem zeroVecS_eltEnc : zeroVecS p N = eltEnc p b 0 := by
  refine List.flatMap_congr fun l _ => ?_
  have : crd b (0 : R) l = 0 := by unfold crd; split_ifs <;> simp
  rw [this, ZMod.val_zero]

/-- **Differences on codes.** -/
theorem subS_eltEnc (x y : R) : subS p N (eltEnc p b x) (eltEnc p b y) = eltEnc p b (x - y) := by
  refine List.flatMap_congr fun l hl => ?_
  have hl' := List.mem_range.mp hl
  rw [cv_eltEnc b x hl', cv_eltEnc b y hl', crd_sub, val_sub_eq]

/-- **The zero test on codes.** -/
theorem isZeroS_eltEnc [DecidableEq R] (x : R) : isZeroS p N (eltEnc p b x) = decide (x = 0) := by
  unfold isZeroS
  have h0 : ∀ l, crd b (0 : R) l = 0 := fun l => by unfold crd; split_ifs <;> simp
  refine decide_eq_decide.mpr ⟨fun h => eq_of_crd b fun l hl => ?_, fun h l hl => ?_⟩
  · have h1 := h l hl
    rw [cv_eltEnc b x hl, ZMod.val_eq_zero] at h1
    rw [h1, h0]
  · rw [cv_eltEnc b x hl, h, h0, ZMod.val_zero]

/-- **Powers on codes.** -/
theorem tpow_enc (hN : 0 < N) (h1 : bv b 0 = 1) (x : R) (m : ℕ) :
    tpow p N (tabEnc p N (tabOf b)) (eltEnc p b x) m = eltEnc p b (x ^ m) := by
  induction m with
  | zero => rw [pow_zero, ← oneVecS_eltEnc b hN h1]; rfl
  | succ m ih => rw [tpow, loopN_succ, ← tpow, ih, tmul_enc, pow_succ]

/-- **Iterated `p`-th powers on codes.** -/
theorem tfrob_enc (hN : 0 < N) (h1 : bv b 0 = 1) (x : R) (k : ℕ) :
    tfrob p N (tabEnc p N (tabOf b)) (eltEnc p b x) k = eltEnc p b (x ^ p ^ k) := by
  induction k with
  | zero => rw [tfrob, loopN_zero, fitTo_of_length (length_eltEnc b x), pow_zero, pow_one]
  | succ k ih => rw [tfrob, loopN_succ, ← tfrob, ih, tpow_enc b hN h1, pow_succ, pow_mul]

/-! ### Polynomial time -/

variable {Pp Nn : List Bool → ℕ} (hP : UnaryFn Pp) (hN : UnaryFn Nn)
include hP hN

omit [NeZero p] in
/-- Reading a table entry at polynomial-time indices is polynomial-time. -/
theorem tv_unary {T : List Bool → List Bool} {I J K : List Bool → ℕ} (hT : T ∈ FP)
    (hI : UnaryFn I) (hJ : UnaryFn J) (hK : UnaryFn K) :
    UnaryFn fun q => tv (Pp q) (Nn q) (T q) (I q) (J q) (K q) :=
  cv_unary hP hT (((hI.mul hN).add hJ).mul hN |>.add hK)

omit [NeZero p] in
/-- **Products on codes are polynomial-time.** -/
theorem tmul_FP {T X Y : List Bool → List Bool} (hT : T ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun q => tmul (Pp q) (Nn q) (T q) (X q) (Y q)) ∈ FP := by
  have c3 : (fun y : List Bool => pairFst (pairFst (pairFst y))) ∈ FP :=
    mem_FP_comp ctx₂_mem_FP pairFst_mem_FP
  have hp3 := hP.comp c3
  have hn3 := hN.comp c3
  have hl : UnaryFn fun y : List Bool => (pairSnd (pairFst (pairFst y))).length :=
    UnaryFn.length (mem_FP_comp ctx₂_mem_FP pairSnd_mem_FP)
  have hterm := ((cv_unary hp3 (mem_FP_comp c3 hX) UnaryFn.idxOuter).mul
      (cv_unary hp3 (mem_FP_comp c3 hY) UnaryFn.idx)).mul
      (tv_unary hp3 hn3 (mem_FP_comp c3 hT) UnaryFn.idxOuter UnaryFn.idx hl)
  have hinner := unary_sum' (f := fun y₁ j => cv (Pp (pairFst (pairFst y₁)))
      (X (pairFst (pairFst y₁))) (pairSnd y₁).length *
      cv (Pp (pairFst (pairFst y₁))) (Y (pairFst (pairFst y₁))) j *
      tv (Pp (pairFst (pairFst y₁))) (Nn (pairFst (pairFst y₁))) (T (pairFst (pairFst y₁)))
        (pairSnd y₁).length j (pairSnd (pairFst y₁)).length)
    (hN.comp ctx₂_mem_FP) hterm
  have houter := unary_sum' (f := fun y₀ i => ∑ j ∈ range (Nn (pairFst y₀)),
      cv (Pp (pairFst y₀)) (X (pairFst y₀)) i * cv (Pp (pairFst y₀)) (Y (pairFst y₀)) j *
      tv (Pp (pairFst y₀)) (Nn (pairFst y₀)) (T (pairFst y₀)) i j (pairSnd y₀).length)
    (hN.comp pairFst_mem_FP) hinner
  have hp1 := hP.comp pairFst_mem_FP
  exact flatMap_range_mem_FP' hN (ucode_FP hp1 (houter.mod hp1))

omit [NeZero p] in
/-- The matrix of multiplication is polynomial-time. -/
theorem tmat_FP {T X : List Bool → List Bool} (hT : T ∈ FP) (hX : X ∈ FP) :
    (fun q => tmat (Pp q) (Nn q) (T q) (X q)) ∈ FP := by
  have hp2 := hP.comp ctx₂_mem_FP
  have hn2 := hN.comp ctx₂_mem_FP
  have hterm := (cv_unary hp2 (mem_FP_comp ctx₂_mem_FP hX) UnaryFn.idx).mul
    (tv_unary hp2 hn2 (mem_FP_comp ctx₂_mem_FP hT) UnaryFn.idx (UnaryFn.idxOuter.mod hn2)
      (UnaryFn.idxOuter.div hn2))
  have hsum := unary_sum' (f := fun y₀ i => cv (Pp (pairFst y₀)) (X (pairFst y₀)) i *
      tv (Pp (pairFst y₀)) (Nn (pairFst y₀)) (T (pairFst y₀)) i
        ((pairSnd y₀).length % Nn (pairFst y₀)) ((pairSnd y₀).length / Nn (pairFst y₀)))
    (hN.comp pairFst_mem_FP) hterm
  have hp1 := hP.comp pairFst_mem_FP
  exact flatMap_range_mem_FP' (hN.mul hN) (ucode_FP hp1 (hsum.mod hp1))

omit [NeZero p] in
/-- **Powers on codes are polynomial-time** (unary exponent). -/
theorem tpow_FP (hpos : ∀ q, 0 < Pp q) {T X : List Bool → List Bool} {M : List Bool → ℕ}
    (hT : T ∈ FP) (hX : X ∈ FP) (hM : UnaryFn M) :
    (fun q => tpow (Pp q) (Nn q) (T q) (X q) (M q)) ∈ FP :=
  loopN_mem_FP (step := fun q _ y => tmul (Pp q) (Nn q) (T q) y (X q))
    (tmul_FP (hP.comp ctx₂_mem_FP) (hN.comp ctx₂_mem_FP) (mem_FP_comp ctx₂_mem_FP hT)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) (mem_FP_comp ctx₂_mem_FP hX))
    (oneVecS_FP hP hN id_mem_FP) hM (hN.mul hP) (fun q _ _ _ => length_tmul (hpos q) _ _ _)
    (fun q => length_oneVecS (hpos q) _)

omit [NeZero p] in
/-- **Iterated `p`-th powers on codes are polynomial-time.** -/
theorem tfrob_FP (hpos : ∀ q, 0 < Pp q) {T X : List Bool → List Bool} {K : List Bool → ℕ}
    (hT : T ∈ FP) (hX : X ∈ FP) (hK : UnaryFn K) :
    (fun q => tfrob (Pp q) (Nn q) (T q) (X q) (K q)) ∈ FP :=
  loopN_mem_FP (step := fun q _ y => tpow (Pp q) (Nn q) (T q) y (Pp q))
    (tpow_FP (hP.comp ctx₂_mem_FP) (hN.comp ctx₂_mem_FP) (fun _ => hpos _)
      (mem_FP_comp ctx₂_mem_FP hT) (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
      (hP.comp ctx₂_mem_FP))
    (fitTo_mem_FP (hN.mul hP) hX) hK (hN.mul hP) (fun q _ _ _ => length_tpow (hpos q) _ _ _)
    (fun _ => length_fitTo _ _)

end FPFields
