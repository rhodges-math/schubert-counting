module

public import SchubertCounting.Paper.CountingFPCanonRow
public import SchubertCounting.Paper.CountingFPCanonKernel

/-!
# The suffix computation and the vectors of words on codes

The suffix computation of `Counting.CanonFP.kRun` on codes (`Counting.CanonFP.kryS`): the stack
of `X` and of the products `X M_ℓᵀ` is written entry by entry from the representation code, put
in reduced echelon form by `FPLinearAlgebra.FieldCode.gjRunS`, and cut to its first `R` rows. The
vector of a word code is `X a` for the reached row `a = α M_w` (`Counting.CanonFP.vecS`); two
families of words have the same linear relations among their vectors as among their derivatives
(`Counting.CanonFP.ker_kMap`). Everything is polynomial-time.
-/

@[expose] public section

namespace Counting

namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

variable (F : FieldCode)

/-- The code of the start `βᵀ` of the suffix computation. -/
def kryInit (z s : List Bool) (g R : ℕ) : List Bool :=
  (List.range (R * R)).flatMap fun u => if u / R = 0 then tmE F z s g R (u % R) else F.zero z

/-- Entry `u` (row-major) of the stack of `X` and of the products `X M_ℓᵀ`. -/
def kryEnt (z s X : List Bool) (R u : ℕ) : List Bool :=
  if u / R / R = 0 then blockOf (F.w z) X (u / R % R * R + u % R)
  else F.sumC z (fun k => F.mul z (blockOf (F.w z) X (u / R % R * R + k))
    (trE F z s R (u / R / R - 1) (u % R) k)) R

/-- The code of the stack. -/
def kryStack (z s X : List Bool) (g R : ℕ) : List Bool :=
  (List.range ((1 + 2 * g) * R * R)).flatMap (kryEnt F z s X R)

/-- One step of the suffix computation on codes: echelon form of the stack, first `R` rows. -/
def kryStep (z s X : List Bool) (g R : ℕ) : List Bool :=
  (F.gjRunS z ((1 + 2 * g) * R) R (kryStack F z s X g R)).take (R * R * F.w z)

/-- **The suffix computation on codes**: `R` steps. -/
def kryS (z s : List Bool) (g R : ℕ) : List Bool :=
  loopN (fun _ X => kryStep F z s X g R) R (kryInit F z s g R)

/-- **The vector `X α M_w` of a word code.** -/
def vecS (z s : List Bool) (g R D : ℕ) (c : List Bool) : List Bool :=
  (List.range R).flatMap fun t => F.sumC z (fun k => F.mul z
    (blockOf (F.w z) (kryS F z s g R) (t * R + k)) (blockOf (F.w z) (rowS F z s g R D c) k)) R

variable {F}

/-- The first rows of a matrix code. -/
theorem take_matEnc {z : List Bool} (M : ℕ → ℕ → F.K z) {m n k : ℕ} (hk : k ≤ m) :
    (F.matEnc z M m n).take (k * n * F.w z) = F.matEnc z M k n := by
  unfold FieldCode.matEnc
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_mul, List.range_add, List.flatMap_append,
    List.take_left' (length_flatMap_range_const _ _ _ fun _ => F.length_enc _ _)]

section Spec

variable {z : List Bool} {g R d : ℕ} (Rp : LinRep (F.K z) (Fin g × Bool) (Fin d)) (hd : d ≤ R)
include hd

/-- The start of the suffix computation on codes. -/
theorem kryInit_eq :
    kryInit F z (repCode F z g R Rp) g R = F.matEnc z (kInit (padRep R Rp)) R R := by
  unfold kryInit FieldCode.matEnc
  refine List.flatMap_congr fun u hu => ?_
  have huR := List.mem_range.1 hu
  have hR : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · subst h; simp at huR
    · exact h
  have hm := Nat.mod_lt u hR
  unfold kInit
  split_ifs with h
  · rw [tmE_repCode Rp hd hm, padVec_padRep_term Rp hm]
  · exact F.zero_eq z

/-- The stack on codes. -/
theorem kryStack_eq (X : ℕ → ℕ → F.K z) :
    kryStack F z (repCode F z g R Rp) (F.matEnc z X R R) g R =
      F.matEnc z (kStack (padRep R Rp) X) ((1 + 2 * g) * R) R := by
  unfold kryStack
  conv_rhs => unfold FieldCode.matEnc
  refine List.flatMap_congr fun u hu => ?_
  have huR := List.mem_range.1 hu
  have hR : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · subst h; simp at huR
    · exact h
  have hb := Nat.mod_lt u hR
  have ha := Nat.mod_lt (u / R) hR
  have hl : u / R / R < 1 + 2 * g := by
    rw [Nat.div_lt_iff_lt_mul hR, Nat.div_lt_iff_lt_mul hR]
    simpa [Nat.mul_assoc] using huR
  unfold kryEnt kStack
  split_ifs with h
  · rw [F.blockOf_matEnc z X ha hb]
  · have hl' : u / R / R - 1 < 2 * g := by
      have := Nat.pos_of_ne_zero h
      omega
    rw [F.sumC_enc z (h := fun k => X (u / R % R) k * trN (padRep R Rp) (u / R / R - 1) (u % R) k)
      fun k hk => by
        rw [F.blockOf_matEnc z X ha hk,
          trE_repCode Rp hd hl' hb hk, F.mul_enc]
        congr 2
        simp [padTrans, trN, padRep, padMat, hb, hk, hl']]

/-- One step of the suffix computation on codes. -/
theorem kryStep_eq (X : ℕ → ℕ → F.K z) :
    kryStep F z (repCode F z g R Rp) (F.matEnc z X R R) g R =
      F.matEnc z (kStep (padRep R Rp) X) R R := by
  rw [kryStep, kryStack_eq Rp hd, FieldCode.gjRunS_matEnc, kStep]
  exact take_matEnc _ (by nlinarith)

/-- **The suffix computation on codes.** -/
theorem kryS_eq : kryS F z (repCode F z g R Rp) g R = F.matEnc z (kRun (padRep R Rp) R) R R := by
  rw [kryS, kryInit_eq Rp hd, kRun]
  exact loopN_semiconj (fun X => F.matEnc z X R R) _ _ _ R fun i _ => kryStep_eq Rp hd _

/-- **The vector of a word on codes**: `X α M_w` for the matrix `X` of `R` steps. -/
theorem vecS_wordCode {D : ℕ} (w : List (Fin g × Bool)) (hw : w.length ≤ D) :
    vecS F z (repCode F z g R Rp) g R D (wordCode g D w) =
      F.vecEnc z (padVec (kMap (kRun (padRep R Rp) R)
        ((padRep R Rp).start ᵥ* (padRep R Rp).mat w))) R := by
  set P := padRep R Rp
  unfold vecS
  rw [kryS_eq Rp hd, rowS_wordCode Rp hd w hw]
  conv_rhs => unfold FieldCode.vecEnc
  refine List.flatMap_congr fun t ht => ?_
  have htR := List.mem_range.1 ht
  rw [F.sumC_enc z (h := fun k => kRun P R t k * padVec (P.start ᵥ* P.mat w) k) fun k hk => by
    rw [F.blockOf_matEnc z _ htR hk, F.blockOf_vecEnc z _ hk, F.mul_enc]]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k => kRun P R t k * padVec (P.start ᵥ* P.mat w) k) R]
  simp [padVec, htR, kMap]

end Spec

/-! ### Polynomial time -/

variable {Z S X C : List Bool → List Bool} {G Rr Dd : List Bool → ℕ}

/-- The start of the suffix computation on codes is polynomial-time. -/
theorem kryInit_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hR : UnaryFn Rr) :
    (fun q => kryInit F (Z q) (S q) (G q) (Rr q)) ∈ FP := by
  have h1 : ∀ {Y : List Bool → List Bool}, Y ∈ FP → (fun y => Y (pairFst y)) ∈ FP :=
    fun h => mem_FP_comp pairFst_mem_FP h
  have hR1 := hR.comp pairFst_mem_FP
  exact flatMap_range_mem_FP' (hR.mul hR) (FPPred.ite_mem_FP
    (FPPred.eq (UnaryFn.idx.div hR1) (UnaryFn.const 0))
    (tmE_FP (h1 hZ) (h1 hS) (hG.comp pairFst_mem_FP) hR1 (UnaryFn.idx.mod hR1))
    (F.zero_FP' (h1 hZ)))

/-- The stack on codes is polynomial-time. -/
theorem kryStack_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G)
    (hR : UnaryFn Rr) : (fun q => kryStack F (Z q) (S q) (X q) (G q) (Rr q)) ∈ FP := by
  have h1 : ∀ {Y : List Bool → List Bool}, Y ∈ FP → (fun y => Y (pairFst y)) ∈ FP :=
    fun h => mem_FP_comp pairFst_mem_FP h
  have hR1 := hR.comp pairFst_mem_FP
  have hu := UnaryFn.idx
  have ha := hu.div hR1
  have hw := F.w_unary.comp (h1 hZ)
  refine flatMap_range_mem_FP' ((((UnaryFn.const 1).add ((UnaryFn.const 2).mul hG)).mul hR).mul hR)
    (FPPred.ite_mem_FP (FPPred.eq (ha.div hR1) (UnaryFn.const 0))
      (blockOf_mem_FP hw (h1 hX) (((ha.mod hR1).mul hR1).add (hu.mod hR1)))
      (F.sumC_FP (h1 hZ) hR1 ?_))
  have hR2 := hR1.comp pairFst_mem_FP
  have ha2 := (UnaryFn.idxOuter.div hR2)
  exact F.mul_FP (h1 (h1 hZ)) (blockOf_mem_FP (F.w_unary.comp (h1 (h1 hZ))) (h1 (h1 hX))
      (((ha2.mod hR2).mul hR2).add UnaryFn.idx))
    (trE_FP (h1 (h1 hZ)) (h1 (h1 hS)) hR2 ((ha2.div hR2).sub (UnaryFn.const 1))
      (UnaryFn.idxOuter.mod hR2) UnaryFn.idx)

/-- The length of the stack code. -/
theorem length_kryStack (z s X : List Bool) (g R : ℕ) :
    (kryStack F z s X g R).length = (1 + 2 * g) * R * R * F.w z := by
  unfold kryStack
  refine length_flatMap_range_const _ _ _ fun u => ?_
  unfold kryEnt
  split_ifs
  · exact length_blockOf _ _ _
  · exact F.length_sumC _ _ _

/-- The length of a step of the suffix computation on codes. -/
theorem length_kryStep (z s X : List Bool) (g R : ℕ) :
    (kryStep F z s X g R).length = R * R * F.w z := by
  unfold kryStep FieldCode.gjRunS
  rw [List.length_take, length_loopN (fun c t ht => F.length_gjColS z _ _ c ht)
    (length_kryStack z s X g R)]
  have : R * R * F.w z ≤ (1 + 2 * g) * R * R * F.w z := by
    have h1 : R ≤ (1 + 2 * g) * R := by nlinarith
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  omega

/-- **The suffix computation on codes is polynomial-time.** -/
theorem kryS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hR : UnaryFn Rr) :
    (fun q => kryS F (Z q) (S q) (G q) (Rr q)) ∈ FP := by
  have h2 : ∀ {Y : List Bool → List Bool}, Y ∈ FP → (fun y => Y (pairFst (pairFst y))) ∈ FP :=
    fun h => mem_FP_comp ctx₂_mem_FP h
  have hA : (fun y : List Bool => pairSnd (pairFst y)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hG2 := hG.comp ctx₂_mem_FP
  have hR2 := hR.comp ctx₂_mem_FP
  refine loopN_mem_FP (step := fun q _ X => kryStep F (Z q) (S q) X (G q) (Rr q)) ?_
    (kryInit_FP hZ hS hG hR) hR ((hR.mul hR).mul (F.w_unary.comp hZ))
    (fun q _ _ _ => length_kryStep _ _ _ _ _)
    fun q => length_flatMap_range_const _ _ _ fun u => by
      split_ifs
      · exact length_blockOf _ _ _
      · exact F.length_zero _
  exact take_mem_FP (F.gjRunS_FP (h2 hZ) (kryStack_FP (h2 hZ) (h2 hS) hA hG2 hR2)
    (((UnaryFn.const 1).add ((UnaryFn.const 2).mul hG2)).mul hR2) hR2
    fun q => length_kryStack _ _ _ _ _) ((hR2.mul hR2).mul (F.w_unary.comp (h2 hZ)))

/-- **The vector of a word code is polynomial-time.** -/
theorem vecS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hR : UnaryFn Rr) (hD : UnaryFn Dd)
    (hC : C ∈ FP) : (fun q => vecS F (Z q) (S q) (G q) (Rr q) (Dd q) (C q)) ∈ FP := by
  have h1 : ∀ {Y : List Bool → List Bool}, Y ∈ FP → (fun y => Y (pairFst y)) ∈ FP :=
    fun h => mem_FP_comp pairFst_mem_FP h
  have hR1 := hR.comp pairFst_mem_FP
  have hR2 := hR1.comp pairFst_mem_FP
  have hZ2 := h1 (h1 hZ)
  have hw := F.w_unary.comp hZ2
  refine flatMap_range_mem_FP' hR (F.sumC_FP (h1 hZ) hR1 (F.mul_FP hZ2
    (blockOf_mem_FP hw (h1 (h1 (kryS_FP hZ hS hG hR))) ((UnaryFn.idxOuter.mul hR2).add
      UnaryFn.idx))
    (blockOf_mem_FP hw (h1 (h1 (rowS_FP hZ hS hG hR hD hC))) UnaryFn.idx)))

end CanonFP

end Counting
