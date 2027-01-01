module

public import SchubertCounting.FPLinearAlgebra.GaussJordanStr

/-!
# Gauss–Jordan elimination on codes is polynomial-time

Every string function of `FPLinearAlgebra.GaussJordanStr` is polynomial-time when its
arguments are: the entries (`FieldCode.ent_FP`), the searches (`FieldCode.rowStartS_unary`,
`FieldCode.pivRowS_unary`), one step (`FieldCode.gjColS_FP`) and the run
(`FieldCode.gjRunS_FP`). No property of the codes beyond the polynomial-time operations is
used, so the run is polynomial-time on every string of the right length.

## Main results

* `FPLinearAlgebra.FieldCode.gjRunS_FP`: **the elimination run is polynomial-time.**
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming

/-- A search with a polynomial-time Boolean test is a polynomial-time number. -/
theorem unary_firstIdx_bool {n : List Bool → ℕ} (hn : UnaryFn n) {g : List Bool → ℕ → Bool}
    (hg : (fun y => [g (pairFst y) (pairSnd y).length]) ∈ FP) :
    UnaryFn fun q => firstIdx (fun j => g q j = true) (n q) :=
  UnaryFn.firstIdx_of_iff hn (r := fun y => g (pairFst y) (pairSnd y).length = true)
    ⟨_, hg, fun _ => Iff.rfl⟩ fun z j _ => by
      simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- A bounded universal quantifier over a polynomial-time Boolean test is a polynomial-time
predicate. -/
theorem fpPred_forall_bool {n : List Bool → ℕ} (hn : UnaryFn n) {g : List Bool → ℕ → Bool}
    (hg : (fun y => [g (pairFst y) (pairSnd y).length]) ∈ FP) :
    FPPred fun q => ∀ j < n q, g q j = true :=
  (FPPred.forall_lt hn (p := fun y => g (pairFst y) (pairSnd y).length = true)
    ⟨_, hg, fun _ => Iff.rfl⟩).of_iff fun q => by
      simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The exchange of indices is a polynomial-time number. -/
theorem unary_swapIdx {R I A : List Bool → ℕ} (hR : UnaryFn R) (hI : UnaryFn I)
    (hA : UnaryFn A) : UnaryFn fun q => swapIdx (R q) (I q) (A q) :=
  (UnaryFn.ite (FPPred.eq hA hR) hI (UnaryFn.ite (FPPred.eq hA hI) hR hA)).of_eq fun _ => rfl

namespace FieldCode

variable (F : FieldCode)

/-- Reading an entry is polynomial-time. -/
theorem ent_FP {Z S : List Bool → List Bool} {N A B : List Bool → ℕ} (hZ : Z ∈ FP)
    (hS : S ∈ FP) (hN : UnaryFn N) (hA : UnaryFn A) (hB : UnaryFn B) :
    (fun q => F.ent (Z q) (S q) (N q) (A q) (B q)) ∈ FP :=
  blockOf_mem_FP (F.w_unary.comp hZ) hS ((hA.mul hN).add hB)

/-- `rowStart` on codes is a polynomial-time number. -/
theorem rowStartS_unary {Z S : List Bool → List Bool} {Mm N C : List Bool → ℕ} (hZ : Z ∈ FP)
    (hS : S ∈ FP) (hM : UnaryFn Mm) (hN : UnaryFn N) (hC : UnaryFn C) :
    UnaryFn fun q => F.rowStartS (Z q) (S q) (Mm q) (N q) (C q) := by
  have h1 : (fun y => Z (pairFst (pairFst y))) ∈ FP := mem_FP_comp ctx₂_mem_FP hZ
  have h2 : (fun y => S (pairFst (pairFst y))) ∈ FP := mem_FP_comp ctx₂_mem_FP hS
  have hz := F.isZero_FP h1 (F.ent_FP h1 h2 (hN.comp ctx₂_mem_FP) UnaryFn.idxOuter UnaryFn.idx)
  have hall := fpPred_forall_bool (g := fun y b => F.isZero (Z (pairFst y))
    (F.ent (Z (pairFst y)) (S (pairFst y)) (N (pairFst y)) (pairSnd y).length b))
    (hC.comp pairFst_mem_FP) hz
  refine (unary_firstIdx_bool (g := fun q a => decide (∀ b < C q,
    F.isZero (Z q) (F.ent (Z q) (S q) (N q) a b) = true)) hM hall.flag_mem_FP).of_eq fun q => ?_
  exact firstIdx_congr fun a _ => decide_eq_true_iff

/-- `pivRow` on codes is a polynomial-time number. -/
theorem pivRowS_unary {Z S : List Bool → List Bool} {Mm N C : List Bool → ℕ} (hZ : Z ∈ FP)
    (hS : S ∈ FP) (hM : UnaryFn Mm) (hN : UnaryFn N) (hC : UnaryFn C) :
    UnaryFn fun q => F.pivRowS (Z q) (S q) (Mm q) (N q) (C q) := by
  have h1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have h2 : (fun y => S (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hS
  have hrs := F.rowStartS_unary h1 h2 (hM.comp pairFst_mem_FP) (hN.comp pairFst_mem_FP)
    (hC.comp pairFst_mem_FP)
  have hz := (F.isZero_fpPred h1 (F.ent_FP h1 h2 (hN.comp pairFst_mem_FP) UnaryFn.idx
    (hC.comp pairFst_mem_FP))).not
  refine UnaryFn.firstIdx_of_iff hM ((FPPred.le hrs UnaryFn.idx).and hz) fun q i _ => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, Bool.not_eq_true]

/-- An entry of a step on codes is polynomial-time. -/
theorem gjEntS_FP {Z S : List Bool → List Bool} {N C R I T : List Bool → ℕ} (hZ : Z ∈ FP)
    (hS : S ∈ FP) (hN : UnaryFn N) (hC : UnaryFn C) (hR : UnaryFn R) (hI : UnaryFn I)
    (hT : UnaryFn T) :
    (fun q => F.gjEntS (Z q) (S q) (N q) (C q) (R q) (I q) (T q)) ∈ FP := by
  have hTN : UnaryFn fun q => T q / N q := hT.div hN
  have hTm : UnaryFn fun q => T q % N q := hT.mod hN
  have hsw := unary_swapIdx hR hI hTN
  have hq : (fun q => F.quotS (Z q) (S q) (N q) (I q) (C q) (T q % N q)) ∈ FP :=
    F.mul_FP hZ (F.ent_FP hZ hS hN hI hTm) (F.inv_FP hZ (F.ent_FP hZ hS hN hI hC))
  exact fitTo_mem_FP (F.w_unary.comp hZ) (FPPred.ite_mem_FP (FPPred.eq hTN hR) hq
    (F.sub_FP hZ (F.ent_FP hZ hS hN hsw hTm) (F.mul_FP hZ (F.ent_FP hZ hS hN hsw hC) hq)))

/-- **One step on codes is polynomial-time.** -/
theorem gjColS_FP {Z S : List Bool → List Bool} {Mm N C : List Bool → ℕ} (hZ : Z ∈ FP)
    (hS : S ∈ FP) (hM : UnaryFn Mm) (hN : UnaryFn N) (hC : UnaryFn C) :
    (fun q => F.gjColS (Z q) (Mm q) (N q) (C q) (S q)) ∈ FP := by
  have hpr := F.pivRowS_unary hZ hS hM hN hC
  have h1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have h2 : (fun y => S (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hS
  have he := F.gjEntS_FP h1 h2 (hN.comp pairFst_mem_FP) (hC.comp pairFst_mem_FP)
    ((F.rowStartS_unary hZ hS hM hN hC).comp pairFst_mem_FP) (hpr.comp pairFst_mem_FP)
    UnaryFn.idx
  exact FPPred.ite_mem_FP (FPPred.lt hpr hM) (flatMap_range_mem_FP' (hM.mul hN) he) hS

/-- **The elimination run on codes is polynomial-time**, on inputs of length `m n w`. -/
theorem gjRunS_FP {Z X : List Bool → List Bool} {Mm N : List Bool → ℕ} (hZ : Z ∈ FP)
    (hX : X ∈ FP) (hM : UnaryFn Mm) (hN : UnaryFn N)
    (hlen : ∀ q, (X q).length = Mm q * N q * F.w (Z q)) :
    (fun q => F.gjRunS (Z q) (Mm q) (N q) (X q)) ∈ FP := by
  have h1 : (fun y => Z (pairFst (pairFst y))) ∈ FP := mem_FP_comp ctx₂_mem_FP hZ
  exact loopN_mem_FP (step := fun q c s => F.gjColS (Z q) (Mm q) (N q) c s)
    (F.gjColS_FP h1 (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) (hM.comp ctx₂_mem_FP)
      (hN.comp ctx₂_mem_FP) UnaryFn.idx)
    hX hN ((hM.mul hN).mul (F.w_unary.comp hZ)) (fun q _ _ hs => F.length_gjColS _ _ _ _ hs) hlen

end FieldCode

end FPLinearAlgebra
