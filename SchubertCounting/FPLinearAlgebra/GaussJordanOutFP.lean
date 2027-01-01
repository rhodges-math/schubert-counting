module

public import SchubertCounting.FPLinearAlgebra.GaussJordanOut
public import SchubertCounting.FPLinearAlgebra.GaussJordanFP

/-!
# Rank and kernel basis on codes are polynomial-time

`FieldCode.rankS_unary`: the rank on codes is a polynomial-time number;
`FieldCode.kerS_FP`: the kernel basis on codes is polynomial-time. Together with
`FieldCode.rankS_matEnc` and `FieldCode.kerS_matEnc` this computes the rank and a kernel basis
of a matrix over a field with a polynomial-time code in polynomial time.
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming

namespace FieldCode

variable (F : FieldCode)

/-- **The rank on codes is a polynomial-time number.** -/
theorem rankS_unary {Z X : List Bool → List Bool} {Mm N : List Bool → ℕ} (hZ : Z ∈ FP)
    (hX : X ∈ FP) (hM : UnaryFn Mm) (hN : UnaryFn N)
    (hlen : ∀ q, (X q).length = Mm q * N q * F.w (Z q)) :
    UnaryFn fun q => F.rankS (Z q) (Mm q) (N q) (X q) :=
  F.rowStartS_unary hZ (F.gjRunS_FP hZ hX hM hN hlen) hM hN hN

/-- `leadCol` on codes is a polynomial-time number. -/
theorem leadColS_unary {Z R : List Bool → List Bool} {N Kk : List Bool → ℕ} (hZ : Z ∈ FP)
    (hR : R ∈ FP) (hN : UnaryFn N) (hK : UnaryFn Kk) :
    UnaryFn fun q => F.leadColS (Z q) (R q) (N q) (Kk q) := by
  have h1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have h2 : (fun y => R (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hR
  have hz := (F.isZero_fpPred h1 (F.ent_FP h1 h2 (hN.comp pairFst_mem_FP)
    (hK.comp pairFst_mem_FP) UnaryFn.idx)).not
  refine UnaryFn.firstIdx_of_iff hN hz fun q b _ => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, Bool.not_eq_true]

/-- `pivAt` on codes is a polynomial-time number. -/
theorem pivAtS_unary {Z R : List Bool → List Bool} {N Rr B : List Bool → ℕ} (hZ : Z ∈ FP)
    (hR : R ∈ FP) (hN : UnaryFn N) (hRr : UnaryFn Rr) (hB : UnaryFn B) :
    UnaryFn fun q => F.pivAtS (Z q) (R q) (N q) (Rr q) (B q) := by
  have hl := F.leadColS_unary (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hR)
    (hN.comp pairFst_mem_FP) UnaryFn.idx
  refine UnaryFn.firstIdx_of_iff hRr (FPPred.eq hl (hB.comp pairFst_mem_FP)) fun q k _ => ?_
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- An entry of the kernel basis on codes is polynomial-time. -/
theorem kerEntS_FP {Z R : List Bool → List Bool} {N Rr Ff B : List Bool → ℕ} (hZ : Z ∈ FP)
    (hR : R ∈ FP) (hN : UnaryFn N) (hRr : UnaryFn Rr) (hF : UnaryFn Ff) (hB : UnaryFn B) :
    (fun q => F.kerEntS (Z q) (R q) (N q) (Rr q) (Ff q) (B q)) ∈ FP := by
  have hpf := F.pivAtS_unary hZ hR hN hRr hF
  have hpb := F.pivAtS_unary hZ hR hN hRr hB
  have h0 : (fun q => F.zero (Z q)) ∈ FP := mem_FP_comp hZ F.zero_FP
  have h1 : (fun q => F.one (Z q)) ∈ FP := mem_FP_comp hZ F.one_FP
  exact FPPred.ite_mem_FP (FPPred.eq hpf hRr) (FPPred.ite_mem_FP (FPPred.eq hB hF) h1
    (FPPred.ite_mem_FP (FPPred.lt hpb hRr) (F.sub_FP hZ h0 (F.ent_FP hZ hR hN hpb hF)) h0)) h0

/-- **The kernel basis on codes is polynomial-time.** -/
theorem kerS_FP {Z X : List Bool → List Bool} {Mm N : List Bool → ℕ} (hZ : Z ∈ FP)
    (hX : X ∈ FP) (hM : UnaryFn Mm) (hN : UnaryFn N)
    (hlen : ∀ q, (X q).length = Mm q * N q * F.w (Z q)) :
    (fun q => F.kerS (Z q) (Mm q) (N q) (X q)) ∈ FP := by
  have h1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hR := F.gjRunS_FP hZ hX hM hN hlen
  have hr := F.rankS_unary hZ hX hM hN hlen
  have hN' := hN.comp pairFst_mem_FP
  have he := F.kerEntS_FP h1 (mem_FP_comp pairFst_mem_FP hR) hN' (hr.comp pairFst_mem_FP)
    (UnaryFn.idx.div hN') (UnaryFn.idx.mod hN')
  exact flatMap_range_mem_FP' (hN.mul hN) (fitTo_mem_FP (F.w_unary.comp h1) he)

end FieldCode

end FPLinearAlgebra
