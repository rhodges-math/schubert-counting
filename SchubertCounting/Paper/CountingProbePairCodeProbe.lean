module

public import SchubertCounting.Paper.CountingBitStep3Probe
public import SchubertCounting.Paper.CountingFPNormRankCode

/-!
# The code of the probe tuple in polynomial time (Construction 8.12)

For a coded tuple `T = (T_1, …, T_{m_*})` of `n × n` matrices over `K` and a basis index `e`,
the probe tuple `S = BitStep.probeTuple T e` of size `p = (m_* + 2) n` is written entry by entry
from the code of `T`: entry `(a, b)` of `S_i` lies in block `(a / n, b / n)` at position
`(a % n, b % n)`; it is an entry of `T_i` on the diagonal blocks, an entry of `E_{ee}` in block
`(0, i)`, an entry of `T_i E_{ee}` in block `(0, m_* + 1)`, and `0` elsewhere.

* `probeEntryS`, `probeCodeS`: one entry and the whole code of `S`.
* `probeCodeS_FP`: the code of `S` is computed in polynomial time from the code of `T`.
* `probeCodeS_subCode`: the code of `S` is the code `FPNormRank.subCode` of `probeTuple T e`.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix BitStep

variable (F : FieldCode)

/-- Entry `(a, b)` of `S_{f+1}` (Construction 8.12) from the code `ts` of `T`: blocks of size
`n`, `T_{f+1}` on the diagonal, `E_{ee}` in block `(0, f + 1)`, `T_{f+1} E_{ee}` in block
`(0, m + 1)`. -/
def probeEntryS (z ts : List Bool) (m n e f a b : ℕ) : List Bool :=
  if a / n = b / n then FPNormRank.ryS F z ts n f (a % n) (b % n)
  else if a / n = 0 ∧ b / n = f + 1 then
    (if a % n = e ∧ b % n = e then F.one z else F.zero z)
  else if a / n = 0 ∧ b / n = m + 1 then
    (if b % n = e then FPNormRank.ryS F z ts n f (a % n) e else F.zero z)
  else F.zero z

/-- **The code of the probe tuple** of Construction 8.12, of size `p = (m + 2) n`, written entry
by entry from the code `ts` of `T` in the format of `FPNormRank.subCode`. -/
def probeCodeS (z ts : List Bool) (m n e : ℕ) : List Bool :=
  (List.range (m * (((m + 2) * n) * ((m + 2) * n)))).flatMap fun v =>
    probeEntryS F z ts m n e (v / (((m + 2) * n) * ((m + 2) * n)))
      (v % (((m + 2) * n) * ((m + 2) * n)) / ((m + 2) * n))
      (v % (((m + 2) * n) * ((m + 2) * n)) % ((m + 2) * n))

section Complexity

variable {F}

/-- Reading an entry of a coded substitution is polynomial-time. -/
theorem ryS_FP {Z Y : List Bool → List Bool} {H Fi A B : List Bool → ℕ} (hZ : Z ∈ FP)
    (hY : Y ∈ FP) (hH : UnaryFn H) (hF : UnaryFn Fi) (hA : UnaryFn A) (hB : UnaryFn B) :
    (fun q => FPNormRank.ryS F (Z q) (Y q) (H q) (Fi q) (A q) (B q)) ∈ FP :=
  blockOf_mem_FP (F.w_unary.comp hZ) hY ((hF.mul (hH.mul hH)).add ((hA.mul hH).add hB))

/-- One entry of the probe tuple is computed in polynomial time. -/
theorem probeEntryS_FP {Z Ts : List Bool → List Bool} {M Nn E Fi A B : List Bool → ℕ}
    (hZ : Z ∈ FP) (hT : Ts ∈ FP) (hM : UnaryFn M) (hN : UnaryFn Nn) (hE : UnaryFn E)
    (hF : UnaryFn Fi) (hA : UnaryFn A) (hB : UnaryFn B) :
    (fun q => probeEntryS F (Z q) (Ts q) (M q) (Nn q) (E q) (Fi q) (A q) (B q)) ∈ FP := by
  have h0 := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have hj := hA.div hN
  have hk := hB.div hN
  have hx := hA.mod hN
  have hy := hB.mod hN
  have hZero := F.zero_FP' hZ
  exact FPPred.ite_mem_FP (FPPred.eq hj hk) (ryS_FP hZ hT hN hF hx hy)
    (FPPred.ite_mem_FP ((FPPred.eq hj h0).and (FPPred.eq hk (hF.add h1)))
      (FPPred.ite_mem_FP ((FPPred.eq hx hE).and (FPPred.eq hy hE)) (F.one_FP' hZ) hZero)
      (FPPred.ite_mem_FP ((FPPred.eq hj h0).and (FPPred.eq hk (hM.add h1)))
        (FPPred.ite_mem_FP (FPPred.eq hy hE) (ryS_FP hZ hT hN hF hx hE) hZero) hZero))

/-- **The code of the probe tuple is computed in polynomial time** from the code of `T`. -/
theorem probeCodeS_FP {Z Ts : List Bool → List Bool} {M Nn E : List Bool → ℕ} (hZ : Z ∈ FP)
    (hT : Ts ∈ FP) (hM : UnaryFn M) (hN : UnaryFn Nn) (hE : UnaryFn E) :
    (fun q => probeCodeS F (Z q) (Ts q) (M q) (Nn q) (E q)) ∈ FP := by
  have hp := (hM.add (UnaryFn.const 2)).mul hN
  have hpp := hp.mul hp
  have hpl := hp.lift
  have hppl := hpp.lift
  exact flatMap_range_mem_FP' (hM.mul hpp)
    (probeEntryS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hT) hM.lift
      hN.lift hE.lift (UnaryFn.idx.div hppl) ((UnaryFn.idx.mod hppl).div hpl)
      ((UnaryFn.idx.mod hppl).mod hpl))

end Complexity

section Correctness

variable {F} {z : List Bool} {m n : ℕ}

private theorem symm_fst {a : ℕ} (ha : a < (m + 2) * n) :
    ((finProdFinEquiv.symm (⟨a, ha⟩ : Fin ((m + 2) * n))).1 : ℕ) = a / n := by
  simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]

private theorem symm_snd {a : ℕ} (ha : a < (m + 2) * n) :
    ((finProdFinEquiv.symm (⟨a, ha⟩ : Fin ((m + 2) * n))).2 : ℕ) = a % n := by
  simp [finProdFinEquiv_symm_apply, Fin.coe_modNat]

/-- Each entry of the probe code is the code of the entry of `probeTuple T e`. -/
theorem probeEntryS_subCode (T : Fin m → Matrix (Fin n) (Fin n) (F.K z)) (e : Fin n) {f a b : ℕ}
    (hf : f < m) (ha : a < (m + 2) * n) (hb : b < (m + 2) * n) :
    probeEntryS F z (FPNormRank.subCode F z m n T) m n e f a b =
      F.enc z (FPNormRank.yAt (probeTuple T e) f a b) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at ha
  have hx : a % n < n := Nat.mod_lt _ hn
  have hy : b % n < n := Nat.mod_lt _ hn
  have he : e.val < n := e.isLt
  rw [FPNormRank.yAt, dite_eq_left ⟨hf, ha, hb⟩]
  simp only [probeTuple, Matrix.of_apply, probeBlock]
  set J := (finProdFinEquiv.symm (⟨a, ha⟩ : Fin ((m + 2) * n))) with hJ
  set L := (finProdFinEquiv.symm (⟨b, hb⟩ : Fin ((m + 2) * n))) with hL
  have hJ1 : (J.1 : ℕ) = a / n := symm_fst ha
  have hJ2 : (J.2 : ℕ) = a % n := symm_snd ha
  have hL1 : (L.1 : ℕ) = b / n := symm_fst hb
  have hL2 : (L.2 : ℕ) = b % n := symm_snd hb
  have hT (x y : ℕ) (hx : x < n) (hy : y < n) :
      FPNormRank.ryS F z (FPNormRank.subCode F z m n T) n f x y = F.enc z (T ⟨f, hf⟩ ⟨x, hx⟩
          ⟨y, hy⟩) := by
    rw [FPNormRank.ryS_subCode T hf hx hy, FPNormRank.yAt, dite_eq_left ⟨hf, hx, hy⟩]
  unfold probeEntryS
  by_cases h1 : a / n = b / n
  · have hE : J.1 = L.1 := Fin.ext (by rw [hJ1, hL1, h1])
    rw [ite_eq_left h1, ite_eq_left hE, hT _ _ hx hy]
    congr 2
  · have hE : J.1 ≠ L.1 := fun h => h1 (by rw [← hJ1, ← hL1, h])
    rw [ite_eq_right h1, ite_eq_right hE]
    have hc1 : (J.1 = 0 ∧ L.1 = probeCol (⟨f, hf⟩ : Fin m)) ↔ (a / n = 0 ∧ b / n = f + 1) := by
      simp only [Fin.ext_iff, val_probeCol, hJ1, hL1, Fin.val_zero]
    have hc2 : (J.1 = 0 ∧ L.1 = Fin.last (m + 1)) ↔ (a / n = 0 ∧ b / n = m + 1) := by
      simp only [Fin.ext_iff, Fin.val_last, hJ1, hL1, Fin.val_zero]
    by_cases h2 : a / n = 0 ∧ b / n = f + 1
    · rw [ite_eq_left h2, ite_eq_left (hc1.mpr h2), Matrix.single_apply]
      have hc : (e = J.2 ∧ e = L.2) ↔ (a % n = e.val ∧ b % n = e.val) := by
        simp only [Fin.ext_iff, hJ2, hL2]
        constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h.symm, h'.symm⟩
      by_cases h3 : a % n = e.val ∧ b % n = e.val
      · rw [ite_eq_left h3, ite_eq_left (hc.mpr h3), F.one_eq]
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (hc.mp h)), F.zero_eq]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hc1.mp h))]
      by_cases h3 : a / n = 0 ∧ b / n = m + 1
      · rw [ite_eq_left h3, ite_eq_left (hc2.mpr h3), Matrix.mul_apply]
        simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single e (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
        by_cases h4 : b % n = e.val
        · have h4' : e = L.2 := Fin.ext (by rw [hL2, h4])
          rw [ite_eq_left h4, hT _ _ hx he]
          simp only [true_and, ite_eq_left h4']
          congr 2
        · have h4' : ¬ e = L.2 := fun h => h4 (by rw [← hL2, ← h])
          rw [ite_eq_right h4, F.zero_eq]
          simp [h4']
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (hc2.mp h)), F.zero_eq]
        rfl

/-- **The probe code is the code of the probe tuple** of Construction 8.12. -/
theorem probeCodeS_subCode (T : Fin m → Matrix (Fin n) (Fin n) (F.K z)) (e : Fin n) :
    probeCodeS F z (FPNormRank.subCode F z m n T) m n e.val =
      FPNormRank.subCode F z m ((m + 2) * n) (probeTuple T e) := by
  unfold probeCodeS FPNormRank.subCode
  refine List.flatMap_congr fun v hv => ?_
  have hv' := List.mem_range.mp hv
  have hpos : 0 < ((m + 2) * n) * ((m + 2) * n) := Nat.pos_of_ne_zero fun h => by simp [h] at hv'
  have hp : 0 < (m + 2) * n := Nat.pos_of_mul_pos_left hpos
  have hf : v / (((m + 2) * n) * ((m + 2) * n)) < m := (Nat.div_lt_iff_lt_mul hpos).mpr hv'
  have hu := Nat.mod_lt v hpos
  have ha := (Nat.div_lt_iff_lt_mul hp).mpr hu
  exact probeEntryS_subCode T e hf ha (Nat.mod_lt _ hp)

end Correctness

end Counting.ProbePair
