module

public import SchubertCounting.Paper.CountingFPNormRankBord

/-!
# The code of the system of `M(Y)` in polynomial time

The input of the rank queries of the normalized-rank algorithm is the list of the codes of the
systems of the
`C_f` (`Counting.FPNormRank.sysListCode`) and the code of a substitution `Y`
(`Counting.FPNormRank.subCode`).
From them the code of the system of `M(Y) = ∑_f C_f ⊗ Y_f` (`Counting.FPNormRank.tensSys`) is
written
entry by entry (`Counting.FPNormRank.tensCode`): an entry of a system `C_f`, a product of such an
entry
with an entry of `Y_f`, or `0`.

* `Counting.FPNormRank.tensCode_eq`: `tensCode` is the code `sysCode` of `tensSys`;
* `Counting.FPNormRank.tensCode_FP`: `tensCode` is polynomial-time.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields FPLinearAlgebra LinearProgramming Complexity Matrix SkewFP

/-- The number of entries of the code of a system with `m` states and `n` inputs and outputs. -/
def sysLen (g m n : ℕ) : ℕ := (2 * g + 1) * ((m + n) * (m + n))

section Code

variable (F : FieldCode) (z : List Bool)

/-- **The code of the systems of `C_0, …, C_{e-1}`**, one after the other. -/
def sysListCode (g m n : ℕ) {e : ℕ}
    (sys : Fin e → LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n)) : List Bool :=
  (List.range (e * sysLen g m n)).flatMap fun v =>
    F.enc z (sysAt F z sys (v / sysLen g m n) (v % sysLen g m n / ((m + n) * (m + n)))
      (v % sysLen g m n % ((m + n) * (m + n)) / (m + n))
      (v % sysLen g m n % ((m + n) * (m + n)) % (m + n)))

/-- **The code of a substitution** `Y_0, …, Y_{e-1} ∈ Mat_h(K)`, each row by row. -/
def subCode (e h : ℕ) (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)) : List Bool :=
  (List.range (e * (h * h))).flatMap fun v =>
    F.enc z (yAt Y (v / (h * h)) (v % (h * h) / h) (v % (h * h) % h))

/-- Reading entry `(l, i, j)` of system `f` from a list of codes of systems. -/
def rdS (σs : List Bool) (g m n f l i j : ℕ) : List Bool :=
  blockOf (F.w z) σs (f * sysLen g m n + (l * ((m + n) * (m + n)) + (i * (m + n) + j)))

/-- Reading entry `(a, b)` of `Y_f` from the code of a substitution. -/
def ryS (ys : List Bool) (h f a b : ℕ) : List Bool :=
  blockOf (F.w z) ys (f * (h * h) + (a * h + b))

/-- Entry `(l, r, c)` of the code of the system of `M(Y)`. -/
def tensEnt (σs ys : List Bool) (g e m n h l r c : ℕ) : List Bool :=
  if r < e * (m * h) then
    if c < e * (m * h) then
      if r / (m * h) = c / (m * h) ∧ r % (m * h) % h = c % (m * h) % h then
        rdS F z σs g m n (r / (m * h)) l (r % (m * h) / h) (c % (m * h) / h)
      else F.zero z
    else if c < e * (m * h) + n * h then
      F.mul z (rdS F z σs g m n (r / (m * h)) l (r % (m * h) / h) (m + (c - e * (m * h)) / h))
        (ryS F z ys h (r / (m * h)) (r % (m * h) % h) ((c - e * (m * h)) % h))
    else F.zero z
  else if r < e * (m * h) + n * h ∧ c < e * (m * h) then
    if (r - e * (m * h)) % h = c % (m * h) % h then
      rdS F z σs g m n (c / (m * h)) l (m + (r - e * (m * h)) / h) (c % (m * h) / h)
    else F.zero z
  else F.zero z

/-- **The code of the system of `M(Y)`**, from the codes of the systems of the `C_f` and of
`Y`. -/
def tensCode (σs ys : List Bool) (g e m n h : ℕ) : List Bool :=
  (List.range ((2 * g + 1) * ((e * (m * h) + n * h) * (e * (m * h) + n * h)))).flatMap fun v =>
    tensEnt F z σs ys g e m n h (v / ((e * (m * h) + n * h) * (e * (m * h) + n * h)))
      (v % ((e * (m * h) + n * h) * (e * (m * h) + n * h)) / (e * (m * h) + n * h))
      (v % ((e * (m * h) + n * h) * (e * (m * h) + n * h)) % (e * (m * h) + n * h))

variable {F z} {g e m n h : ℕ} (sys : Fin e → LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n))
  (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))

/-- Reading the list of codes of systems. -/
theorem rdS_sysListCode {f l i j : ℕ} (hf : f < e) (hl : l < 2 * g + 1) (hi : i < m + n)
    (hj : j < m + n) :
    rdS F z (sysListCode F z g m n sys) g m n f l i j = F.enc z (sysAt F z sys f l i j) := by
  have hu : i * (m + n) + j < (m + n) * (m + n) := mk_lt_mul hi hj
  have ht : l * ((m + n) * (m + n)) + (i * (m + n) + j) < sysLen g m n := mk_lt_mul hl hu
  unfold rdS sysListCode
  rw [blockOf_flatMap (fun _ => F.length_enc _ _) _ _ (mk_lt_mul hf ht),
    (FieldCode.div_mod_pos ht).1, (FieldCode.div_mod_pos ht).2, (FieldCode.div_mod_pos hu).1,
    (FieldCode.div_mod_pos hu).2, (FieldCode.div_mod_pos hj).1, (FieldCode.div_mod_pos hj).2]

/-- Reading the code of a substitution. -/
theorem ryS_subCode {f a b : ℕ} (hf : f < e) (ha : a < h) (hb : b < h) :
    ryS F z (subCode F z e h Y) h f a b = F.enc z (yAt Y f a b) := by
  have hu : a * h + b < h * h := mk_lt_mul ha hb
  unfold ryS subCode
  rw [blockOf_flatMap (fun _ => F.length_enc _ _) _ _ (mk_lt_mul hf hu),
    (FieldCode.div_mod_pos hu).1, (FieldCode.div_mod_pos hu).2, (FieldCode.div_mod_pos hb).1,
    (FieldCode.div_mod_pos hb).2]

/-- **Each entry of `tensCode` is the code of the entry of the bordered matrix of `tensSys`.** -/
theorem tensEnt_eq {l r c : ℕ} (hl : l < 2 * g + 1) (hr : r < e * (m * h) + n * h)
    (hc : c < e * (m * h) + n * h) :
    tensEnt F z (sysListCode F z g m n sys) (subCode F z e h Y) g e m n h l r c =
      F.enc z (bordAt F z (tensSys sys Y) l r c) := by
  unfold tensEnt
  by_cases h1 : r < e * (m * h)
  · have hf := div_lt_of_lt_mul' h1
    have hs := div_lt_of_lt_mul' (mod_lt_of_lt_mul' h1)
    have hi : r % (m * h) / h < m + n := by omega
    rw [ite_eq_left h1]
    by_cases h2 : c < e * (m * h)
    · have hs' := div_lt_of_lt_mul' (mod_lt_of_lt_mul' h2)
      have hj : c % (m * h) / h < m + n := by omega
      rw [ite_eq_left h2, bordAt_tens_ll sys Y l h1 h2]
      by_cases h3 : r / (m * h) = c / (m * h) ∧ r % (m * h) % h = c % (m * h) % h
      · simp only [ite_eq_left h3]
        rw [rdS_sysListCode sys hf hl hi hj]
      · simp only [ite_eq_right h3]
        rw [F.zero_eq]
    · have hx : c - e * (m * h) < n * h := by omega
      have hj : m + (c - e * (m * h)) / h < m + n :=
        Nat.add_lt_add_left (div_lt_of_lt_mul' hx) m
      rw [ite_eq_right h2, ite_eq_left hc, bordAt_tens_lr sys Y l h1 (by omega) hc,
        rdS_sysListCode sys hf hl hi hj,
        ryS_subCode Y hf (mod_lt_of_lt_mul' (mod_lt_of_lt_mul' h1)) (mod_lt_of_lt_mul' hx),
        F.mul_enc]
  · rw [ite_eq_right h1]
    by_cases h2 : c < e * (m * h)
    · have hf := div_lt_of_lt_mul' h2
      have hs := div_lt_of_lt_mul' (mod_lt_of_lt_mul' h2)
      have hj : c % (m * h) / h < m + n := by omega
      have hx : r - e * (m * h) < n * h := by omega
      have hi : m + (r - e * (m * h)) / h < m + n :=
        Nat.add_lt_add_left (div_lt_of_lt_mul' hx) m
      rw [ite_eq_left ⟨hr, h2⟩, bordAt_tens_rl sys Y l (by omega) hr h2]
      by_cases h3 : (r - e * (m * h)) % h = c % (m * h) % h
      · simp only [ite_eq_left h3]
        rw [rdS_sysListCode sys hf hl hi hj]
      · simp only [ite_eq_right h3]
        rw [F.zero_eq]
    · rw [ite_eq_right fun h => h2 h.2, F.zero_eq,
        bordAt_tens_rr sys Y l (by omega) (by omega)]

/-- **`tensCode` is the code of the system of `M(Y)`.** -/
theorem tensCode_eq :
    tensCode F z (sysListCode F z g m n sys) (subCode F z e h Y) g e m n h =
      sysCode F z (tensSys sys Y) := by
  unfold tensCode sysCode
  refine flatMap_range_congr fun v hv => ?_
  rw [tensEnt_eq sys Y (div_lt_of_lt_mul' hv) (div_lt_of_lt_mul' (mod_lt_of_lt_mul' hv))
    (mod_lt_of_lt_mul' (mod_lt_of_lt_mul' hv))]

end Code

section Poly

variable {F : FieldCode}

/-- Reading the list of codes of systems is polynomial-time. -/
theorem rdS_FP {Z Sg : List Bool → List Bool} {G M N Fi L I J : List Bool → ℕ} (hZ : Z ∈ FP)
    (hS : Sg ∈ FP) (hG : UnaryFn G) (hM : UnaryFn M) (hN : UnaryFn N) (hF : UnaryFn Fi)
    (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => rdS F (Z q) (Sg q) (G q) (M q) (N q) (Fi q) (L q) (I q) (J q)) ∈ FP := by
  have hMN := hM.add hN
  have hlen : UnaryFn fun q => sysLen (G q) (M q) (N q) :=
    (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul (hMN.mul hMN)
  exact blockOf_mem_FP (F.w_unary.comp hZ) hS
    ((hF.mul hlen).add ((hL.mul (hMN.mul hMN)).add ((hI.mul hMN).add hJ)))

/-- Reading the code of a substitution is polynomial-time. -/
theorem ryS_FP {Z Ys : List Bool → List Bool} {H Fi A B : List Bool → ℕ} (hZ : Z ∈ FP)
    (hY : Ys ∈ FP) (hH : UnaryFn H) (hF : UnaryFn Fi) (hA : UnaryFn A) (hB : UnaryFn B) :
    (fun q => ryS F (Z q) (Ys q) (H q) (Fi q) (A q) (B q)) ∈ FP :=
  blockOf_mem_FP (F.w_unary.comp hZ) hY ((hF.mul (hH.mul hH)).add ((hA.mul hH).add hB))

/-- An entry of `tensCode` is polynomial-time. -/
theorem tensEnt_FP {Z Sg Ys : List Bool → List Bool} {G E M N H L R C : List Bool → ℕ}
    (hZ : Z ∈ FP) (hS : Sg ∈ FP) (hY : Ys ∈ FP) (hG : UnaryFn G) (hE : UnaryFn E)
    (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H) (hL : UnaryFn L) (hR : UnaryFn R)
    (hC : UnaryFn C) :
    (fun q => tensEnt F (Z q) (Sg q) (Ys q) (G q) (E q) (M q) (N q) (H q) (L q) (R q) (C q))
      ∈ FP := by
  have hMH := hM.mul hH
  have hNt := hE.mul hMH
  have hP := hN.mul hH
  have hzero : (fun q => F.zero (Z q)) ∈ FP := mem_FP_comp hZ F.zero_FP
  unfold tensEnt
  refine FPPred.ite_mem_FP (FPPred.lt hR hNt) (FPPred.ite_mem_FP (FPPred.lt hC hNt)
    (FPPred.ite_mem_FP ((FPPred.eq (hR.div hMH) (hC.div hMH)).and
      (FPPred.eq ((hR.mod hMH).mod hH) ((hC.mod hMH).mod hH)))
      (rdS_FP hZ hS hG hM hN (hR.div hMH) hL ((hR.mod hMH).div hH) ((hC.mod hMH).div hH)) hzero)
    (FPPred.ite_mem_FP (FPPred.lt hC (hNt.add hP))
      (F.mul_FP hZ (rdS_FP hZ hS hG hM hN (hR.div hMH) hL ((hR.mod hMH).div hH)
        (hM.add ((hC.sub hNt).div hH)))
        (ryS_FP hZ hY hH (hR.div hMH) ((hR.mod hMH).mod hH) ((hC.sub hNt).mod hH))) hzero))
    (FPPred.ite_mem_FP ((FPPred.lt hR (hNt.add hP)).and (FPPred.lt hC hNt))
      (FPPred.ite_mem_FP (FPPred.eq ((hR.sub hNt).mod hH) ((hC.mod hMH).mod hH))
        (rdS_FP hZ hS hG hM hN (hC.div hMH) hL (hM.add ((hR.sub hNt).div hH))
          ((hC.mod hMH).div hH)) hzero) hzero)

/-- **`tensCode` is polynomial-time.** -/
theorem tensCode_FP {Z Sg Ys : List Bool → List Bool} {G E M N H : List Bool → ℕ}
    (hZ : Z ∈ FP) (hS : Sg ∈ FP) (hY : Ys ∈ FP) (hG : UnaryFn G) (hE : UnaryFn E)
    (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H) :
    (fun q => tensCode F (Z q) (Sg q) (Ys q) (G q) (E q) (M q) (N q) (H q)) ∈ FP := by
  have hT := (hE.mul (hM.mul hH)).add (hN.mul hH)
  have hTT := hT.mul hT
  have hT' := hT.comp pairFst_mem_FP
  have hTT' := hTT.comp pairFst_mem_FP
  unfold tensCode
  exact flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul hTT)
    (tensEnt_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hS)
      (mem_FP_comp pairFst_mem_FP hY) (hG.comp pairFst_mem_FP) (hE.comp pairFst_mem_FP)
      (hM.comp pairFst_mem_FP) (hN.comp pairFst_mem_FP) (hH.comp pairFst_mem_FP)
      (UnaryFn.idx.div hTT') ((UnaryFn.idx.mod hTT').div hT') ((UnaryFn.idx.mod hTT').mod hT'))

end Poly

end FPNormRank

end Counting
