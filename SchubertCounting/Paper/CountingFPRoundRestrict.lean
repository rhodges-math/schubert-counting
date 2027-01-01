module

public import SchubertCounting.Paper.CountingFPNormRank
public import SchubertCounting.Paper.CountingFPRoundTrials

/-!
# Rank tests on whole-block squares

Restricting the input and output indices of each coefficient system gives the tensor matrix
restricted to the selected whole block columns and rows. The operation just reads entries of
the coefficient system codes.
-/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LinearProgramming SkewFields SkewFP Matrix

/-- The restriction of a system to chosen outputs and inputs. -/
def roundRestrictSys {K : Type*} {g m n k : ℕ}
    (sys : LinSystem K (Fin g) (Fin m) (Fin n) (Fin n)) (R S : Fin k → Fin n) :
    LinSystem K (Fin g) (Fin m) (Fin k) (Fin k) :=
  ⟨sys.Q₀, sys.Qℓ, sys.B.submatrix id S, sys.C.submatrix R id⟩

private theorem bordL_roundRestrictSys {K : Type*} [Field K] {g m n k : ℕ}
    (sys : LinSystem K (Fin g) (Fin m) (Fin n) (Fin n)) (R S : Fin k → Fin n) (l : ℕ) :
    bordL (roundRestrictSys sys R S) l = (bordL sys l).submatrix (Sum.map id R) (Sum.map id S) := by
  unfold bordL
  split_ifs
  · ext (i | i) (j | j) <;> simp [LinSystem.bord₀, roundRestrictSys]
  · ext (i | i) (j | j) <;> simp [LinSystem.bordℓ, roundRestrictSys]
  · ext i j
    simp

/-- A state index is unchanged. A nonstate index is read from the list of selected indices. -/
def roundRestrictIdx (m : ℕ) (r : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < m then i else m + r (i - m)

private theorem roundRestrictIdx_spec {m k n : ℕ} (R : Fin k → Fin n)
    (r : ℕ → ℕ) (hr : ∀ i : Fin k, r i = R i) {i : ℕ} (hi : i < m + k) :
    ∃ hx : roundRestrictIdx m r i < m + n,
      finSumFinEquiv.symm (⟨roundRestrictIdx m r i, hx⟩ : Fin (m + n)) =
        Sum.map id R (finSumFinEquiv.symm (⟨i, hi⟩ : Fin (m + k))) := by
  by_cases h : i < m
  · refine ⟨by simp only [roundRestrictIdx, ite_eq_left h]; omega, ?_⟩
    simp only [roundRestrictIdx, ite_eq_left h, fsum_lt h, Sum.map_inl, id_eq]
  · let j : Fin k := ⟨i - m, by omega⟩
    have hj := hr j
    refine ⟨by simpa only [roundRestrictIdx, ite_eq_right h, ← show j.val = i - m from rfl, hj]
      using Nat.add_lt_add_left (R j).isLt m, ?_⟩
    simp only [roundRestrictIdx, ite_eq_right h, ← show j.val = i - m from rfl, hj,
      finSumFinEquiv_symm_natAdd' (R j).isLt, fsum_ge (show m ≤ i by omega), Sum.map_inr]

/-- Read the restricted coefficient systems from their full codes. -/
def roundRestrictCode (F : FieldCode) (z σ : List Bool) (g e m n k : ℕ)
    (r s : ℕ → ℕ) : List Bool :=
  (List.range (e * sysLen g m k)).flatMap fun v =>
    rdS F z σ g m n (v / sysLen g m k) (v % sysLen g m k / ((m + k) * (m + k)))
      (roundRestrictIdx m r (v % sysLen g m k % ((m + k) * (m + k)) / (m + k)))
      (roundRestrictIdx m s (v % sysLen g m k % ((m + k) * (m + k)) % (m + k)))

/-- The restricted code is the code of the restricted systems. -/
theorem roundRestrictCode_eq {F : FieldCode} {z : List Bool} {g e m n k : ℕ}
    (sys : Fin e → LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n))
    (R S : Fin k → Fin n) (r s : ℕ → ℕ)
    (hr : ∀ i : Fin k, r i = R i) (hs : ∀ i : Fin k, s i = S i) :
    roundRestrictCode F z (sysListCode F z g m n sys) g e m n k r s =
      sysListCode F z g m k (fun f => roundRestrictSys (sys f) R S) := by
  unfold roundRestrictCode sysListCode
  refine List.flatMap_congr fun v hv => ?_
  have hv' := List.mem_range.mp hv
  have hf := div_lt_of_lt_mul' hv'
  have hlt := mod_lt_of_lt_mul' hv'
  have hl : v % sysLen g m k / ((m + k) * (m + k)) < 2 * g + 1 := div_lt_of_lt_mul' hlt
  have ht : v % sysLen g m k % ((m + k) * (m + k)) < (m + k) * (m + k) :=
    mod_lt_of_lt_mul' hlt
  have hi := div_lt_of_lt_mul' ht
  have hj := mod_lt_of_lt_mul' ht
  obtain ⟨hri, eri⟩ := roundRestrictIdx_spec R r hr hi
  obtain ⟨hsj, esj⟩ := roundRestrictIdx_spec S s hs hj
  rw [← sysListCode, rdS_sysListCode sys hf hl hri hsj]
  congr 1
  rw [sysAt, dite_eq_left hf, sysAt, dite_eq_left hf, bordAt_eq_bordL, dite_eq_left ⟨hri, hsj⟩,
    bordAt_eq_bordL, dite_eq_left ⟨hi, hj⟩, eri, esj, bordL_roundRestrictSys]
  rfl

/-- Reading the restricted code is polynomial-time. -/
theorem roundRestrictCode_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {G E M N K : List Bool → ℕ} {R S : List Bool → ℕ → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G) (hE : UnaryFn E)
    (hM : UnaryFn M) (hN : UnaryFn N) (hK : UnaryFn K)
    (hR : ∀ {J}, UnaryFn J → UnaryFn (fun q => R (pairFst q) (J q)))
    (hS : ∀ {J}, UnaryFn J → UnaryFn (fun q => S (pairFst q) (J q))) :
    (fun q => roundRestrictCode F (Z q) (X q) (G q) (E q) (M q) (N q) (K q) (R q) (S q)) ∈
      FP := by
  have hm := hM.comp pairFst_mem_FP
  have hw := hM.add hK
  have hl : UnaryFn fun q => sysLen (G q) (M q) (K q) :=
    (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul (hw.mul hw)
  have hv := UnaryFn.idx.mod (hl.comp pairFst_mem_FP)
  have hp := (hw.mul hw).comp pairFst_mem_FP
  have hr := (hv.mod hp).div (hw.comp pairFst_mem_FP)
  have hs := (hv.mod hp).mod (hw.comp pairFst_mem_FP)
  apply flatMap_range_mem_FP' (hE.mul hl)
  exact rdS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
    (hG.comp pairFst_mem_FP) hm (hN.comp pairFst_mem_FP)
    (UnaryFn.idx.div (hl.comp pairFst_mem_FP)) (hv.div hp)
    (UnaryFn.ite (FPPred.lt hr hm) hr (hm.add (hR (hr.sub hm))))
    (UnaryFn.ite (FPPred.lt hs hm) hs (hm.add (hS (hs.sub hm))))

/-- The rank query for a square on selected whole block rows and columns. -/
def roundRestrictRankS {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)
    (z σ : List Bool) (e m n h k : ℕ) (ys : List Bool) (r s : ℕ → ℕ) : ℕ :=
  normRankS O z (roundRestrictCode F z σ (G z) e m n k r s) e m k h ys

/-- The restricted query computes the rank of the selected whole-block square. -/
theorem roundRestrictRankS_eq {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)
    (z : List Bool) {e m n h k : ℕ}
    (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
    (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
    (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
    (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z)))
    (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
    (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))
    (R S : Fin k → Fin n) (r s : ℕ → ℕ) (hr : ∀ i : Fin k, r i = R i)
    (hs : ∀ i : Fin k, s i = S i) (hD : widthD (G z) (e * (m * h) + k * h) ≤ D z) :
    roundRestrictRankS O z (sysListCode F z (G z) m n sys) e m n h k
        (subCode F z e h Y) r s = rightRank (wholeSub (tensMat C Y) R S) := by
  have hC' (f : Fin e) :
      ((C f).submatrix R S).map (skewInc _ _) =
        (roundRestrictSys (sys f) R S).outMat 0 * Qi f *
          (roundRestrictSys (sys f) R S).inMat 0 := by
    rw [← Matrix.submatrix_map, hC f]
    ext i j
    rfl
  rw [roundRestrictRankS, roundRestrictCode_eq sys R S r s hr hs,
    normRankS_eq O z (fun f => roundRestrictSys (sys f) R S) Qi h₁ h₂ _ hC' Y hD]
  rfl

end Counting.FPNormRank
