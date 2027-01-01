module

public import SchubertCounting.Paper.CountingFPRoundGal
public import SchubertCounting.Paper.CountingFPNormRankCode
public import SchubertCounting.FPLinearAlgebra.GaussJordanSolveS

/-!
# Solving the cyclic-diagonal systems for rounding

For each member of the substitution and each cyclic diagonal, solve one linear system with
the matrix of conjugates. The solutions are the coefficients before the trial replacements.
-/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LinearProgramming SkewFields SkewFP Matrix

private theorem solveS_drop_eq {F : FieldCode} {z : List Bool} {h : ℕ}
    (A : ℕ → ℕ → F.K z) (y x : ℕ → F.K z) (hA : IsUnit (toMat A h h))
    (hx : Solves A h h x y) :
    (F.solveS z h h (F.matEnc z A h h) (F.vecEnc z y h)).drop 1 = F.vecEnc z x h := by
  let M := gjRun h (h + 1) (augMat A y h)
  let d := rowStart M h (h + 1)
  have hfree : pivAt M (h + 1) d h = d := by
    by_contra hn
    exact FPLinearAlgebra.not_solves_of_piv (A := A) (y := y) h h hn x hx
  let xc := solveVec M h d
  have hc : Solves A h h xc y :=
    FPLinearAlgebra.solves_of_free (A := A) (y := y) h h hfree
  have heq (p : ℕ → F.K z) (hp : Solves A h h p y) :
      toMat A h h *ᵥ (fun i : Fin h => p i) = fun i : Fin h => y i := by
    funext i
    change ∑ j : Fin h, A i j * p j = y i
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => A i j * p j) h]
    exact hp i i.isLt
  have he := (isUnit_iff_mulVec_eq_zero _).mp hA
    ((fun i : Fin h => xc i) - (fun i : Fin h => x i))
    (by rw [mulVec_sub, heq xc hc, heq x hx, sub_self])
  rw [FieldCode.solveS_enc]
  change F.vecEnc z xc h = _
  unfold FieldCode.vecEnc
  refine List.flatMap_congr fun i hi => ?_
  have hv := congrFun (sub_eq_zero.mp he) (⟨i, List.mem_range.mp hi⟩ : Fin h)
  rw [show xc i = x i from hv]

/-- The right side on cyclic diagonal `j` of matrix `f`. -/
def roundDiagS (F : FieldCode) (z ys : List Bool) (h f j : ℕ) : List Bool :=
  (List.range h).flatMap fun q => ryS F z ys h f ((q + j) % h) q

/-- Read one coefficient of a solved cyclic-diagonal system. -/
def roundSolveEntS (F : FieldCode) (z ys gal : List Bool) (h f j l : ℕ) : List Bool :=
  blockOf (F.w z) ((F.solveS z h h gal (roundDiagS F z ys h f j)).drop 1) l

/-- Row-major code of all the solved coefficients. -/
def roundSolveS (F : FieldCode) (z ys gal : List Bool) (e h : ℕ) : List Bool :=
  (List.range (e * (h * h))).flatMap fun v =>
    roundSolveEntS F z ys gal h (v / (h * h)) (v % (h * h) / h) (v % (h * h) % h)

section Spec

variable {K : Type*} [Field K] {F : FieldCode} {z : List Bool} [Algebra K (F.K z)]
  {m e : ℕ} (σ : F.K z ≃ₐ[K] F.K z) (b : Module.Basis (Fin (m + 1)) K (F.K z))
  (Y : Fin e → Matrix (Fin (m + 1)) (Fin (m + 1)) (F.K z))

/-- The entries of a cyclic diagonal, extended by zero. -/
def roundDiagY (f j q : ℕ) : F.K z :=
  if h : f < e ∧ j < m + 1 ∧ q < m + 1 then
    Y ⟨f, h.1⟩ (⟨q, h.2.2⟩ + ⟨j, h.2.1⟩) ⟨q, h.2.2⟩ else 0

/-- The solution on a diagonal is given by the inverse matrix of conjugates. -/
noncomputable def roundDiagSol (f j l : ℕ) : F.K z :=
  if hl : l < m + 1 then
    ((galMat σ b)⁻¹ *ᵥ fun q : Fin (m + 1) => roundDiagY Y f j q) ⟨l, hl⟩ else 0

/-- The diagonal solution solves the system with the matrix of conjugates. -/
theorem roundDiagSol_spec (hσ : orderOf σ = m + 1) (f j : ℕ) :
    Solves (roundGalAt σ b) (m + 1) (m + 1) (roundDiagSol σ b Y f j) (roundDiagY Y f j) := by
  have hG := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_galMat σ hσ b))
  have hv : galMat σ b *ᵥ ((galMat σ b)⁻¹ *ᵥ fun q : Fin (m + 1) => roundDiagY Y f j q) =
      fun q : Fin (m + 1) => roundDiagY Y f j q := by
    rw [mulVec_mulVec, hG, one_mulVec]
  intro q hq
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [roundGalAt, roundDiagSol, Fin.isLt, dite_eq_left, galMat, Matrix.mulVec, dotProduct]
    using congrFun hv (⟨q, hq⟩ : Fin (m + 1))

private theorem roundDiagS_eq {f j : ℕ} (hf : f < e) (hj : j < m + 1) :
    roundDiagS F z (subCode F z e (m + 1) Y) (m + 1) f j =
      F.vecEnc z (roundDiagY Y f j) (m + 1) := by
  refine List.flatMap_congr fun q hq => ?_
  have hq' := List.mem_range.mp hq
  have hqj := Nat.mod_lt (q + j) (Nat.succ_pos m)
  rw [ryS_subCode Y hf hqj hq']
  simp only [yAt, roundDiagY, hf, hj, hq', hqj, true_and, dite_eq_left]
  rfl

/-- The solved coefficients encoded by `roundSolveS`. -/
theorem roundSolveS_eq (hσ : orderOf σ = m + 1) :
    roundSolveS F z (subCode F z e (m + 1) Y)
        (F.matEnc z (roundGalAt σ b) (m + 1) (m + 1)) e (m + 1) =
      F.vecEnc z (fun v => roundDiagSol σ b Y (v / ((m + 1) * (m + 1)))
        (v % ((m + 1) * (m + 1)) / (m + 1)) (v % ((m + 1) * (m + 1)) % (m + 1)))
        (e * ((m + 1) * (m + 1))) := by
  have hG : toMat (roundGalAt σ b) (m + 1) (m + 1) = galMat σ b := by
    ext q l
    change roundGalAt σ b q l = _
    rw [roundGalAt, dite_eq_left l.isLt]
    rfl
  refine List.flatMap_congr fun v hv => ?_
  have hv' := List.mem_range.mp hv
  have hf := div_lt_of_lt_mul' hv'
  have hj := div_lt_of_lt_mul' (mod_lt_of_lt_mul' hv')
  have hl := mod_lt_of_lt_mul' (mod_lt_of_lt_mul' hv')
  rw [roundSolveEntS, roundDiagS_eq Y hf hj,
    solveS_drop_eq _ _ _ (hG.symm ▸ isUnit_galMat σ hσ b) (roundDiagSol_spec σ b Y hσ _ _),
    F.blockOf_vecEnc z _ hl]

end Spec

/-- Solving every coded cyclic diagonal is polynomial-time. -/
theorem roundSolveS_FP {F : FieldCode} {Z Ys Gal : List Bool → List Bool}
    {E H : List Bool → ℕ} (hZ : Z ∈ FP) (hY : Ys ∈ FP) (hG : Gal ∈ FP)
    (hE : UnaryFn E) (hH : UnaryFn H) :
    (fun q => roundSolveS F (Z q) (Ys q) (Gal q) (E q) (H q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hz₂ : (fun q => Z (pairFst (pairFst q))) ∈ FP := mem_FP_comp ctx₂_mem_FP hZ
  have hy₂ : (fun q => Ys (pairFst (pairFst q))) ∈ FP := mem_FP_comp ctx₂_mem_FP hY
  have hH' := hH.comp pairFst_mem_FP
  have hHH := hH'.mul hH'
  have hf := UnaryFn.idx.div hHH
  have hj := (UnaryFn.idx.mod hHH).div hH'
  have hl := (UnaryFn.idx.mod hHH).mod hH'
  have hd : (fun q => roundDiagS F (Z (pairFst q)) (Ys (pairFst q)) (H (pairFst q))
      ((pairSnd q).length / (H (pairFst q) * H (pairFst q)))
      ((pairSnd q).length % (H (pairFst q) * H (pairFst q)) / H (pairFst q))) ∈ FP := by
    unfold roundDiagS
    exact flatMap_range_mem_FP' hH'
      (ryS_FP hz₂ hy₂
        (hH'.comp pairFst_mem_FP) (hf.comp pairFst_mem_FP)
        ((UnaryFn.idx.add (hj.comp pairFst_mem_FP)).mod (hH'.comp pairFst_mem_FP)) UnaryFn.idx)
  exact flatMap_range_mem_FP' (hE.mul (hH.mul hH))
    (blockOf_mem_FP (F.w_unary.comp hZ')
      (drop_mem_FP (F.solveS_FP hZ' (mem_FP_comp pairFst_mem_FP hG) hd hH' hH') (UnaryFn.const 1))
      hl)

end Counting.FPNormRank
