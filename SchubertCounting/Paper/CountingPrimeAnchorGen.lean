module

public import SchubertCounting.Paper.CountingPrimeWord
public import SchubertCounting.Paper.CountingRankFiniteMain
public import SchubertCounting.Paper.CountingRankLeadingMem
public import SchubertCounting.Paper.CountingRankLeadingTest

/-!
# Evaluation at generic matrices for the anchor generators

If an entry of the image under `E_0` of a generator `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j` had
negative order, evaluation at generic matrices for the `U_i` would preserve that order.

For data `A_f = π^{b_f} B_f((π^{a_i} U_i)_i)`, `Σ = diag(π^{g_j})` over a finite field, `H`
invertible with inverse `H⁻¹`, rows `E_0` and a word `w`, evaluation at generic matrices of a
common size, applied to computations of `H⁻¹`, of `H H⁻¹ - I` and of
`E_0 · wordMat H⁻¹ A w (H⁻¹Σ)` gives a generic size `ℓ` with (`Counting.exists_gen_word`):
* a generic value `H_ℓ'` of `H⁻¹` with `H_ℓ H_ℓ' = 1` (rank clause on `H H⁻¹ - I = 0`);
* for an entry of `E_0 · wordMat H⁻¹ A w (H⁻¹Σ)` of order `o`, the generic value of that entry
  has a nonzero coefficient at `π^o`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix CostChange

/-- A zero matrix has right rank zero. -/
theorem rightRank_zero {m n E : Type*} [Fintype n] [DivisionRing E] :
    rightRank (0 : Matrix m n E) = 0 := by
  have h : mulVecRight (0 : Matrix m n E) = 0 :=
    LinearMap.ext fun f => by rw [mulVecRight_apply, Matrix.zero_mulVec]; rfl
  rw [rightRank, h, LinearMap.range_zero, finrank_bot]

/-- A matrix of rank zero over a field is zero. -/
theorem eq_zero_of_rank_eq_zero {m n R : Type*} [Fintype n] [Field R]
    {M : Matrix m n R} (h : M.rank = 0) : M = 0 := by
  classical
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero] at h
  ext i j
  have hm : M.mulVecLin (Pi.single j 1) ∈ LinearMap.range M.mulVecLin :=
    LinearMap.mem_range_self _ _
  rw [h, Submodule.mem_bot, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hm
  simpa using congrFun hm i

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F) (ℓ : ℕ)

/-- The generic value of `A_f`. -/
noncomputable def genRaw (f : F) :
    Matrix (Fin s) (Fin s) (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField k r ℓ))) :=
  fun i j => (diagonal fun _ => HahnSeries.single (P.b f) 1) *
    ncEval (genC (ℓ := ℓ)) (fun i => genLetter (k := k) ℓ P.a (some i)) (P.B f i j)

/-- The generic value of `E_0`. -/
noncomputable def genObs {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ) :
    Matrix (Fin t) (Fin s) (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField k r ℓ))) :=
  fun i j => (diagonal fun _ => HahnSeries.single (e0 i) 1) *
    ncEval (genC (ℓ := ℓ)) (fun i => genLetter (k := k) ℓ P.a (some i)) (E0 i j)

/-- The generic value of `Σ`. -/
noncomputable def genSigma :
    Matrix (Fin s) (Fin s) (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField k r ℓ))) :=
  fun i j => if i = j then diagonal fun _ => HahnSeries.single (P.g i) 1 else 0

/-- `H = ∑_f A_f` as computations. -/
noncomputable def pencilSumExpr : Matrix (Fin s) (Fin s) (RatExpr k (Option (Fin r))) :=
  fun i j => exprSum ((Finset.univ : Finset F).toList.map fun f => rawExpr P f i j)

/-- `H` is the value of its computations. -/
theorem eval_pencilSumExpr_L (i j : Fin s) :
    (pencilSumExpr P i j).Eval (constL k r) (compLetter P.a) (P.pencilSum i j) := by
  have h := eval_exprSum (constL k r) (compLetter P.a) (fun f => rawExpr P f i j)
    (fun f => P.rawMat k f i j) (Finset.univ : Finset F).toList fun f _ => eval_rawExpr_L P f i j
  rw [Finset.sum_map_toList] at h
  rw [OptData.pencilSum, Matrix.sum_apply]
  exact h

/-- The generic value of `H`. -/
theorem eval_pencilSumExpr_gen (i j : Fin s) :
    (pencilSumExpr P i j).Eval (genC (ℓ := ℓ)) (genLetter (k := k) ℓ P.a)
      ((∑ f, genRaw P ℓ f) i j) := by
  have h := eval_exprSum (genC (ℓ := ℓ)) (genLetter (k := k) ℓ P.a) (fun f => rawExpr P f i j)
    (fun f => genRaw P ℓ f i j) (Finset.univ : Finset F).toList
    fun f _ => eval_rawExpr_gen P f i j
  rw [Finset.sum_map_toList] at h
  rw [Matrix.sum_apply]
  exact h

omit [Fintype F] in
/-- The generic value of `Σ`. -/
theorem eval_sigmaExpr_gen' (i j : Fin s) :
    (sigmaExpr P i j).Eval (genC (ℓ := ℓ)) (genLetter (k := k) ℓ P.a) (genSigma P ℓ i j) :=
  eval_sigmaExpr_gen P i j

variable [Finite k]

/-- **Evaluation at generic matrices for the anchor generators**: a generic inverse of `H` and
preservation of the orders of the entries of `E_0 · wordMat H⁻¹ A w (H⁻¹Σ)`. -/
theorem exists_gen_word {Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))}
    (hH : P.pencilSum * Hi = 1) (hH' : Hi * P.pencilSum = 1) {t : ℕ}
    (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ) (w : List F) :
    ∃ ℓ, 0 < ℓ ∧ ∃ HGi : Matrix (Fin s) (Fin s) (Matrix (Fin ℓ) (Fin ℓ) _),
      (∑ f, genRaw P ℓ f) * HGi = 1 ∧
      ∀ i j (o : ℤ),
        ordL ((P.obsMat E0 e0 * wordMat Hi (P.rawMat k) w (Hi * P.sigmaMat)) i j) = o →
        ∃ α β, ((genObs P ℓ E0 e0 * wordMat HGi (genRaw P ℓ) w (HGi * genSigma P ℓ))
          i j α β).coeff o ≠ 0 := by
  classical
  -- computations of `H⁻¹`
  obtain ⟨M', hM'S, hM'1, -⟩ := exists_inv_mem (piPow_mem_compField P.a)
    ⟨⟨P.pencilSum, Hi, hH, hH'⟩, rfl⟩ fun i j => P.pencilSum_mem_compField i j
  have hHiM : Hi = M' := by
    calc Hi = Hi * (P.pencilSum * M') := by rw [hM'1, mul_one]
      _ = M' := by rw [← mul_assoc, hH', one_mul]
  subst hHiM
  choose Hie hHie using fun i j => mem_compField_iff.mp (hM'S i j)
  let c := constL k r
  let X := compLetter (k := k) P.a
  let eD : Fin s → Fin s → RatExpr k (Option (Fin r)) := fun i j =>
    .add (exprMul (pencilSumExpr P) Hie i j) (.const (if i = j then -1 else 0))
  let eT := exprMul (obsExpr E0 e0) (wordExprM Hie (rawExpr P) w (exprMul Hie (sigmaExpr P)))
  have hD : ∀ i j, (eD i j).Eval c X 0 := fun i j => by
    have h := RatExpr.Eval.add (eval_exprMul c X (eval_pencilSumExpr_L P) hHie i j)
      (RatExpr.Eval.const (c := ⇑c) (X := X) (if i = j then -1 else 0))
    convert h using 1
    rw [hH, Matrix.one_apply]
    split_ifs <;> simp
  have hT : ∀ i j, (eT i j).Eval c X
      ((P.obsMat E0 e0 * wordMat Hi (P.rawMat k) w (Hi * P.sigmaMat)) i j) :=
    eval_exprMul c X (eval_obsExpr_L P E0 e0)
      (eval_wordExprM c X hHie (fun f => eval_rawExpr_L P f) w
        (eval_exprMul c X hHie (eval_sigmaExpr_L P)))
  -- one evaluation at generic matrices for all the entries
  let ex : (Fin s × Fin s) ⊕ (Fin s × Fin s) ⊕ (Fin t × Fin s) → RatExpr k (Option (Fin r)) :=
    Sum.elim (fun p => Hie p.1 p.2) (Sum.elim (fun p => eD p.1 p.2) fun p => eT p.1 p.2)
  obtain ⟨ℓ, hℓ, hfv⟩ := finiteValues_holds k (Or.inl inferInstance) r {P.a}
    ((Fin s × Fin s) ⊕ (Fin s × Fin s) ⊕ (Fin t × Fin s)) Empty (fun _ => 1) (fun _ => 1)
    (fun u => u.elim) (fun u => Matrix.of fun _ _ => ex u) (fun u => u.elim) fun a ha => by
      rw [Finset.mem_singleton] at ha
      subst ha
      refine ⟨fun u _ _ => ?_, fun u => u.elim⟩
      rcases u with p | p | p
      · exact ⟨_, hHie p.1 p.2⟩
      · exact ⟨_, hD p.1 p.2⟩
      · exact ⟨_, hT p.1 p.2⟩
  obtain ⟨h1, h2, h3, -⟩ := hfv P.a (Finset.mem_singleton_self _)
  let cℓ := genC (k := k) (r := r) (ℓ := ℓ)
  let Xℓ := genLetter (k := k) ℓ P.a
  choose HGf hHGf using fun i j => h1 (Sum.inl (i, j)) 0 0
  let HGi : Matrix (Fin s) (Fin s) (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField k r ℓ))) :=
    Matrix.of HGf
  have hHGi' : ∀ i j, (Hie i j).Eval cℓ Xℓ (HGi i j) := hHGf
  refine ⟨ℓ, hℓ, HGi, ?_, fun i j o ho => ?_⟩
  · refine Matrix.ext fun i j => ?_
    have hDg := RatExpr.Eval.add (eval_exprMul cℓ Xℓ (eval_pencilSumExpr_gen P ℓ) hHGi' i j)
      (RatExpr.Eval.const (c := ⇑cℓ) (X := Xℓ) (if i = j then -1 else 0))
    have hr := h3 (Sum.inr (Sum.inl (i, j))) 0 (Matrix.of fun _ _ => _)
      (fun _ _ => hD i j) (fun _ _ => hDg)
    rw [rightRank_zero, zero_mul] at hr
    have h0 := eq_zero_of_rank_eq_zero hr.symm
    have hy : ((∑ f, genRaw P ℓ f) * HGi) i j + cℓ (if i = j then -1 else 0) = 0 :=
      Matrix.ext fun α β => congrFun (congrFun h0 (0, α)) (0, β)
    rw [Matrix.one_apply]
    split_ifs at hy ⊢ with hij
    · rw [map_neg, map_one] at hy
      exact add_neg_eq_zero.mp hy
    · rw [map_zero, add_zero] at hy
      exact hy
  · have hTg := eval_exprMul cℓ Xℓ (eval_obsExpr_gen P E0 e0)
      (eval_wordExprM cℓ Xℓ hHGi' (fun f => eval_rawExpr_gen P f) w
        (eval_exprMul cℓ Xℓ hHGi' (eval_sigmaExpr_gen' P ℓ))) i j
    obtain ⟨-, hdet⟩ := h2 (Sum.inr (Sum.inr (i, j))) 0 0 _
      ((genObs P ℓ E0 e0 * wordMat HGi (genRaw P ℓ) w (HGi * genSigma P ℓ)) i j) o (hT i j) hTg ho
    by_contra hall
    apply hdet
    have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
    have : ((genObs P ℓ E0 e0 * wordMat HGi (genRaw P ℓ) w (HGi * genSigma P ℓ)) i j).map
        (fun z => z.coeff o) = 0 := Matrix.ext fun α β => by
      by_contra hne
      exact hall ⟨α, β, hne⟩
    rw [this, det_zero]

end Counting
