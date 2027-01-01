module

public import SchubertCounting.Paper.CountingOpTransferSolve
public import SchubertCounting.Paper.CountingOpTransferCriteria
public import SchubertCounting.Paper.CountingGenRealAlgValuation
public import SchubertCounting.Paper.CountingSpecCoefficient

/-! # The valuations `μ_τ` on `D` (proof of Proposition 5.36)

`ν_τ` is the Gauss valuation on `K(q, H, T)` over `K` with values `Val_{ω^δ}(L)` on `q`, `τ` on
the entries of the `H_i` and `ω_a^δ` on the entries of `T_a` (`eVal`); `μ_τ` is the valuation
on `D` of Proposition 5.31(ii) (`exists_mu`).

* `mu_xD`, `mu_yD`: for `τ ≥ 0`, `μ_τ(q_i(1 + H_i)) = Val_{ω^δ}(L)_i`, since
  `min_{b,c} ν_τ((1 + H_i)_{bc}) = 0`; `mu_zD`: `μ_τ(T_a) = ω_a^δ`.
* `transfer_output`: **(5.41)**, `μ_τ(g_p) = d_p(τ)` for the solution `g` of `exists_sol`.
* `piecewiseAffineOn_finset_inf'`: a minimum of continuous piecewise affine functions is
  continuous and piecewise affine; `mu_piecewise`: `τ ↦ μ_τ(g_p)` is, on `[0, ∞)`.
-/

@[expose] public section

namespace Counting.OpTransfer

open MvPolynomial Matrix Spec GaussSeries GenReal CyclicText Incidence Finset

noncomputable section

section Piecewise

/-- The minimum of finitely many continuous piecewise affine functions on an interval is
continuous and piecewise affine. -/
theorem piecewiseAffineOn_finset_inf' {κ : Type*} [Fintype κ] [DecidableEq κ] {I : Set ℝ}
    (hI : I.OrdConnected) (S : Finset κ) (hS : S.Nonempty) (f : κ → ℝ → ℝ)
    (hf : ∀ k, PiecewiseAffineOn I (f k)) :
    PiecewiseAffineOn I fun τ => S.inf' hS fun k => f k τ := by
  obtain ⟨-, M, J, s, c, hJ, hcov, hfit⟩ := piecewiseAffineFamilyOn_of_forall hI (v := fun τ k =>
    f k τ) hf
  choose _ m' J' s' c' hJ' hcov' hfit' using fun j => piecewiseAffineOn_inf' (hJ j) S hS (s j)
    (c j)
  let e := Fintype.equivFin (Σ j : Fin M, Fin (m' j))
  refine ⟨ContinuousOn.finset_inf'_apply hS fun k _ => (hf k).1, Fintype.card _,
    fun x => J' (e.symm x).1 (e.symm x).2, fun x => s' (e.symm x).1 (e.symm x).2,
    fun x => c' (e.symm x).1 (e.symm x).2, fun x => hJ' _ _, ?_, fun x τ hτ => ?_⟩
  · rw [hcov, e.symm.surjective.iUnion_comp (fun x => J' x.1 x.2), Set.iUnion_sigma]
    exact Set.iUnion_congr fun j => hcov' j
  · have hτJ : τ ∈ J (e.symm x).1 := (hcov' _).symm ▸ Set.mem_iUnion.mpr ⟨_, hτ⟩
    rw [← hfit' _ _ τ hτ]
    refine Finset.inf'_congr hS rfl fun k _ => ?_
    exact congrFun (hfit _ τ hτJ) k

/-- The minimum of the values of finitely many elements, not all zero, is the minimum of the
finite values of the nonzero ones. -/
theorem inf_eq_coe_inf' {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    (ν : AddValuation F (WithTop ℝ)) (x : ι → F)
    (hS : (Finset.univ.filter fun k => x k ≠ 0).Nonempty) :
    (Finset.univ.inf fun k => ν (x k)) =
      ↑((Finset.univ.filter fun k => x k ≠ 0).inf' hS fun k => val0 ν (x k)) := by
  rw [Finset.coe_inf']
  refine le_antisymm (Finset.le_inf fun k hk => ?_) (Finset.le_inf fun k _ => ?_)
  · rw [Function.comp_apply, coe_val0 ν (Finset.mem_filter.mp hk).2]
    exact Finset.inf_le (mem_univ k)
  · by_cases hk : x k = 0
    · rw [hk, AddValuation.map_zero]
      exact le_top
    · rw [← coe_val0 ν hk]
      exact Finset.inf_le (f := WithTop.some ∘ fun k => val0 ν (x k))
        (Finset.mem_filter.mpr ⟨mem_univ k, hk⟩)

end Piecewise

section Mu

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n)) (m : ℕ) (K : Type) [Field K]

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ
local notation "pv" => paramCount α ζ
local notation "pu" => paramCount α′ ζ
local notation "GV" => GVar m (Fin (numParams α α′ ζ)) (ZIdx u v w)
local notation "D" => realAlg K m (GVar m (Fin (numParams α α′ ζ)) (ZIdx u v w))
local notation "iD" => realIota K m (GVar m (Fin (numParams α α′ ζ)) (ZIdx u v w))
local notation "rE" => realEmb K m (Fin (numParams α α′ ζ)) (ZIdx u v w)
local notation "Idx" => Fin (m + 1) × Fin (m + 1)

/-- The Gauss valuation `ν_τ` on `K(q, H, T)` over `K`: `Val_{ω^δ}(L)` on `q`, `τ` on the entries
of the `H_i`, `ω_a^δ` on the entries of `T_a`. -/
def eVal (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ τ : ℝ) :
    AddValuation (EField u v w m K) (WithTop ℝ) :=
  Counting.weightedGaussFrac zeroConstantValuation (gaussCosts (eWeights u v w m L ω δ τ))

/-- The valuation `μ_τ` on `D` of Proposition 5.31(ii) for `ν_τ`. -/
theorem exists_mu (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ τ : ℝ) :
    ∃ μ : AddValuation D (WithTop ℝ), ∀ (A : D)
      (B : Matrix (Fin (m + 1)) (Fin (m + 1)) (EField u v w m K)), iD A = B.map rE →
        μ A = Finset.univ.inf fun ij : Idx => eVal u v w m K L ω δ τ (B ij.1 ij.2) :=
  realAlg_valuation K m (Fin d) (ZIdx u v w) _ _

/-- The valuation of a variable is its weight. -/
theorem eVal_X (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ τ : ℝ) (x : GV) :
    eVal u v w m K L ω δ τ (algebraMap (MvPolynomial GV K) (EField u v w m K) (X x)) =
      ↑(eWeights u v w m L ω δ τ x) := by
  rw [eVal, weightedGaussFrac_algebraMap, ← weightedGaussVal_apply, weightedGaussVal_X]

/-- `ν_τ(1 + h) = 0` for an entry `h` of value `τ ≥ 0`. -/
theorem eVal_one_add (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ τ : ℝ) (x : GV)
    (hx : 0 ≤ eWeights u v w m L ω δ τ x) :
    eVal u v w m K L ω δ τ (1 + algebraMap (MvPolynomial GV K) (EField u v w m K) (X x)) = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← map_one (algebraMap (MvPolynomial GV K) (EField u v w m K)), ← map_add, eVal,
      weightedGaussFrac_algebraMap]
    refine (weightedGauss_le_term _ _ _ 0).trans_eq ?_
    have hc : (1 + X x : MvPolynomial GV K).coeff 0 = 1 := by simp
    rw [weightedTerm, hc, AddValuation.map_one, map_zero, WithTop.coe_zero, add_zero]
  · refine le_trans ?_ (AddValuation.map_add _ _ _)
    rw [AddValuation.map_one, eVal_X]
    exact le_min le_rfl (WithTop.coe_nonneg.mpr hx)

/-- `min_{b,c} ν_τ((1 + H_i)_{bc}) = 0` for `τ ≥ 0`. -/
theorem eVal_one_add_genZ (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : Fin d) :
    (Finset.univ.inf fun bc : Idx => eVal u v w m K L ω δ τ
      ((1 + genZ K m (Fin d) (ZIdx u v w) (Sum.inl i)) bc.1 bc.2)) = 0 := by
  refine le_antisymm ((Finset.inf_le (mem_univ (0, 0))).trans_eq ?_) (Finset.le_inf fun bc _ => ?_)
  · rw [Matrix.add_apply, Matrix.one_apply_eq]
    exact eVal_one_add u v w m K L ω δ τ _ hτ
  · rw [Matrix.add_apply]
    refine le_trans ?_ (AddValuation.map_add _ _ _)
    refine le_min ?_ ?_
    · rw [Matrix.one_apply]
      split_ifs
      · rw [AddValuation.map_one]
      · rw [AddValuation.map_zero]
        exact le_top
    · rw [genZ, eVal_X]
      exact WithTop.coe_nonneg.mpr hτ

omit [Field K] in
private theorem inf_const_add {ι : Type*} [Fintype ι] (a : WithTop ℝ) (f : ι → WithTop ℝ)
    (hf : Finset.univ.inf f = 0) [Nonempty ι] : (Finset.univ.inf fun x => a + f x) = a := by
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty f
  refine le_antisymm ((Finset.inf_le (mem_univ x₀)).trans_eq ?_) (Finset.le_inf fun x _ => ?_)
  · rw [← hx₀, hf, add_zero]
  · exact le_add_of_nonneg_right (hf ▸ Finset.inf_le (mem_univ x))

private theorem map_smul_mat {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (c : R)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : (c • B).map f = f c • B.map f := by
  ext
  simp [Matrix.smul_apply, map_mul]

/-- For `τ ≥ 0`, `μ_τ(x_i(1 + H_i)) = Val_{ω^δ}(L)_i`. -/
theorem mu_xD (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (μ : AddValuation D (WithTop ℝ))
    (hμ : ∀ (A : D) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) (EField u v w m K)), iD A = B.map rE →
      μ A = Finset.univ.inf fun ij : Idx => eVal u v w m K L ω δ τ (B ij.1 ij.2)) (i : Fin pv) :
    μ (xD u v w m K i) = ↑(realPriority δ b (L.values ω (Fin.castAdd pu i))) := by
  rw [hμ _ (genQv K m (Fin d) (ZIdx u v w) (Fin.castAdd pu i) • eX u v w m K i)
    (by rw [iD_xD, map_smul_mat])]
  simp only [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul]
  exact (inf_const_add _ _ (eVal_one_add_genZ u v w m K L ω δ hτ _)).trans
    (eVal_X u v w m K L ω δ τ (Sum.inl _))

/-- For `τ ≥ 0`, `μ_τ(y_j(1 + H_{ℓ(v)+j})) = Val_{ω^δ}(L)_{ℓ(v)+j}`. -/
theorem mu_yD (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (μ : AddValuation D (WithTop ℝ))
    (hμ : ∀ (A : D) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) (EField u v w m K)), iD A = B.map rE →
      μ A = Finset.univ.inf fun ij : Idx => eVal u v w m K L ω δ τ (B ij.1 ij.2)) (j : Fin pu) :
    μ (yD u v w m K j) = ↑(realPriority δ b (L.values ω (Fin.natAdd pv j))) := by
  rw [hμ _ (genQv K m (Fin d) (ZIdx u v w) (Fin.natAdd pv j) •
    (1 + genZ K m (Fin d) (ZIdx u v w) (Sum.inl (Fin.natAdd pv j))))
    (by rw [iD_yD, map_smul_mat, eY, transpose_map, transpose_transpose])]
  simp only [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul]
  exact (inf_const_add _ _ (eVal_one_add_genZ u v w m K L ω δ hτ _)).trans
    (eVal_X u v w m K L ω δ τ (Sum.inl _))

/-- `μ_τ(T_a) = ω_a^δ`. -/
theorem mu_zD (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ τ : ℝ)
    (μ : AddValuation D (WithTop ℝ))
    (hμ : ∀ (A : D) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) (EField u v w m K)), iD A = B.map rE →
      μ A = Finset.univ.inf fun ij : Idx => eVal u v w m K L ω δ τ (B ij.1 ij.2))
    (a : AllowedPos ζ) :
    μ (zD u v w m K (Sum.inr a)) = ↑(realPriority δ b (ω (anchorRows ζ L a))) := by
  rw [hμ _ _ (iD_zD u v w m K _)]
  simp only [genZ, eVal_X]
  exact Finset.inf_const (Finset.univ_nonempty : (Finset.univ : Finset Idx).Nonempty)
    (↑(realPriority δ b (ω (anchorRows ζ L a))) : WithTop ℝ)

/-- **(5.41).** For `τ ≥ 0`, `μ_τ(g_p) = min_{i,j} ν_τ((G_p)_{ij}) = d_p(τ)`. -/
theorem transfer_output (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (μ : AddValuation D (WithTop ℝ))
    (hμ : ∀ (A : D) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) (EField u v w m K)), iD A = B.map rE →
      μ A = Finset.univ.inf fun ij : Idx => eVal u v w m K L ω δ τ (B ij.1 ij.2))
    (hA : IsUnit (opAnchor α α′ ζ L (genQv K m (Fin d) (ZIdx u v w)) (eX u v w m K)
      (eY u v w m K)))
    (S : AllowedPos ζ → D) (hS : ∀ f, solMat u v w m K S (anchorRows ζ L f).row
      (anchorRows ζ L f).col = zD u v w m K (Sum.inr f)) (p : LowerPos n) :
    μ (solMat u v w m K S p.row p.col) = opMin u v w m K L ω δ τ p := by
  rw [hμ _ _ (sol_image u v w m K L hA S hS p)]
  exact psiE_val u v w m K L ω δ hτ p

omit [Field K] in
private theorem piecewiseAffineOn_const {I : Set ℝ} (hI : I.OrdConnected) (c : ℝ) :
    PiecewiseAffineOn I fun _ => c :=
  ⟨continuousOn_const, 1, fun _ => I, fun _ => 0, fun _ => c, fun _ => hI,
    (Set.iUnion_const I).symm, fun _ τ _ => by ring⟩

/-- For the solution `g` of `exists_sol` with nonzero lower triangular entries, the values
`τ ↦ μ_τ(g_p)` are continuous and piecewise affine on `[0, ∞)`: by (5.41) and (5.40) each is the
minimum of the values of the nonzero entries of `G_p`, each piecewise affine by Lemma 5.13(i). -/
theorem mu_piecewise (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ : ℝ)
    (μ : ℝ → AddValuation D (WithTop ℝ))
    (hμ : ∀ τ, ∀ (A : D) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) (EField u v w m K)),
      iD A = B.map rE →
        μ τ A = Finset.univ.inf fun ij : Idx => eVal u v w m K L ω δ τ (B ij.1 ij.2))
    (hA : IsUnit (opAnchor α α′ ζ L (genQv K m (Fin d) (ZIdx u v w)) (eX u v w m K)
      (eY u v w m K)))
    (S : AllowedPos ζ → D) (hS : ∀ f, solMat u v w m K S (anchorRows ζ L f).row
      (anchorRows ζ L f).col = zD u v w m K (Sum.inr f))
    (hg0 : ∀ e : LowerPos n, solMat u v w m K S e.row e.col ≠ 0) :
    PiecewiseAffineFamilyOn (Set.Ici 0)
      fun τ (e : LowerPos n) => val0 (μ τ) (solMat u v w m K S e.row e.col) := by
  classical
  refine piecewiseAffineFamilyOn_of_forall Set.ordConnected_Ici fun e => ?_
  have hS' : (Finset.univ.filter fun k => pathVec u v w (m + 1) K L e k ≠ 0).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    apply hg0 e
    apply realIota_injective
    rw [sol_image u v w m K L hA S hS e, map_zero]
    ext i j
    rw [← pathEmb_psi u v w m K L e, Matrix.map_apply, Matrix.map_apply, pathPsi_apply,
      not_not.mp (hne (mem_univ _)), map_zero, map_zero]
    rfl
  refine (piecewiseAffineOn_finset_inf' Set.ordConnected_Ici _ hS'
    (fun k τ => val0 (pathVal u v w (m + 1) K L ω δ τ) (pathVec u v w (m + 1) K L e k))
    fun k => ?_).congr fun τ hτ => ?_
  · by_cases hk : pathVec u v w (m + 1) K L e k = 0
    · refine (piecewiseAffineOn_const Set.ordConnected_Ici 0).congr fun τ _ => ?_
      change 0 = val0 _ _
      rw [hk, val0, AddValuation.map_zero]
      rfl
    · exact coefficient_affine (ordZero K (HVar u v w (m + 1))) _ hk
  · have hτ' : (0 : ℝ) ≤ τ := hτ
    change _ = val0 (μ τ) _
    rw [val0, transfer_output u v w m K L ω δ hτ' (μ τ) (hμ τ) hA S hS e, opMin,
      ← matrix_valuation_path u v w (m + 1) K m.succ_pos L ω δ τ e,
      inf_eq_coe_inf' _ _ hS', WithTop.untopD_coe]

end Mu

end

end Counting.OpTransfer
