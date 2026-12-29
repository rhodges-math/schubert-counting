import SchubertCounting.Paper.CountingCyclicKernelRank

/-! # Singular specializations give a polynomial kernel vector ((7.30))

Let `B(z)` be a square matrix of size `N` over `E[z]` whose entries have degree at most one, and
suppose `B(ξ_i)` is singular at `N + 1` distinct central points `ξ_0, …, ξ_N`.

* `cycEvalMap` is the evaluation map (7.30) on columns `p(z) = ∑_{j<N} p_j z^j`:
  `p ↦ (B(ξ_i) p(ξ_i))_i ∈ ∏_i im B(ξ_i)`. The domain has dimension `N²`, the target at most
  `(N + 1)(N - 1)`, so its kernel is nontrivial (`cycEvalMap_ker`);
* `cycPoly_eq_zero`: a polynomial of degree at most `N` over `E` vanishing at `N + 1` distinct
  central points is zero, so `p` in that kernel satisfies `B(z) p(z) = 0` (`cycPoly_kernel`);
* `cycFrac_injective`: `E[z]` embeds in `E(z)`, so `ker B(z)` over `E(z)` is nonzero
  (`cycFrac_nullity_pos`);
* `cycSingular_iterate`: by (7.29), singularity of `A_sq(β)` propagates to every
  `A_sq(τ^i β)`.
-/

namespace Counting

open CentralMultivar Matrix Polynomial SkewFields Module

noncomputable section

attribute [local instance] sqFracDivisionRing

variable {E M : Type*} [DivisionRing E] [Field M] [Algebra M E]

private theorem cycNot_isUnit_map (ρ : E →+* E) {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n E} (hB : ¬ IsUnit B) : ¬ IsUnit (B.map ρ) := by
  obtain ⟨v, hv, hBv⟩ := exists_ker_of_not_isUnit hB
  rw [isUnit_iff_mulVec_eq_zero]
  intro h
  apply hv
  have hz := h (ρ ∘ v) (by
    funext i
    rw [← RingHom.map_mulVec, hBv]
    simp)
  funext i
  have hi := congrFun hz i
  rw [Function.comp_apply, Pi.zero_apply, map_eq_zero_iff ρ ρ.injective] at hi
  exact hi

/-- A polynomial of degree at most `N` over `E` vanishing at `N + 1` distinct central points of
`M` is zero. -/
theorem cycPoly_eq_zero {N : ℕ} (ξ : Fin (N + 1) → M) (hξ : Function.Injective ξ) (f : E[X])
    (hf : f.natDegree ≤ N) (h0 : ∀ i, cycAt E (ξ i) f = 0) : f = 0 := by
  let W : Matrix (Fin (N + 1)) (Fin (N + 1)) E := (Matrix.vandermonde ξ).map (algebraMap M E)
  have hW : IsUnit W := by
    have hV : IsUnit (Matrix.vandermonde ξ) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr hξ
    exact hV.map (algebraMap M E).mapMatrix
  have hc : (fun j : Fin (N + 1) => f.coeff j) = 0 := by
    refine (isUnit_iff_mulVec_eq_zero W).mp hW _ (funext fun i => ?_)
    have h := h0 i
    change eval₂ (RingHom.id E) (algebraMap M E (ξ i)) f = 0 at h
    rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf), ← Fin.sum_univ_eq_sum_range] at h
    rw [Pi.zero_apply]
    refine Eq.trans ?_ h
    simp only [Matrix.mulVec, dotProduct, W, Matrix.map_apply, Matrix.vandermonde_apply,
      RingHom.id_apply, map_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact ((Algebra.commute_algebraMap_left (ξ i) (f.coeff j)).pow_left _).eq
  refine Polynomial.ext fun j => ?_
  rw [coeff_zero]
  by_cases hj : j ≤ N
  · exact congrFun hc ⟨j, Nat.lt_succ_of_le hj⟩
  · exact coeff_eq_zero_of_natDegree_lt ((hf.trans_lt (not_le.mp hj)))

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Evaluation of the column with coefficient vectors `p_j` (`p (j, r)`, `j < N`) at the central
point `x`: `p(x) = ∑_j p_j x^j`, a right linear map. -/
def cycColumnEval (N : ℕ) (x : M) : (Fin N × n → E) →ₗ[Eᵐᵒᵖ] (n → E) where
  toFun p r := ∑ j : Fin N, p (j, r) * algebraMap M E x ^ (j : ℕ)
  map_add' p q := by
    funext r
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    funext r
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, RingHom.id_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_assoc, ((Algebra.commute_algebraMap_left x c.unop).pow_left _).eq]

/-- **(7.30).** The evaluation map `p ↦ (B(ξ_i) p(ξ_i))_{i=0}^{N}` on columns of polynomials of
degree below `N`, with values in `∏_i im B(ξ_i)`. -/
def cycEvalMap (N : ℕ) (B : Matrix n n E[X]) (ξ : Fin (N + 1) → M) :
    (Fin N × n → E) →ₗ[Eᵐᵒᵖ]
      ((i : Fin (N + 1)) → LinearMap.range (mulVecRight (B.map (cycAt E (ξ i))))) :=
  LinearMap.pi fun i =>
    (mulVecRight (B.map (cycAt E (ξ i)))).rangeRestrict ∘ₗ cycColumnEval N (ξ i)

/-- The evaluation map (7.30) has a nontrivial kernel when every `B(ξ_i)` is singular: its
domain has dimension `N²` and its target at most `(N + 1)(N - 1)`. -/
theorem cycEvalMap_ker (B : Matrix n n E[X]) (ξ : Fin (Fintype.card n + 1) → M)
    (hsing : ∀ i, ¬ IsUnit (B.map (cycAt E (ξ i)))) (hn : 0 < Fintype.card n) :
    ∃ p, p ≠ 0 ∧ cycEvalMap (Fintype.card n) B ξ p = 0 := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective (cycEvalMap (Fintype.card n) B ξ) :=
    (injective_iff_map_eq_zero _).mpr fun p hp => by
      by_contra h
      exact hcon p h hp
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_columns, Module.finrank_pi_fintype, Fintype.card_prod, Fintype.card_fin] at hle
  have hr (i : Fin (Fintype.card n + 1)) :
      finrank Eᵐᵒᵖ (LinearMap.range (mulVecRight (B.map (cycAt E (ξ i))))) ≤
        Fintype.card n - 1 := by
    have h1 := rightRank_add_rightNullity (B.map (cycAt E (ξ i)))
    have h2 : rightNullity (B.map (cycAt E (ξ i))) ≠ 0 := fun h =>
      hsing i ((isUnit_iff_rightNullity_eq_zero _).mpr h)
    change rightRank _ ≤ Fintype.card n - 1
    omega
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ (Fintype.card n - 1) fun i _ => hr i
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have htot := hle.trans hsum
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card n = k + 1 := ⟨Fintype.card n - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel] at htot
  nlinarith

/-- The column of polynomials `p(z) = ∑_{j<N} p_j z^j` with coefficient vectors `p_j`. -/
def cycColumn (N : ℕ) (p : Fin N × n → E) : n → E[X] :=
  fun r => ∑ j : Fin N, C (p (j, r)) * X ^ (j : ℕ)

omit [Fintype n] [DecidableEq n] in
/-- Evaluating the polynomial column at a central point. -/
theorem cycColumn_at (N : ℕ) (p : Fin N × n → E) (x : M) :
    cycAt E x ∘ cycColumn N p = cycColumnEval N x p := by
  funext r
  simp [cycColumn, cycColumnEval, map_sum]

omit [Fintype n] [DecidableEq n] in
/-- The polynomial column has entries of degree at most `N - 1`. -/
theorem cycColumn_natDegree (N : ℕ) (p : Fin N × n → E) (r : n) :
    (cycColumn N p r).natDegree ≤ N - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)

omit [Fintype n] [DecidableEq n] in
/-- A nonzero coefficient vector gives a nonzero polynomial column. -/
theorem cycColumn_ne_zero (N : ℕ) {p : Fin N × n → E} (hp : p ≠ 0) : cycColumn N p ≠ 0 := by
  intro h
  apply hp
  funext ⟨j, r⟩
  have hc := congrArg (fun P : n → E[X] => (P r).coeff j) h
  simp only [cycColumn, finsetSum_coeff, coeff_C_mul_X_pow, Pi.zero_apply, coeff_zero] at hc
  rw [Finset.sum_eq_single j (fun b _ hb => ite_eq_right_iff.mpr fun h' =>
    absurd (Fin.ext h'.symm) hb) (fun h' => absurd (Finset.mem_univ j) h')] at hc
  simpa using hc

/-- If `B(z)` has entries of degree at most one and `B(ξ_i)` is singular at `N + 1` distinct
central points (`N` the size), the kernel of (7.30) gives a nonzero column `p(z)` of polynomials
of degree below `N` with `B(z) p(z) = 0`. -/
theorem cycPoly_kernel (B : Matrix n n E[X]) (hB : ∀ p q, (B p q).natDegree ≤ 1)
    (ξ : Fin (Fintype.card n + 1) → M) (hξ : Function.Injective ξ)
    (hsing : ∀ i, ¬ IsUnit (B.map (cycAt E (ξ i)))) (hn : 0 < Fintype.card n) :
    ∃ P : n → E[X], P ≠ 0 ∧ B *ᵥ P = 0 := by
  obtain ⟨p, hp, hker⟩ := cycEvalMap_ker B ξ hsing hn
  refine ⟨cycColumn _ p, cycColumn_ne_zero _ hp, funext fun r => ?_⟩
  refine cycPoly_eq_zero ξ hξ _ ?_ fun i => ?_
  · refine natDegree_sum_le_of_forall_le _ _ fun q _ => ?_
    refine natDegree_mul_le.trans ?_
    dsimp only
    have := cycColumn_natDegree _ p q
    have := hB r q
    omega
  · have hi := congrArg Subtype.val (congrFun hker i)
    change B.map (cycAt E (ξ i)) *ᵥ cycColumnEval _ (ξ i) p = 0 at hi
    rw [RingHom.map_mulVec, cycColumn_at, hi, Pi.zero_apply]

variable (E) in
private def cycToPolys : E[X] →+* Polys E Unit :=
  eval₂RingHom' AddMonoidAlgebra.singleZeroRingHom (gaussVar ()) fun e =>
    (gaussVar_commute_const () e).symm

private theorem cycToPolys_monomial (j : ℕ) (c : E) :
    cycToPolys E (C c * X ^ j) = AddMonoidAlgebra.single (Finsupp.single () j) c := by
  simp only [cycToPolys, map_mul, map_pow, eval₂RingHom'_apply, eval₂_C, eval₂_X, gaussVar]
  rw [AddMonoidAlgebra.single_pow, one_pow]
  change AddMonoidAlgebra.single 0 c * _ = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- `E[z]` embeds in `E(z)`. -/
theorem cycFrac_injective : Function.Injective (cycFrac E) := by
  have hc : cycFrac E = (ofPoly : Polys E Unit →+* Frac E Unit).comp (cycToPolys E) := by
    refine Polynomial.ringHom_ext (fun e => ?_) ?_
    · rw [cycFrac_C, RingHom.comp_apply]
      change _ = ofPoly (eval₂ AddMonoidAlgebra.singleZeroRingHom (gaussVar ()) (C e))
      rw [eval₂_C]
      rfl
    · rw [cycFrac_X, RingHom.comp_apply]
      change _ = ofPoly (eval₂ AddMonoidAlgebra.singleZeroRingHom (gaussVar ()) X)
      rw [eval₂_X]
      rfl
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  rw [hc, RingHom.comp_apply, map_eq_zero_iff _ ofPoly_injective] at hf
  refine Polynomial.ext fun k => ?_
  rw [coeff_zero]
  have hsum := congrArg (cycToPolys E) (as_sum_range_C_mul_X_pow f)
  rw [hf, map_sum] at hsum
  simp only [cycToPolys_monomial] at hsum
  have hk := congrArg (fun q : Polys E Unit => q.coeff (Finsupp.single () k)) hsum
  simp only [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply,
    Finsupp.single_apply, (Finsupp.single_injective ()).eq_iff] at hk
  by_cases hkd : k < f.natDegree + 1
  · simp only [Finset.sum_ite_eq', Finset.mem_range, hkd, ite_true] at hk
    exact hk.symm
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Under the hypotheses of `cycPoly_kernel`, `B(z)` has a nonzero right kernel over `E(z)`. -/
theorem cycFrac_nullity_pos (B : Matrix n n E[X]) (hB : ∀ p q, (B p q).natDegree ≤ 1)
    (ξ : Fin (Fintype.card n + 1) → M) (hξ : Function.Injective ξ)
    (hsing : ∀ i, ¬ IsUnit (B.map (cycAt E (ξ i)))) (hn : 0 < Fintype.card n) :
    0 < rightNullity (B.map (cycFrac E)) := by
  obtain ⟨P, hP, hBP⟩ := cycPoly_kernel B hB ξ hξ hsing hn
  refine Nat.pos_of_ne_zero fun h0 => hP ?_
  have hbot := Submodule.finrank_eq_zero.mp h0
  have hmem : cycFrac E ∘ P ∈ rightKer (B.map (cycFrac E)) := by
    rw [mem_rightKer]
    funext r
    rw [← RingHom.map_mulVec, hBP, Pi.zero_apply, map_zero, Pi.zero_apply]
  rw [hbot, Submodule.mem_bot] at hmem
  funext r
  exact cycFrac_injective (by rw [Pi.zero_apply, map_zero]; exact congrFun hmem r)

variable {K L E₀ : Type*} [Field K] [Field L] [Algebra K L] [DivisionRing E₀] [Algebra L E]
  {m l a : ℕ}

/-- Singularity propagates along the Frobenius orbit: if `A_sq(β)` is singular and `β ≠ 0`, then
`A_sq(τ^i β)` is singular for every `i`, by (7.29) evaluated at `τ^{i+1} β`. -/
theorem cycSingular_iterate (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g : E₀ →+* E)
    (A : Fin l → Matrix (Fin a) (Fin a) E₀) (ρ : E →+* E)
    (hρ : ∀ x : L, ρ (algebraMap L E x) = algebraMap L E (σ x))
    (hA : ∀ i p q, ρ (g (A i p q)) = g (A i p q)) (τ : M →+* M)
    (hρM : ∀ x : M, ρ (algebraMap M E x) = algebraMap M E (τ x)) (β : M) (hβ0 : β ≠ 0)
    (hsing : ¬ IsUnit ((cycSquare σ α Y g A).map (cycAt E β))) (i : ℕ) :
    ¬ IsUnit ((cycSquare σ α Y g A).map (cycAt E (τ^[i] β))) := by
  induction i with
  | zero => exact hsing
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set x := τ^[i] β
    have hx : τ x ≠ 0 := by
      intro h0
      apply hβ0
      apply (τ.injective.iterate (i + 1))
      rw [Function.iterate_succ_apply', iterate_map_zero]
      exact h0
    have hJ : IsUnit (foldedRepeatHom (a := a) (foldedShift (m := m) (algebraMap M E (τ x)))) :=
      (sqShift_isUnit ((map_ne_zero (algebraMap M E)).mpr hx)).map foldedRepeatHom
    have h := cycSquare_frobenius_at σ hσ α hα Y g A ρ hρ hA τ hρM x
    intro hU
    have hR : IsUnit (foldedRepeatHom (foldedShift (algebraMap M E (τ x))) *
        ((cycSquare σ α Y g A).map (cycAt E x)).map ρ) := by
      rw [← h]
      exact hU.mul hJ
    obtain ⟨u, hu⟩ := hJ
    rw [← hu, Units.isUnit_units_mul] at hR
    exact cycNot_isUnit_map ρ ih hR

end

end Counting
