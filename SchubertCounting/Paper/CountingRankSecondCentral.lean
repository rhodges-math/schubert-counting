module

public import Mathlib.RingTheory.Artinian.Module
public import SchubertCounting.Paper.CountingRankOrdSeries
public import SchubertCounting.SkewFields.Main

/-!
# Specialization at a central scalar

An affine matrix over `E[z]` has rank over `E(z)` at least its rank at any central
specialization. Conversely, an affine square `P(z)` of order `l` invertible over `E(z)` is
singular at at most `l` central scalars.

Here `E` is a division ring with a central field `K` (`[Algebra K E]`), and `E(z)` is replaced by
the Laurent series `E((z)) = Laur E` (`z = piPow 1`, central), into which `E(z)` embeds.

* `eigen_coeff_eq_zero`: eigenvectors with distinct central eigenvalues are right independent
  (the shortest-dependence argument); `card_eigen_le`: there are at most `n` of them;
* `card_singular_le`: **if `P₀ + z P₁` is invertible over `E((z))`, then `P₀ + α P₁` is
  singular for at most `n` central scalars `α ∈ K`** (the eigenvector bound, with
  `B = P(z)⁻¹ P₁`);
* `isUnit_affine_of_isUnit`: **if `P₀ + α P₁` is invertible for one `α ∈ K`, then `P₀ + z P₁`
  is invertible over `E((z))`** (the first sentence; with `E((z))` in place of `E(z)` the proof
  is a Fitting-decomposition argument on the coefficients of a kernel vector).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Eigen

variable {R : Type*} [DivisionRing R] {n : Type*} [Fintype n]

/-- `∑_p B_{qp} (∑_j v_j(p) c_j) = ∑_j (B v_j)(q) c_j`. -/
theorem mulVec_sum_mul {ι : Type*} (B : Matrix n n R) (v : ι → n → R) (c : ι → R)
    (s : Finset ι) (q : n) :
    (B *ᵥ fun p => ∑ j ∈ s, v j p * c j) q = ∑ j ∈ s, (B *ᵥ v j) q * c j := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm

/-- **Eigenvectors for distinct central eigenvalues are right independent**: a vanishing right
combination has zero coefficients. -/
theorem eigen_coeff_eq_zero {ι : Type*} [DecidableEq ι] (B : Matrix n n R) (v : ι → n → R)
    (μ : ι → R) (hμ : ∀ j x, μ j * x = x * μ j) (hinj : Function.Injective μ)
    (hv : ∀ j, v j ≠ 0) (hB : ∀ j, B *ᵥ v j = fun p => v j p * μ j) :
    ∀ (s : Finset ι) (c : ι → R), (∀ p, ∑ j ∈ s, v j p * c j = 0) → ∀ j ∈ s, c j = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro c hc
    have hBc : ∀ q, ∑ j ∈ insert a s, v j q * (μ j * c j) = 0 := by
      intro q
      have := mulVec_sum_mul B v c (insert a s) q
      rw [show (fun p => ∑ j ∈ insert a s, v j p * c j) = 0 from funext hc, mulVec_zero] at this
      rw [Pi.zero_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun j _ => by rw [hB j, mul_assoc]
    have hs : ∀ q, ∑ j ∈ s, v j q * ((μ j - μ a) * c j) = 0 := by
      intro q
      have h1 := hBc q
      have h2 := congrArg (· * μ a) (hc q)
      simp only [zero_mul, Finset.sum_mul] at h2
      rw [Finset.sum_insert ha] at h1 h2
      have e1 : v a q * (μ a * c a) = v a q * c a * μ a := by rw [mul_assoc, hμ a]
      have e2 : ∀ j, v j q * ((μ j - μ a) * c j) =
          v j q * (μ j * c j) - v j q * c j * μ a := by
        intro j
        rw [sub_mul, mul_sub, mul_assoc (v j q) (c j) (μ a), ← hμ a (c j)]
      rw [e1] at h1
      rw [Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_sub_distrib]
      calc _ = (v a q * c a * μ a + ∑ j ∈ s, v j q * (μ j * c j)) -
            (v a q * c a * μ a + ∑ j ∈ s, v j q * c j * μ a) := by abel
        _ = 0 := by rw [h1, h2, sub_zero]
    have hcs : ∀ j ∈ s, c j = 0 := by
      intro j hj
      have := ih (fun j => (μ j - μ a) * c j) hs j hj
      have hne : μ j - μ a ≠ 0 :=
        sub_ne_zero.mpr fun h => ha (hinj h ▸ hj)
      exact (mul_eq_zero.mp this).resolve_left hne
    have ha' : ∀ q, v a q * c a = 0 := by
      intro q
      have := hc q
      rw [Finset.sum_insert ha, Finset.sum_eq_zero fun j hj => by rw [hcs j hj, mul_zero],
        add_zero] at this
      exact this
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · obtain ⟨q, hq⟩ := Function.ne_iff.mp (hv j)
      exact (mul_eq_zero.mp (ha' q)).resolve_left hq
    · exact hcs j hj

/-- **At most `n` eigenvectors for distinct central eigenvalues.** -/
theorem card_eigen_le {ι : Type*} [Fintype ι] (B : Matrix n n R) (v : ι → n → R)
    (μ : ι → R) (hμ : ∀ j x, μ j * x = x * μ j) (hinj : Function.Injective μ)
    (hv : ∀ j, v j ≠ 0) (hB : ∀ j, B *ᵥ v j = fun p => v j p * μ j) :
    Fintype.card ι ≤ Fintype.card n := by
  classical
  have hli : LinearIndependent Rᵐᵒᵖ v := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have := eigen_coeff_eq_zero B v μ hμ hinj hv hB s (fun j => (g j).unop) (fun p => by
      have := congrFun hg p
      simp only [Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
        Pi.zero_apply] at this
      exact this) j hj
    exact MulOpposite.unop_injective (by rw [this]; rfl)
  have := hli.fintype_card_le_finrank
  rwa [finrank_columns] at this

end Eigen

section Central

variable {E : Type*} [DivisionRing E] {K : Type*} [Field K] [Algebra K E]
  {m n : Type*} [Fintype m] [Fintype n]

/-- The central scalar `α ∈ K` in `E((z))`. -/
noncomputable def cK (α : K) : Laur E := MNSeries.C (algebraMap K E α)

/-- Constants from `K` are central in `E((z))`. -/
theorem cK_comm (α : K) (x : Laur E) : cK α * x = x * cK α :=
  laur_ext fun a => by
    rw [cK, coeffL_C_mul, coeffL_mul_C, Algebra.commutes]

/-- The affine matrix `P₀ + z P₁` over `E((z))`. -/
noncomputable def affZ (P₀ P₁ : Matrix m n E) : Matrix m n (Laur E) :=
  P₀.map MNSeries.C + (piPow 1 : Laur E) • P₁.map MNSeries.C

omit [Fintype m] in
/-- The coefficients of `M v` for a constant matrix `M`. -/
theorem coeffL_mulVec_map (M : Matrix m n E) (v : n → Laur E) (q : m) (d : ℤ) :
    coeffL ((M.map MNSeries.C *ᵥ v) q) d = (M *ᵥ fun p => coeffL (v p) d) q := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, coeffL_sum, coeffL_C_mul]

/-- `z - α ≠ 0` in `E((z))`. -/
theorem piPow_sub_cK_ne (α : K) : (piPow 1 - cK (E := E) α) ≠ 0 := by
  intro h
  have := congrArg (coeffL · 1) h
  simp only [coeffL_sub, coeffL_piPow, cK, coeffL_C, coeffL_zero] at this
  simp at this

/-- `C` is injective on `E`. -/
theorem laurC_injective : Function.Injective (MNSeries.C : E →+* Laur E) := fun a b h => by
  have := congrArg (coeffL · 0) h
  simpa [coeffL_C] using this

/-- A singular square has a nonzero kernel vector. -/
theorem exists_ker_of_not_isUnit [DecidableEq n] {R : Type*} [DivisionRing R]
    {A : Matrix n n R} (h : ¬IsUnit A) : ∃ v, v ≠ 0 ∧ A *ᵥ v = 0 := by
  rw [isUnit_iff_mulVec_eq_zero] at h
  simp only [not_forall] at h
  obtain ⟨f, hf, hne⟩ := h
  exact ⟨f, hne, hf⟩

omit [Fintype m] in
/-- A central scalar can be moved past a matrix. -/
theorem mulVec_central {R : Type*} [Ring R] (M : Matrix m n R) (c : R)
    (hc : ∀ x, c * x = x * c) (y : n → R) :
    M *ᵥ (fun p => c * y p) = fun p => c * (M *ᵥ y) p := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← hc, mul_assoc]

/-- A matrix with trivial right kernel over a division ring has a left inverse. -/
theorem exists_leftInv [DecidableEq n] {R : Type*} [DivisionRing R] (A : Matrix m n R)
    (hA : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ G : Matrix n m R, G * A = 1 := by
  classical
  have hinj : LinearMap.ker (mulVecRight A) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun v hv => hA v hv
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (mulVecRight A) hinj
  have hgv : ∀ w : m → R, g w = (fun i k => g (Pi.single k 1) i : Matrix n m R) *ᵥ w := by
    intro w
    have hw : w = ∑ k, MulOpposite.op (w k) • (Pi.single k 1 : m → R) := by
      funext q
      simp [Finset.sum_apply, Pi.single_apply, MulOpposite.smul_eq_mul_unop]
    conv_lhs => rw [hw]
    funext i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Matrix.mulVec, dotProduct]
  set G : Matrix n m R := fun i k => g (Pi.single k 1) i
  refine ⟨G, ?_⟩
  ext i j
  have := congrArg (fun f => f (Pi.single j 1) i) hg
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
  rw [hgv, mulVecRight_apply] at this
  have h1 : ((G * A) *ᵥ Pi.single j 1) i = (G * A) i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← h1, ← Matrix.mulVec_mulVec, this]
  simp [Pi.single_apply, Matrix.one_apply]

/-- The equation `(P₀ + α P₁) v = 0` read in `E((z))` through a left inverse `G` of
`P₀ + z P₁`: `v` is an eigenvector of `G P₁` with the central eigenvalue `(z - α)⁻¹`. -/
theorem eigen_of_ker {P₀ P₁ : Matrix m n E} (G : Matrix n m (Laur E)) [DecidableEq n]
    (hG : G * affZ P₀ P₁ = 1) (α : K) {v : n → E} (hv : (P₀ + α • P₁) *ᵥ v = 0) :
    (G * P₁.map MNSeries.C) *ᵥ (fun p => MNSeries.C (v p)) =
      fun p => MNSeries.C (v p) * (piPow 1 - cK α)⁻¹ := by
  set w : n → Laur E := fun p => MNSeries.C (v p)
  set c : Laur E := cK α - piPow 1
  have hc : ∀ x, c * x = x * c := fun x => by
    simp only [c, sub_mul, mul_sub, cK_comm, piPow_comm]
  have hA : (affZ P₀ P₁ *ᵥ w) + (fun p => c * (P₁.map MNSeries.C *ᵥ w) p) = 0 := by
    funext p
    have h0 := congrFun hv p
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Pi.zero_apply] at h0
    simp only [Algebra.smul_def] at h0
    have h1 := congrArg (fun x => (MNSeries.C : E →+* Laur E) x) h0
    simp only [map_zero, map_sum, map_mul, map_add] at h1
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rw [← h1]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [affZ, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, w, c,
      cK, add_mul, sub_mul, mul_assoc]
    abel
  have hB := congrArg (fun x => G *ᵥ x) hA
  simp only [Matrix.mulVec_add, Matrix.mulVec_zero, mulVec_central _ c hc,
    Matrix.mulVec_mulVec, hG, Matrix.one_mulVec] at hB
  funext p
  have hp := congrFun hB p
  simp only [Pi.add_apply, Pi.zero_apply] at hp
  have hne : (piPow 1 - cK α : Laur E) ≠ 0 := piPow_sub_cK_ne α
  set B : Matrix n n (Laur E) := G * P₁.map MNSeries.C with hBdef
  have hcomm : Commute (piPow 1 - cK α : Laur E)⁻¹ (w p) := by
    refine Commute.inv_left₀ ?_
    simp only [Commute, SemiconjBy, sub_mul, mul_sub, cK_comm, piPow_comm]
  rw [← hcomm.eq]
  have h2 : c * (B *ᵥ w) p = -w p := by
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
    exact hp
  have this : (piPow 1 - cK α : Laur E) * (B *ᵥ w) p = w p := by
    calc (piPow 1 - cK α : Laur E) * (B *ᵥ w) p = -(c * (B *ᵥ w) p) := by
          simp only [c, sub_mul, neg_sub]
      _ = w p := by rw [h2, neg_neg]
  rw [← this, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **Specialization bound.** If `P₀ + z P₁` has trivial kernel over `E((z))`, then
`P₀ + α P₁` has a nonzero kernel vector for at most `n` central scalars `α ∈ K` (`n` the number
of columns). For a square this is singularity at at most `l` central scalars. -/
theorem card_singular_le [DecidableEq n] (P₀ P₁ : Matrix m n E)
    (hP : ∀ v, affZ P₀ P₁ *ᵥ v = 0 → v = 0) (S : Finset K)
    (hS : ∀ α ∈ S, ∃ v, v ≠ 0 ∧ (P₀ + α • P₁) *ᵥ v = 0) : S.card ≤ Fintype.card n := by
  obtain ⟨G, hG⟩ := exists_leftInv _ hP
  choose v hv0 hv using fun α : S => hS α α.2
  have := card_eigen_le (G * P₁.map (MNSeries.C : E →+* Laur E))
    (fun α : S => fun p => MNSeries.C (v α p)) (fun α => (piPow 1 - cK α.1)⁻¹)
    (fun α x => (Commute.inv_left₀ (by
      simp only [Commute, SemiconjBy, sub_mul, mul_sub, cK_comm, piPow_comm])).eq)
    (fun α β h => by
      have h' := inv_injective h
      have : cK (E := E) α.1 = cK β.1 := by simpa using h'
      exact Subtype.ext ((algebraMap K E).injective (laurC_injective this)))
    (fun α h => hv0 α (funext fun p => laurC_injective (by simpa using congrFun h p)))
    (fun α => eigen_of_ker G hG α.1 (hv α))
  simpa using this

/-- The coefficient vectors of a vector over `E((z))`. -/
def laurCoeffVec {ι : Type*} (v : ι → Laur E) (d : ℤ) : ι → E := fun p => coeffL (v p) d

omit [Fintype m] in
/-- The coefficients of `(P₀ + z P₁) v`. -/
theorem laurCoeffVec_affZ (P₀ P₁ : Matrix m n E) (v : n → Laur E) (d : ℤ) :
    laurCoeffVec (affZ P₀ P₁ *ᵥ v) d = P₀ *ᵥ laurCoeffVec v d + P₁ *ᵥ laurCoeffVec v (d - 1) := by
  funext q
  simp only [affZ, Matrix.add_mulVec, Matrix.smul_mulVec, laurCoeffVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, coeffL_add, coeffL_piPow_mul, coeffL_mulVec_map]
  rfl

/-- A nonzero vector over `E((z))` has a lowest nonzero coefficient vector. -/
theorem exists_low_laurCoeffVec {v : n → Laur E} (hv : v ≠ 0) :
    ∃ m : ℤ, (∀ d < m, laurCoeffVec v d = 0) ∧ laurCoeffVec v m ≠ 0 := by
  classical
  have hT : (Finset.univ.filter fun p => v p ≠ 0).Nonempty := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
    exact ⟨p, by simpa using hp⟩
  obtain ⟨p₀, hp₀, he⟩ := Finset.exists_mem_eq_inf' hT fun p => ordZ (v p)
  refine ⟨(Finset.univ.filter fun p => v p ≠ 0).inf' hT fun p => ordZ (v p),
    fun d hd => funext fun p => ?_, fun h => ?_⟩
  · by_cases hp : v p = 0
    · simp [laurCoeffVec, hp, coeffL_zero]
    · refine coeffL_lt_ordZ (lt_of_lt_of_le hd ?_)
      exact Finset.inf'_le _ (by simpa using hp)
  · have hp₀' : v p₀ ≠ 0 := by simpa using hp₀
    have := congrFun h p₀
    rw [he] at this
    exact coeffL_ordZ hp₀' this

omit [Fintype n] in
/-- `α • x` is the right multiplication by the central scalar `α`. -/
theorem smul_eq_op_smul (α : K) (x : n → E) :
    α • x = MulOpposite.op (algebraMap K E α) • x := by
  funext p
  simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    Algebra.smul_def, Algebra.commutes]

/-- **Injectivity at a central scalar persists over `E((z))`.** If `P₀ + α P₁` has
trivial kernel for one `α ∈ K`, then so has `P₀ + z P₁` over `E((z))`. A kernel vector `v` with
lowest coefficient `y_m ≠ 0` gives `N y_m = 0` and `y_d = N (y_d - α y_{d+1})` with
`N = G P₀`, `G` a left inverse of `P₀ + α P₁`, so `y_m` lies in the kernel of `N` and in every
range of its powers, contradicting the Fitting decomposition. -/
theorem ker_affZ_of_ker [DecidableEq n] (P₀ P₁ : Matrix m n E) (α : K)
    (h : ∀ v, (P₀ + α • P₁) *ᵥ v = 0 → v = 0) : ∀ v, affZ P₀ P₁ *ᵥ v = 0 → v = 0 := by
  obtain ⟨G₀, hG₀⟩ := exists_leftInv _ h
  intro v hv
  by_contra hne
  obtain ⟨m, hlow, hm⟩ := exists_low_laurCoeffVec hne
  set y := laurCoeffVec v
  have heq : ∀ d, P₀ *ᵥ y d + P₁ *ᵥ y (d - 1) = 0 := fun d => by
    rw [← laurCoeffVec_affZ, hv]
    rfl
  set N := G₀ * P₀
  set Bm := G₀ * P₁
  have hNB : N + α • Bm = 1 := by
    change G₀ * P₀ + α • (G₀ * P₁) = 1
    rw [← Matrix.mul_smul, ← Matrix.mul_add, hG₀]
  have heq' : ∀ d, N *ᵥ y d + Bm *ᵥ y (d - 1) = 0 := fun d => by
    have := congrArg (fun x => G₀ *ᵥ x) (heq d)
    simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_zero] using this
  have hker : N *ᵥ y m = 0 := by
    have := heq' m
    rwa [hlow (m - 1) (by omega), Matrix.mulVec_zero, add_zero] at this
  apply hm
  by_cases hα : α = 0
  · rw [hα, zero_smul, add_zero] at hNB
    rwa [hNB, Matrix.one_mulVec] at hker
  have hrec : ∀ d, y d = N *ᵥ (y d - α • y (d + 1)) := by
    intro d
    have hB : Bm = α⁻¹ • (1 - N) := by
      rw [← hNB, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hα, one_smul]
    have h1 := heq' (d + 1)
    rw [add_sub_cancel_right, hB, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec] at h1
    have h2 := congrArg (α • ·) h1
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hα, one_smul, smul_zero] at h2
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ← sub_eq_zero, ← h2]
    abel
  let f : Module.End Eᵐᵒᵖ (n → E) := mulVecRight N
  have hrange : ∀ j d, y d ∈ LinearMap.range (f ^ j) := by
    intro j
    induction j with
    | zero => intro d; simp
    | succ j ih =>
      intro d
      have hw : y d - α • y (d + 1) ∈ LinearMap.range (f ^ j) := by
        rw [smul_eq_op_smul]
        exact Submodule.sub_mem _ (ih d) (Submodule.smul_mem _ _ (ih (d + 1)))
      obtain ⟨w, hw⟩ := hw
      refine ⟨w, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hw]
      exact (hrec d).symm
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_isCompl_ker_pow_range_pow f)
  have hk : y m ∈ LinearMap.ker (f ^ (N₀ + 1)) := by
    rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp]
    have : f (y m) = 0 := hker
    rw [this, map_zero]
  exact Submodule.disjoint_def.mp (hN₀ (N₀ + 1) (by omega)).disjoint _ hk (hrange _ m)

/-- The square case of `ker_affZ_of_ker`. -/
theorem isUnit_affZ_of_isUnit [DecidableEq n] (P₀ P₁ : Matrix n n E) (α : K)
    (h : IsUnit (P₀ + α • P₁)) : IsUnit (affZ P₀ P₁) :=
  (isUnit_iff_mulVec_eq_zero _).mpr
    (ker_affZ_of_ker P₀ P₁ α ((isUnit_iff_mulVec_eq_zero _).mp h))

end Central

end Counting
