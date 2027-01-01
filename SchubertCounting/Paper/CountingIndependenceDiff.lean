module

public import SchubertCounting.Paper.CountingIndependenceEuler

/-!
# The differential from the Euler derivations

At a point of the three charts over `𝔽` with a valued target `g` (blocks of size `1`), the
coordinate variation `g_e E_e` of a lower position `e` is `∑_i (L⁻¹)_{i e} ∂_i g`, where `L` is the
input matrix `L_g` of the Euler derivations (`single_eq_sum_eulerTarget`); so the Euler target
variations span the lower matrices (`exists_eq_sum_eulerTarget`). With the tangent isomorphisms
at the local solutions this gives the differential `D` of the three charts, and uniqueness of the
tangent lift gives `D (g_e E_e) = ∑_i (L⁻¹)_{i e} (∂_i Q) / Q` (`exists_isDiff_euler`): this is
`L_Q = D L_g` in relative target coordinates.
-/

@[expose] public section

namespace Counting

open SeriesFields SeriesFields.IterPuiseux Matrix

variable {n m : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- A block at a lower position is a lower triangular matrix. -/
theorem isLowerTri_single {α : Type*} [Zero α] (e : LowerPos n) (M : α) :
    IsLowerTri (Matrix.single e.row e.col M) := fun r c hrc => by
  rw [Matrix.single_apply, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact absurd e.col_le_row (not_le.2 hrc)

variable {ω : LowerPos n → Fin m → ℚ}
  {T : Matrix (Fin n) (Fin n) (IterPuiseux m)}
  (p : ChartPoint (IterPuiseux m) n 1 a a' z)

/-- **The coordinate variations from the Euler variations**: with `L_g L⁻¹ = 1`, the variation
`g_e E_e` is `∑_i (L⁻¹)_{i e} ∂_i g`. -/
theorem single_eq_sum_eulerTarget (hT : IsValuedTarget ω T)
    (hpT : p.T = T.map (Matrix.scalar (Fin 1)))
    {Linv : Matrix (Fin m) (Fin (numLower n)) (IterPuiseux m)}
    (hL : eulerLogMatrix T * Linv = 1) (e : LowerPos n) :
    Matrix.single e.row e.col (Matrix.scalar (Fin 1) (T e.row e.col)) =
      ∑ i, Linv i ((lowerEquiv n).symm e) • eulerTarget p i := by
  refine Matrix.ext fun r c => blk1_ext ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, eulerTarget_apply, hpT,
    Matrix.map_apply, scalar_fin_one_apply]
  by_cases hrc : c ≤ r
  · set e' := LowerPos.mk r c hrc
    have he' : lowerEquiv n ((lowerEquiv n).symm e') = e' := Equiv.apply_symm_apply _ _
    have hTe : T r c ≠ 0 := (hT.2 e').1
    have hE : ∀ i, euler m i (T r c) =
        T r c * eulerLogMatrix T ((lowerEquiv n).symm e') i := fun i => by
      simp only [eulerLogMatrix, he']
      exact (mul_div_cancel₀ _ hTe).symm
    simp only [hE, mul_left_comm _ (T r c), ← Finset.mul_sum]
    have h1 := congrFun (congrFun hL ((lowerEquiv n).symm e')) ((lowerEquiv n).symm e)
    rw [Matrix.mul_apply] at h1
    simp only [mul_comm (Linv _ _)] at h1 ⊢
    rw [h1, Matrix.one_apply, Matrix.single_apply]
    by_cases hee : e = e'
    · subst hee; simp [e', LowerPos.mk, LowerPos.row, LowerPos.col]
    · have hne : (lowerEquiv n).symm e' ≠ (lowerEquiv n).symm e := fun h =>
        hee ((lowerEquiv n).symm.injective h).symm
      have hP : ¬(e.row = r ∧ e.col = c) := fun h => hee (LowerPos.ext h.1 h.2)
      rw [ite_eq_right hne, ite_eq_right hP, mul_zero]
      rfl
  · have hP : ¬(e.row = r ∧ e.col = c) := by
      rintro ⟨rfl, rfl⟩
      exact hrc e.col_le_row
    rw [Matrix.single_apply, ite_eq_right hP, hT.1 r c (not_le.1 hrc)]
    simp only [map_zero, mul_zero, Finset.sum_const_zero]
    rfl

/-- **The Euler variations span the lower matrices.** -/
theorem exists_eq_sum_eulerTarget (hT : IsValuedTarget ω T)
    (hpT : p.T = T.map (Matrix.scalar (Fin 1)))
    {Linv : Matrix (Fin m) (Fin (numLower n)) (IterPuiseux m)}
    (hL : eulerLogMatrix T * Linv = 1)
    (δT : Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) (IterPuiseux m)))
    (hl : IsLowerTri δT) :
    ∃ c : Fin m → IterPuiseux m, δT = ∑ i, c i • eulerTarget p i := by
  have hδ : δT = ∑ e : LowerPos n, (δT e.row e.col 0 0 / T e.row e.col) •
      Matrix.single e.row e.col (Matrix.scalar (Fin 1) (T e.row e.col)) := by
    refine Matrix.ext fun r c => blk1_ext ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    by_cases hrc : c ≤ r
    · have hTe : T r c ≠ 0 := (hT.2 (LowerPos.mk r c hrc)).1
      rw [Finset.sum_eq_single (LowerPos.mk r c hrc)]
      · change δT r c 0 0 = δT r c 0 0 / T r c *
          (if r = r ∧ c = c then Matrix.scalar (Fin 1) (T r c) else 0) 0 0
        rw [ite_eq_left ⟨rfl, rfl⟩, scalar_fin_one_apply, div_mul_cancel₀ _ hTe]
      · intro e _ he
        rw [ite_eq_right]
        · simp
        · rintro ⟨h1, h2⟩
          exact he (LowerPos.ext h1 h2)
      · simp
    · rw [hl r c (not_le.1 hrc), Finset.sum_eq_zero]
      · rfl
      · intro e _
        rw [ite_eq_right]
        · simp
        · rintro ⟨rfl, rfl⟩
          exact hrc e.col_le_row
  set t : LowerPos n → IterPuiseux m := fun e => δT e.row e.col 0 0 / T e.row e.col
  refine ⟨fun i => ∑ e : LowerPos n, t e * Linv i ((lowerEquiv n).symm e), ?_⟩
  rw [hδ]
  calc ∑ e : LowerPos n, t e • Matrix.single e.row e.col (Matrix.scalar (Fin 1) (T e.row e.col))
      = ∑ e : LowerPos n, ∑ i, (t e * Linv i ((lowerEquiv n).symm e)) • eulerTarget p i := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [single_eq_sum_eulerTarget p hT hpT hL e, Finset.smul_sum]
        simp only [smul_smul]
    _ = ∑ i, ∑ e : LowerPos n, (t e * Linv i ((lowerEquiv n).symm e)) • eulerTarget p i :=
        Finset.sum_comm
    _ = ∑ i, (∑ e : LowerPos n, t e * Linv i ((lowerEquiv n).symm e)) • eulerTarget p i := by
        simp only [Finset.sum_smul]

/-- **The differential `D` and `L_Q = D L_g`**: with the tangent isomorphisms at the local
solutions at a point over a valued target with independent values, a differential `D` exists, and
for an integral inverse `L⁻¹` of `L_g` the coordinate variation `g_e E_e` has
`D (g_e E_e) = ∑_i (L⁻¹)_{i e} (∂_i Q) / Q`. -/
theorem exists_isDiff_euler (hω : LinearIndependent ℚ ω) (hT : IsValuedTarget ω T)
    (hpT : p.T = T.map (Matrix.scalar (Fin 1))) (hpair : PairTangentIso p)
    (hupper : UpperTangentIso p) :
    ∃ D, IsDiff p D ∧ ∃ Linv : Matrix (Fin m) (Fin (numLower n))
      (IterPuiseux m), (∀ i k, Linv i k ∈ integers m) ∧
      ∀ e : LowerPos n, D (Matrix.single e.row e.col (Matrix.scalar (Fin 1) (T e.row e.col))) =
        fun j => ∑ i, Linv i ((lowerEquiv n).symm e) • eulerVar p i j := by
  obtain ⟨Linv, hint, hL⟩ := exists_eulerLogMatrix_inv hω hT
  obtain ⟨D, hD⟩ := exists_isDiff_of_span hpair hupper (eulerTarget p) (eulerVar p)
    (linTangent_euler p) (exists_eq_sum_eulerTarget p hT hpT hL)
  refine ⟨D, hD, Linv, hint, fun e => ?_⟩
  have h := LinTangent.sum Finset.univ (fun i => Linv i ((lowerEquiv n).symm e))
    fun i _ => linTangent_euler p i
  rw [← single_eq_sum_eulerTarget p hT hpT hL] at h
  exact hD.eq_of_lin (isLowerTri_single e _) h

end Counting
