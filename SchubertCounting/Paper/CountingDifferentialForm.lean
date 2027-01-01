module

public import SchubertCounting.Paper.CountingDifferentialEquivariance
public import SchubertCounting.Paper.CountingDifferentialDual

/-!
# The form `D R_g D*` and its symmetric part (the differential identity)

`IsDiff p D` says that `D` sends each lower `δg` to a solution of the linearized system, and that
this system determines its solution. Then `D` is linear (`IsDiff.lincomb`),
`D (l g - g r) = Γ(l, r)` (`IsDiff.gam`), every list `ψ` has a representative `η` of the
covector `D* ψ` (`IsDiff.exists_rep`), unique modulo strictly lower matrices, and
`Γ* ψ = (diag P_L, -diag P_R)` for `P_L = g η`, `P_R = η g` (`IsDiff.diagActAdj_eq`).

The form `⟨φ, D R_g D* ψ⟩` is `IsDiff.form`. Its symmetric sum is `⟨φ, Γ Γ* ψ⟩`, the symmetric sum
of `𝒦` (`IsDiff.form_symm`): this is the first computation in the proof of the differential identity
`D R_g D* = 𝒦`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- `D` is the differential of the solution branch at `p`: it solves the linearized system, which
determines its solution. -/
structure IsDiff (p : ChartPoint R n h a a' z)
    (D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) →
      Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) : Prop where
  tangent : ∀ δT, IsLowerTri δT → LinTangent p δT (D δT)
  unique : ∀ ξ, LinTangent p 0 ξ → ξ = 0

/-- `η` represents the covector `D* φ` on lower variations. -/
def RepresentsAdj (D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) →
      Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R)
    (η : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (φ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) : Prop :=
  ∀ δT, IsLowerTri δT → btr (η * δT) = lpair φ (D δT)

/-- Lists are determined by their pairings. -/
theorem lpair_ext {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : ι → Matrix (Fin h) (Fin h) R}
    (hfg : ∀ w, lpair w f = lpair w g) : f = g := by
  funext k
  refine sub_eq_zero.mp (eq_zero_of_trace_mul fun M => ?_)
  have e := hfg (Pi.single k M)
  rw [lpair_comm, lpair_single, lpair_comm (Pi.single k M), lpair_single] at e
  rw [Matrix.sub_mul, Matrix.trace_sub, e, sub_self]

/-- The pairing is additive in the first list. -/
theorem lpair_add_left {ι : Type*} [Fintype ι] (f f' g : ι → Matrix (Fin h) (Fin h) R) :
    lpair (f + f') g = lpair f g + lpair f' g := by
  simp [lpair, Matrix.add_mul, Finset.sum_add_distrib]

/-- The pairing is additive in the second list. -/
theorem lpair_add_right {ι : Type*} [Fintype ι] (f g g' : ι → Matrix (Fin h) (Fin h) R) :
    lpair f (g + g') = lpair f g + lpair f g' := by
  simp [lpair, Matrix.mul_add, Finset.sum_add_distrib]

/-- The pairing is linear in the second list. -/
theorem lpair_smul_right {ι : Type*} [Fintype ι] (f g : ι → Matrix (Fin h) (Fin h) R) (t : R) :
    lpair f (t • g) = t * lpair f g := by
  simp [lpair, Finset.mul_sum]

/-- The lower part is additive. -/
theorem projLe_add {α : Type*} [AddZeroClass α] (M N : Matrix (Fin n) (Fin n) α) :
    projLe (M + N) = projLe M + projLe N := by
  ext i j; simp only [projLe_apply, Matrix.add_apply]; split_ifs <;> simp

/-- The lower part is linear. -/
theorem projLe_smul (t : R) (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    projLe (t • M) = t • projLe M := by
  ext i j : 1; simp only [projLe_apply, Matrix.smul_apply]; split_ifs <;> simp

/-- `R_g` is additive. -/
theorem targetForm_add {α : Type*} [Ring α] (T η η' : Matrix (Fin n) (Fin n) α) :
    targetForm T (η + η') = targetForm T η + targetForm T η' := by
  have hGe : projGe (T * η + T * η') = projGe (T * η) + projGe (T * η') := by
    ext i j; simp only [projGe_apply, Matrix.add_apply]; split_ifs <;> simp
  have hGt : projGt (η * T + η' * T) = projGt (η * T) + projGt (η' * T) := by
    ext i j; simp only [projGt_apply, Matrix.add_apply]; split_ifs <;> simp
  rw [targetForm, targetForm, targetForm, Matrix.mul_add, Matrix.add_mul, hGe, hGt,
    Matrix.add_mul, Matrix.mul_add]
  abel

namespace IsDiff

variable {p : ChartPoint R n h a a' z}
  {D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) →
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}

/-- `D δg` is the unique solution of the linearized system. -/
theorem eq_of_lin (hD : IsDiff p D) {δT : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hl : IsLowerTri δT) {ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    (hξ : LinTangent p δT ξ) : D δT = ξ := by
  have e := LinTangent.lincomb (-1) (hD.tangent δT hl) hξ
  rw [show (-1 : R) • δT + δT = 0 by simp] at e
  have e2 := hD.unique _ e
  funext i
  have e3 := congrFun e2 i
  simp only [neg_smul, one_smul, Pi.zero_apply] at e3
  exact neg_add_eq_zero.mp e3

/-- Linear combinations of lower matrices are lower. -/
theorem isLowerTri_lincomb {δT δT' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (t : R)
    (hl : IsLowerTri δT) (hl' : IsLowerTri δT') : IsLowerTri (t • δT + δT') := fun i j hij => by
  simp [hl i j hij, hl' i j hij]

/-- **`D` is linear.** -/
theorem lincomb (hD : IsDiff p D) {δT δT' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (t : R) (hl : IsLowerTri δT) (hl' : IsLowerTri δT') :
    D (t • δT + δT') = fun i => t • D δT i + D δT' i :=
  hD.eq_of_lin (isLowerTri_lincomb t hl hl')
    (LinTangent.lincomb t (hD.tangent δT hl) (hD.tangent δT' hl'))

/-- Diagonal variations `l g - g r` of a lower `g` are lower. -/
theorem isLowerTri_diag_action (l r : Fin n → Matrix (Fin h) (Fin h) R) :
    IsLowerTri (diagonal l * p.T - p.T * diagonal r) := fun i j hij => by
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, p.lower i j hij,
    Matrix.mul_zero, Matrix.zero_mul, sub_zero]

/-- **The diagonal action**: `D (l g - g r) = Γ(l, r)`. -/
theorem gam (hD : IsDiff p D) (l r : Fin n → Matrix (Fin h) (Fin h) R) :
    D (diagonal l * p.T - p.T * diagonal r) = p.gam l r :=
  hD.eq_of_lin (isLowerTri_diag_action l r) (p.linTangent_gam l r)

/-- The covector `M ↦ ⟨φ, D M_≤⟩` on all block matrices. -/
def pull (hD : IsDiff p D) (φ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) →ₗ[R] R where
  toFun := fun M => lpair φ (D (projLe M))
  map_add' := fun M N => by
    have e := hD.lincomb 1 (isLowerTri_projLe M) (isLowerTri_projLe N)
    rw [one_smul] at e
    rw [projLe_add, e]
    simp only [one_smul]
    exact lpair_add_right _ _ _
  map_smul' := fun t M => by
    have e := hD.lincomb t (isLowerTri_projLe M) (show IsLowerTri (0 : Matrix (Fin n) (Fin n)
      (Matrix (Fin h) (Fin h) R)) from fun _ _ _ => rfl)
    rw [add_zero] at e
    have e0 : D 0 = 0 := by
      have := hD.lincomb 1 (show IsLowerTri (0 : Matrix (Fin n) (Fin n)
      (Matrix (Fin h) (Fin h) R)) from fun _ _ _ => rfl) (show IsLowerTri (0 : Matrix
        (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) from fun _ _ _ => rfl)
      simp only [smul_zero, add_zero, one_smul] at this
      funext i
      have e1 := congrFun this i
      simpa using e1
    rw [projLe_smul, e, e0]
    simp only [Pi.zero_apply, add_zero, RingHom.id_apply]
    exact lpair_smul_right _ _ _

/-- The value of the pulled-back covector. -/
theorem pull_apply (hD : IsDiff p D) (φ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R)
    (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    hD.pull φ M = lpair φ (D (projLe M)) := rfl

/-- **Every list has a representative of `D* φ`.** -/
theorem exists_rep (hD : IsDiff p D) (φ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    ∃ η, RepresentsAdj D η φ := by
  obtain ⟨κ, hκ⟩ := exists_btr_eq_of_linear (hD.pull φ)
  exact ⟨κ, fun δT hl => by rw [hκ, pull_apply, hl.projLe_eq]⟩

/-- Two representatives of the same covector differ by a strictly lower matrix. -/
theorem rep_sub {η η' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {φ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (h1 : RepresentsAdj D η φ)
    (h2 : RepresentsAdj D η' φ) : IsStrictLowerTri (η - η') := fun i j hij => by
  refine eq_zero_of_trace_mul fun M => ?_
  have hl : IsLowerTri (single j i M) := fun r c hrc => by
    rw [single_apply]; split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact absurd hij (not_le.mpr hrc)
    · rfl
  have e := (h1 _ hl).trans (h2 _ hl).symm
  rw [btr_mul_single, btr_mul_single] at e
  rw [Matrix.sub_apply, Matrix.sub_mul, Matrix.trace_sub, e, sub_self]

/-- `R_g` does not see the choice of representative. -/
theorem targetForm_rep {η η' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {φ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (h1 : RepresentsAdj D η φ)
    (h2 : RepresentsAdj D η' φ) : targetForm p.T η = targetForm p.T η' := by
  have e := targetForm_add p.T η' (η - η')
  rw [add_sub_cancel, targetForm_of_isStrictLowerTri p.lower (rep_sub h1 h2), add_zero] at e
  exact e

/-- Representatives add. -/
theorem rep_add {η η' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {φ φ' : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (h1 : RepresentsAdj D η φ)
    (h2 : RepresentsAdj D η' φ') : RepresentsAdj D (η + η') (φ + φ') := fun δT hl => by
  rw [Matrix.add_mul, btr_add, h1 δT hl, h2 δT hl, lpair_add_left]

/-- **`Γ* ψ = (diag P_L, -diag P_R)`** for a representative `η` of `D* ψ`: pairing `η` with the
diagonal action `l g - g r` (the differential identity). -/
theorem diagActAdj_eq (hD : IsDiff p D) {η : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (hη : RepresentsAdj D η ψ) :
    diagActAdj p.rows ψ = Sum.elim (fun k => (p.T * η) k k) (fun k => -((η * p.T) k k)) := by
  apply lpair_ext
  intro w
  rw [← lpair_diagAct, lpair_comm]
  have hw : w = Sum.elim (fun k => w (Sum.inl k)) (fun k => w (Sum.inr k)) := by
    funext k; cases k <;> rfl
  have e : diagAct p.rows w = p.gam (fun k => w (.inl k)) (fun k => w (.inr k)) := by
    rw [ChartPoint.gam, ← hw]
  rw [e, ← hD.gam, ← hη _ (isLowerTri_diag_action _ _), Matrix.mul_sub, btr_sub,
    ← Matrix.mul_assoc η (diagonal _) p.T, btr_mul_comm, ← Matrix.mul_assoc, btr_mul_diagonal,
    ← Matrix.mul_assoc, btr_mul_diagonal]
  simp only [lpair, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.mul_neg,
    Matrix.trace_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => Matrix.trace_mul_comm _ _

/-- The form `⟨φ, D R_g D* ψ⟩`. -/
noncomputable def form (hD : IsDiff p D) (φ ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    R :=
  lpair φ (D (targetForm p.T (hD.exists_rep ψ).choose))

/-- The form computed with any representatives: `tr(η_φ R_g η_ψ)`. -/
theorem form_eq (hD : IsDiff p D) {ηφ ηψ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {φ ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (hφ : RepresentsAdj D ηφ φ)
    (hψ : RepresentsAdj D ηψ ψ) : btr (ηφ * targetForm p.T ηψ) = hD.form φ ψ := by
  rw [hφ _ (isLowerTri_targetForm p.lower _), targetForm_rep hψ (hD.exists_rep ψ).choose_spec]
  rfl

/-- The form `⟨φ, D R_g D* ψ⟩` is additive in `φ`. -/
theorem form_add_left (hD : IsDiff p D)
    (φ φ' ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    hD.form (φ + φ') ψ = hD.form φ ψ + hD.form φ' ψ :=
  lpair_add_left _ _ _

/-- The form `⟨φ, D R_g D* ψ⟩` is additive in `ψ`. -/
theorem form_add_right (hD : IsDiff p D)
    (φ ψ ψ' : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    hD.form φ (ψ + ψ') = hD.form φ ψ + hD.form φ ψ' := by
  obtain ⟨η, hη⟩ := hD.exists_rep ψ
  obtain ⟨η', hη'⟩ := hD.exists_rep ψ'
  obtain ⟨ηφ, hφ⟩ := hD.exists_rep φ
  rw [← hD.form_eq hφ (rep_add hη hη'), ← hD.form_eq hφ hη, ← hD.form_eq hφ hη', targetForm_add,
    Matrix.mul_add, btr_add]

/-- The diagonal part is the block diagonal matrix of the diagonal blocks. -/
theorem projDiag_eq_diagonal {α : Type*} [Zero α] (M : Matrix (Fin n) (Fin n) α) :
    projDiag M = diagonal fun k => M k k := by
  ext i j; rw [projDiag_apply]; by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, diagonal_apply_ne _ hij]

/-- **The symmetric sum** (the differential identity): `⟨φ, D R_g D* ψ⟩ + ⟨ψ, D R_g D* φ⟩ =
⟨φ, Γ Γ* ψ⟩`, by `(R_g + R_g*) η = (diag P_L) g + g diag P_R`. -/
theorem form_symm (hD : IsDiff p D) (φ ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    hD.form φ ψ + hD.form ψ φ = lpair φ (diagAct p.rows (diagActAdj p.rows ψ)) := by
  obtain ⟨η, hη⟩ := hD.exists_rep ψ
  obtain ⟨ηφ, hφ⟩ := hD.exists_rep φ
  rw [← hD.form_eq hφ hη, ← hD.form_eq hη hφ, btr_mul_comm η, btr_targetForm_mul, ← btr_add,
    ← Matrix.mul_add, targetForm_add_targetAdj, hD.diagActAdj_eq hη, projDiag_eq_diagonal,
    projDiag_eq_diagonal]
  have e : p.T * (diagonal fun k => (η * p.T) k k) =
      -(p.T * diagonal fun k => -((η * p.T) k k)) := by
    rw [← Matrix.mul_neg, ← diagonal_neg]; simp
  rw [e, ← sub_eq_add_neg, hφ _ (isLowerTri_diag_action _ _), hD.gam]
  rfl

end IsDiff

end Counting
