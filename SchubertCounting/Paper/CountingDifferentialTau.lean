module

public import SchubertCounting.Paper.CountingDifferentialForm
public import SchubertCounting.Paper.CountingDifferentialAssembly

/-!
# The diagonal factor (the differential identity)

For a covector `b'` on the `τ` positions of `Q` the pullback is `η = V⁻¹ τ⁻¹ b' P_{w₀} U⁻¹`: the
diagonal of `P_{w₀} U⁻¹ δg V⁻¹ τ⁻¹` is `δτ τ⁻¹`, since the two unitriangular factors contribute
strictly triangular matrices (`IsDiff.rep_tau`). Then `R_g η = g diag P_R` (`targetForm_diagFactor`)
is a right diagonal variation, with list `Γ(0, r)`, and this is `𝒦 ψ` (`IsDiff.form_tau`): the
blocks against `τ` of `D R_g D*` and `𝒦` agree.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The `τ` positions of `Q`. -/
def IsTauPos (i : Fin (outLen n a a' z)) : Prop :=
  paramCount a' z ≤ i.val ∧ i.val < paramCount a' z + n

/-- The `τ` positions are decidable. -/
instance (i : Fin (outLen n a a' z)) : Decidable (IsTauPos i) := by
  unfold IsTauPos; infer_instance

/-- The positions of `y` are not `τ` positions. -/
theorem not_isTauPos_yIdx (k : ℕ) (hk : k < paramCount a' z) :
    ¬ IsTauPos (yIdx (a := a) k hk) := fun h => by
  have := h.1; simp [yIdx] at this; omega

/-- The positions of `ζ` are not `τ` positions. -/
theorem not_isTauPos_zIdx (k : ℕ) (hk : k < paramCount a (Fin.revPerm * a')) :
    ¬ IsTauPos (zIdx (z := z) k hk) := fun h => by
  have := h.2; simp [zIdx] at this; omega

/-- The positions of `x` are not `τ` positions. -/
theorem not_isTauPos_xIdx (k : ℕ) (hk : k < paramCount a z) :
    ¬ IsTauPos (xIdx (a' := a') k hk) := fun h => by
  have := h.2; simp [xIdx] at this; omega

/-- The block trace against a block diagonal matrix. -/
theorem btr_diagonal_mul (d : Fin n → Matrix (Fin h) (Fin h) R)
    (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (diagonal d * M) = ∑ k, (d k * M k k).trace := by
  simp [btr, Matrix.diagonal_mul]

/-- Pairing with a list supported on the `τ` positions. -/
theorem lpair_tau {ψ ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    (hψ : SupportedOn IsTauPos ψ) :
    lpair ψ ξ = ∑ k : Fin n, (ψ (tIdx k.1 k.2) * ξ (tIdx k.1 k.2)).trace := by
  rw [lpair]
  symm
  refine Fintype.sum_of_injective (fun k : Fin n => tIdx (a := a) (a' := a') (z := z) k.1 k.2)
    (fun k k' e => Fin.ext (by simpa [tIdx] using congrArg Fin.val e)) _ _ (fun i hi => ?_)
    (fun k => rfl)
  have : ¬ IsTauPos i := fun hτ => by
    obtain ⟨hτ1, hτ2⟩ := hτ
    exact hi ⟨⟨i.val - paramCount a' z, by omega⟩, Fin.ext (by simp [tIdx]; omega)⟩
  rw [hψ i this, Matrix.zero_mul, Matrix.trace_zero]

/-- Every `τ` position is the position of some `τ_j`. -/
theorem exists_tIdx_of_isTauPos {i : Fin (outLen n a a' z)} (hi : IsTauPos i) :
    ∃ j hj, i = tIdx j hj := by
  obtain ⟨h1, h2⟩ := hi
  exact ⟨i.val - paramCount a' z, by omega, Fin.ext (by simp [tIdx]; omega)⟩

/-- `Γ*` at `r_j` of a list supported on the `τ` positions: `-Ad_{τ_j⁻¹} ψ_{τ_j}`. -/
theorem diagActAdj_tau_inr (p : ChartPoint R n h a a' z)
    {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (hψ : SupportedOn IsTauPos ψ)
    (j : Fin n) : diagActAdj p.rows ψ (Sum.inr j) =
      -adConj (p.diag_τ.2 j).unit⁻¹ (ψ (tIdx j.1 j.2)) := by
  rw [diagActAdj, Finset.sum_eq_single (tIdx j.1 j.2)]
  · simp [ChartPoint.rows_tIdx, ChartPoint.tauRow]
  · intro i _ hi
    by_cases hτ : IsTauPos i
    · obtain ⟨j', hj', rfl⟩ := exists_tIdx_of_isTauPos hτ
      have hne : (⟨j', hj'⟩ : Fin n) ≠ j := fun e => hi (by subst e; rfl)
      simp [ChartPoint.rows_tIdx, ChartPoint.tauRow, hne]
    · simp [hψ i hτ]
  · simp

/-- **`Γ(0, r) = 𝒦 ψ`** for `ψ` supported on the `τ` positions and `r` the right part of
`Γ* ψ`: the column of `𝒦` at `τ` has the identity at `τ`, `Γ_y Γ_τ*` above it, and nothing
else. -/
theorem gam_eq_kForm_tau (p : ChartPoint R n h a a' z)
    {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (hψ : SupportedOn IsTauPos ψ) :
    p.gam (fun _ => 0) (fun k => diagActAdj p.rows ψ (Sum.inr k)) = kForm p.rows ψ := by
  funext i
  rcases outIdx_cases i with ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · have e : p.gam (fun _ => 0) (fun k => diagActAdj p.rows ψ (Sum.inr k)) (yIdx k hk) =
        diagAct p.rows (diagActAdj p.rows ψ) (yIdx k hk) := by
      rw [ChartPoint.gam, diagAct, diagAct, p.rows_yIdx]; rfl
    rw [e, diagAct_diagActAdj, kForm, hψ _ (not_isTauPos_yIdx k hk), zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hτ : IsTauPos j
    · have hlt : yIdx (a := a) k hk < j := Fin.lt_def.mpr (by have := hτ.1; simp [yIdx]; omega)
      simp only [hlt, ↓reduceIte]
    · rw [hψ j hτ, diagBlock_zero]; simp
  · rw [ChartPoint.gam, diagAct, p.rows_tIdx]
    simp only [ChartPoint.tauRow, Sum.elim_inl, Sum.elim_inr, zero_sub]
    rw [diagActAdj_tau_inr p hψ ⟨j, hj⟩, map_neg, neg_neg, adConj_adConj_inv, kForm,
      Finset.sum_eq_zero, add_zero]
    intro i _
    split_ifs with hlt
    · by_cases hτ : IsTauPos i
      · obtain ⟨j', hj', rfl⟩ := exists_tIdx_of_isTauPos hτ
        have hne : j' ≠ j := fun e => by subst e; exact lt_irrefl _ hlt
        have hne' : (⟨j', hj'⟩ : Fin n) ≠ ⟨j, hj⟩ := fun e => hne (Fin.mk.inj e)
        simp [diagBlock, diagAct, diagActAdj_single, ChartPoint.rows_tIdx, ChartPoint.tauRow,
          hne']
      · rw [hψ i hτ, diagBlock_zero]
    · rfl
  · rw [ChartPoint.gam, diagAct, p.rows_zIdx]
    simp only [DiagRow.inl, Sum.elim_inl, map_zero, sub_zero]
    rw [kForm, hψ _ (not_isTauPos_zIdx k hk), zero_add, Finset.sum_eq_zero]
    intro i _
    split_ifs with hlt
    · have hτ : ¬ IsTauPos i := fun hτ => by
        have := hτ.2; have := Fin.lt_def.mp hlt; simp [zIdx] at this; omega
      rw [hψ i hτ, diagBlock_zero]
    · rfl
  · rw [ChartPoint.gam, diagAct, p.rows_xIdx]
    simp only [DiagRow.inl, Sum.elim_inl, map_zero, sub_zero]
    rw [kForm, hψ _ (not_isTauPos_xIdx k hk), zero_add, Finset.sum_eq_zero]
    intro i _
    split_ifs with hlt
    · have hτ : ¬ IsTauPos i := fun hτ => by
        have := hτ.2; have := Fin.lt_def.mp hlt; simp [xIdx] at this; omega
      rw [hψ i hτ, diagBlock_zero]
    · rfl

namespace IsDiff

variable {p : ChartPoint R n h a a' z}
  {D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) →
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}

/-- **The pullback of a covector on `δτ τ⁻¹`**: `η = V⁻¹ τ⁻¹ b' P_{w₀} U⁻¹` represents `D* ψ` for
`ψ` supported on the `τ` positions, `b' = diag(ψ_τ)`. -/
theorem rep_tau (hD : IsDiff p D) {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    (hψ : SupportedOn IsTauPos ψ) {Ui Vi τi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hUi : IsUpper Ui) (hUiU : Ui * p.U = 1) (hVi : IsUpper Vi) (hVVi : p.V * Vi = 1)
    (hτid : ∀ r c : Fin n, r ≠ c → τi r c = 0) (hττi : p.τ * τi = 1) :
    RepresentsAdj D (Vi * τi * diagonal (fun k => ψ (tIdx k.1 k.2)) * permBlock Fin.revPerm * Ui)
      ψ := by
  intro δT hl
  obtain ⟨δb, δU, δV, δc, -, hU, hV, -, -, -, eF⟩ := hD.tangent δT hl
  set ξ := D δT with hξ
  set P : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) := permBlock Fin.revPerm with hPdef
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have h1 : ∀ X, p.V * (Vi * X) = X := fun X => by rw [← Matrix.mul_assoc, hVVi, Matrix.one_mul]
  have h2 : ∀ X, Ui * (p.U * X) = X := fun X => by rw [← Matrix.mul_assoc, hUiU, Matrix.one_mul]
  have h4 : ∀ X, P * (P * X) = X := fun X => by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
  set b' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
    diagonal (fun k => ψ (tIdx k.1 k.2))
  have e1 : btr (Vi * τi * b' * P * Ui * δT) =
      btr (b' * (P * (Ui * (δU * P)))) + btr (b' * (p.dTau ξ * τi)) +
        btr (b' * (p.τ * (δV * (Vi * τi)))) := by
    rw [show Vi * τi * b' * P * Ui * δT = (Vi * τi) * (b' * (P * (Ui * δT))) by
      simp only [Matrix.mul_assoc], btr_mul_comm, eF]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, h1, h2, h4, hττi,
      Matrix.mul_one, btr_add]
  have hτu : IsUpper p.τ := isUpper_of_diag p.diag_τ.1
  have hL : IsStrictLowerTri (P * (Ui * δU) * P) := IsStrictUpperTri.rev_conj (hUi.mul_strict hU)
  have hUp : IsStrictUpperTri (p.τ * (δV * Vi) * τi) :=
    (hτu.mul_strict (hV.mul_upper hVi)).mul_upper (isUpper_of_diag hτid)
  have z1 : btr (b' * (P * (Ui * (δU * P)))) = 0 := by
    rw [btr_diagonal_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hL k k le_rfl
    simp only [Matrix.mul_assoc] at this
    rw [this, Matrix.mul_zero, Matrix.trace_zero]
  have z3 : btr (b' * (p.τ * (δV * (Vi * τi)))) = 0 := by
    rw [btr_diagonal_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hUp k k le_rfl
    simp only [Matrix.mul_assoc] at this
    rw [this, Matrix.mul_zero, Matrix.trace_zero]
  have hττ : ∀ k, p.τ k k * τi k k = 1 := fun k => by
    have e := congrFun (congrFun hττi k) k
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun m _ hm => by
      rw [p.diag_τ.1 k m (Ne.symm hm), Matrix.zero_mul]) (by simp), Matrix.one_apply_eq] at e
    exact e
  rw [e1, z1, z3, zero_add, add_zero, btr_diagonal_mul, lpair_tau hψ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ChartPoint.dTau, Matrix.diagonal_mul, Matrix.mul_assoc, hττ, Matrix.mul_one]

/-- **The blocks against `τ`** (the diagonal factor in the proof of the differential identity
`D R_g D* = 𝒦`): `⟨φ, D R_g D* ψ⟩ = ⟨φ, 𝒦 ψ⟩` for `ψ` supported on the `τ` positions. -/
theorem form_tau (hD : IsDiff p D) {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    (hψ : SupportedOn IsTauPos ψ) (φ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    hD.form φ ψ = lpair φ (kForm p.rows ψ) := by
  obtain ⟨Ui, hUi, hUiU, -⟩ := p.upper_U.inUpperBorel.exists_inv
  obtain ⟨Vi, hVi, -, hVVi⟩ := p.upper_V.inUpperBorel.exists_inv
  obtain ⟨τi, hτid, hττi, -⟩ := p.diag_τ.exists_inv
  have hη := hD.rep_tau hψ hUi.1 hUiU hVi.1 hVVi hτid hττi
  obtain ⟨ηφ, hφ⟩ := hD.exists_rep φ
  obtain ⟨-, -, hR⟩ := targetForm_diagFactor (b' := diagonal fun k => ψ (tIdx k.1 k.2)) p.factor
    p.upper_U.1 p.upper_V.1 hUi.1 hVi.1 hUiU hVVi hττi p.diag_τ.1 hτid
    (fun r c h => diagonal_apply_ne _ h)
  rw [← hD.form_eq hφ hη, hR, projDiag_eq_diagonal]
  set η := Vi * τi * diagonal (fun k => ψ (tIdx k.1 k.2)) * permBlock Fin.revPerm * Ui
  have e : p.T * diagonal (fun k => (η * p.T) k k) = diagonal (fun _ => 0) * p.T -
      p.T * diagonal (fun k => -((η * p.T) k k)) := by
    ext i j : 1
    simp [Matrix.mul_diagonal]
  have hr : (fun k => -((η * p.T) k k)) = fun k => diagActAdj p.rows ψ (Sum.inr k) := by
    funext k; rw [hD.diagActAdj_eq hη]; rfl
  rw [e, hφ _ (isLowerTri_diag_action _ _), hD.gam, hr, gam_eq_kForm_tau p hψ]

end IsDiff

end Counting
