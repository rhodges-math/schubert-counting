module

public import SchubertCounting.Paper.CountingSquareTestPencil
public import SchubertCounting.Paper.CountingFoldedPadded

/-! # The cyclic deformation and its Frobenius relation ((7.26), (7.29))

Let `L/K` be a field extension with an automorphism `σ` of order dividing `k = m + 1` (the text's
`b_r`) and let `α ∈ L` have `k` pairwise distinct conjugates `σ^p α`. The Vandermonde matrix `V_α`
on these conjugates (`foldedVandermonde`) satisfies `J_1 σ(V_α) = V_α`. For a square `Y` over `K`,
the conjugate `M = V_α Y V_α⁻¹` (`foldedConjugate`) therefore satisfies `J_1 σ(M) = M J_1`.

* `cycDeform σ α Y` is (7.26): `Q(z)_{pq} = M_{pq}` for `p ≥ q` and `z M_{pq}` for `p < q`;
* `cycDeform_frobenius`: `J_z σ(Q(z)) = Q(z) J_z`, the column computation in the proof of (7.29);
* `cycSquare σ α Y g A` is `A_sq(z) = ∑_i A_i ⊗ Q_i(z)` over `E[z]`, for coefficient matrices
  `A_i` over `E₀` and a ring map `g : E₀ → E` into a division ring `E` over `L`;
* `cycSquare_frobenius` is (7.29): `A_sq(z) J(z) = J(z) Frob(A_sq(z))` with `J(z) = Id_a ⊗ J_z`,
  for an endomorphism `ρ` of `E` acting as `σ` on `L` and fixing the entries of the `A_i`;
* `cycAt x` evaluates `E[z]` at a central `x ∈ M`, and `cycFrac` embeds `E[z]` in `E(z)`;
  `cycSquare_frobenius_at` and `cycSquare_frobenius_frac` are (7.29) after these maps, and
  `cycSquare_at` identifies `A_sq(x)` with `∑_i A_i ⊗ Q_i(x)` for `Q_i(x)` over `M`.
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Polynomial SkewFields

noncomputable section

attribute [local instance] sqFracDivisionRing

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m l a : ℕ}

/-- **(7.26).** The cyclic deformation `Q(z)` of `M = V_α Y V_α⁻¹`: the entries strictly above
the diagonal are multiplied by the central indeterminate `z`. -/
def cycDeform (σ : L ≃ₐ[K] L) (α : L) (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) L[X] :=
  Matrix.of fun p q => C (foldedConjugate σ α Y p q) * (if p < q then X else 1)

/-- Every entry of `Q(z)` has degree at most one. -/
theorem cycDeform_natDegree (σ : L ≃ₐ[K] L) (α : L) (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (p q : Fin (m + 1)) : (cycDeform σ α Y p q).natDegree ≤ 1 := by
  simp only [cycDeform, Matrix.of_apply]
  split_ifs
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · rw [mul_one, natDegree_C]
    exact zero_le_one

/-- Frobenius conjugates `M = V_α Y V_α⁻¹` by the cyclic shift: `J_1 σ(M) = M J_1`. -/
theorem cycConj_frobenius (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    foldedShift (1 : L) * (foldedConjugate σ α Y).map σ =
      foldedConjugate σ α Y * foldedShift (1 : L) := by
  let V := foldedVandermonde (m := m) σ α
  have hV : IsUnit V := foldedVandermonde_isUnit σ α hα
  have hJV : foldedShift (1 : L) * V.map σ = V := (sqVandermonde_frobenius σ hσ α).1
  have hY : (Y.map (algebraMap K L)).map σ = Y.map (algebraMap K L) := by
    refine Matrix.ext fun p q => ?_
    simp only [Matrix.map_apply, AlgEquiv.commutes]
  have hR : V.map σ * (Ring.inverse V).map σ = 1 := by
    rw [← Matrix.map_mul, Ring.mul_inverse_cancel _ hV, Matrix.map_one _ (map_zero σ) (map_one σ)]
  have hL : (Ring.inverse V * foldedShift (1 : L)) * V.map σ = 1 := by
    rw [mul_assoc, hJV, Ring.inverse_mul_cancel _ hV]
  have hInv : (Ring.inverse V).map σ = Ring.inverse V * foldedShift (1 : L) :=
    (left_inv_eq_right_inv hL hR).symm
  change foldedShift (1 : L) * (V * Y.map (algebraMap K L) * Ring.inverse V).map σ =
    V * Y.map (algebraMap K L) * Ring.inverse V * foldedShift (1 : L)
  rw [Matrix.map_mul, Matrix.map_mul, hY, hInv]
  simp only [← Matrix.mul_assoc]
  rw [hJV]

/-- The column computation of (7.29) for one deformation: `J_z σ(Q(z)) = Q(z) J_z`. Passing from
`M` to `Q(z)` multiplies the first `j - 1` entries of column `j` by `z`; after the cyclic shift
these factors sit in positions `2, …, j`, and `J_z` contributes the factor in position `1`. -/
theorem cycDeform_frobenius (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    foldedShift X * (cycDeform σ α Y).map (mapRingHom (σ : L →+* L)) =
      cycDeform σ α Y * foldedShift X := by
  have hM (p j : Fin (m + 1)) :
      σ (foldedConjugate σ α Y (p - 1) j) = foldedConjugate σ α Y p (j + 1) := by
    have h := congrFun (congrFun (cycConj_frobenius σ hσ α hα Y) p) j
    rw [foldedShift_mul_apply, mul_foldedShift_apply, ite_self, ite_self, one_mul,
      mul_one] at h
    exact h
  refine Matrix.ext fun p j => ?_
  rw [foldedShift_mul_apply, mul_foldedShift_apply]
  simp only [cycDeform, Matrix.map_apply, Matrix.of_apply, coe_mapRingHom, Polynomial.map_mul,
    Polynomial.map_C, apply_ite (Polynomial.map (σ : L →+* L)), Polynomial.map_X,
    Polynomial.map_one]
  have hM' : (σ : L →+* L) (foldedConjugate σ α Y (p - 1) j) =
      foldedConjugate σ α Y p (j + 1) := hM p j
  rw [hM']
  have hp1 : ((p - 1 : Fin (m + 1)) : ℕ) = if p = 0 then m else p.val - 1 := Fin.coe_sub_one p
  have hj1 : ((j + 1 : Fin (m + 1)) : ℕ) = if j = Fin.last m then 0 else j.val + 1 :=
    Fin.val_add_one j
  have h0 : p = 0 ↔ p.val = 0 := Fin.ext_iff
  have hl : j = Fin.last m ↔ j.val = m := Fin.ext_iff
  have hpm := p.isLt
  have hjm := j.isLt
  simp only [Fin.lt_def, h0, hl] at hp1 hj1 ⊢
  split_ifs at hp1 hj1 ⊢ <;> first | omega | ring1

variable {E₀ E : Type*} [DivisionRing E₀] [DivisionRing E] [Algebra L E]

/-- `A_sq(z) = ∑_i A_i ⊗ Q_i(z)` over `E[z]`, with the coefficient matrices mapped by `g`
(rows and columns indexed by `Fin a × Fin k`). -/
def cycSquare (σ : L ≃ₐ[K] L) (α : L) (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (g : E₀ →+* E) (A : Fin l → Matrix (Fin a) (Fin a) E₀) :
    Matrix (Fin a × Fin (m + 1)) (Fin a × Fin (m + 1)) E[X] :=
  flatMat (foldedBlocks (fun i => (A i).map (C.comp g))
    fun i => (cycDeform σ α (Y i)).map (mapRingHom (algebraMap L E)))

/-- The entries of `A_sq(z)`. -/
theorem cycSquare_apply (σ : L ≃ₐ[K] L) (α : L) (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (g : E₀ →+* E) (A : Fin l → Matrix (Fin a) (Fin a) E₀) (p q : Fin a × Fin (m + 1)) :
    cycSquare σ α Y g A p q =
      ∑ i, C (g (A i p.1 q.1)) * (cycDeform σ α (Y i) p.2 q.2).map (algebraMap L E) := by
  simp [cycSquare, flatMat, foldedBlocks, Matrix.sum_apply, Matrix.scalar_apply,
    Matrix.diagonal_mul]

/-- Every entry of `A_sq(z)` has degree at most one. -/
theorem cycSquare_natDegree (σ : L ≃ₐ[K] L) (α : L)
    (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g : E₀ →+* E)
    (A : Fin l → Matrix (Fin a) (Fin a) E₀) (p q : Fin a × Fin (m + 1)) :
    (cycSquare σ α Y g A p q).natDegree ≤ 1 := by
  rw [cycSquare_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (cycDeform_natDegree σ α _ _ _))

/-- **(7.29)** over `E[z]`: `A_sq(z) J(z) = J(z) Frob(A_sq(z))`, where `J(z) = Id_a ⊗ J_z` and
`Frob` acts on the coefficients by `ρ`, which acts as `σ` on `L` and fixes the entries of the
`A_i`, while fixing `z`. -/
theorem cycSquare_frobenius (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g : E₀ →+* E)
    (A : Fin l → Matrix (Fin a) (Fin a) E₀) (ρ : E →+* E)
    (hρ : ∀ x : L, ρ (algebraMap L E x) = algebraMap L E (σ x))
    (hA : ∀ i p q, ρ (g (A i p q)) = g (A i p q)) :
    cycSquare σ α Y g A * foldedRepeatHom (foldedShift X) =
      foldedRepeatHom (foldedShift X) * (cycSquare σ α Y g A).map (mapRingHom ρ) := by
  let ψ : E[X] →+* E[X] := mapRingHom ρ
  let ι : L[X] →+* E[X] := mapRingHom (algebraMap L E)
  let Jz := foldedShift (m := m) (X : E[X])
  have hCentral (i j : Fin (m + 1)) (x : E[X]) : Commute (Jz i j) x := by
    dsimp only [Jz, foldedShift]
    split_ifs
    · exact Polynomial.commute_X x
    · exact Commute.one_left _
    · exact Commute.zero_left _
  have hι : ψ.comp ι = ι.comp (mapRingHom (σ : L →+* L)) := by
    refine Polynomial.ringHom_ext (fun x => ?_) ?_
    · simp [ψ, ι, hρ]
    · simp [ψ, ι]
  have hJι : (foldedShift (m := m) (X : L[X])).map ι = Jz := by
    rw [foldedShift_map]
    simp [ι, Jz]
  have hφ (i : Fin l) : ((A i).map (C.comp g)).map ψ = (A i).map (C.comp g) := by
    refine Matrix.ext fun p q => ?_
    simp [ψ, hA]
  have hY (i : Fin l) : ((cycDeform σ α (Y i)).map ι).map ψ =
      ((cycDeform σ α (Y i)).map (mapRingHom (σ : L →+* L))).map ι := by
    rw [Matrix.map_map, Matrix.map_map]
    exact congrArg (fun f => (cycDeform σ α (Y i)).map f) (congrArg DFunLike.coe hι)
  change flatMat (foldedBlocks _ _) * foldedRepeatHom Jz =
    foldedRepeatHom Jz * (flatMat (foldedBlocks _ _)).map ψ
  rw [foldedBlocks_map, foldedBlocks_mul_left _ _ _ hCentral, foldedBlocks_mul_right]
  congr 2
  · funext i
    exact (hφ i).symm
  · funext i
    have h2 := congrArg ι.mapMatrix (cycDeform_frobenius σ hσ α hα (Y i))
    simp only [RingHom.mapMatrix_apply, map_mul] at h2
    rw [hJι] at h2
    exact (h2.symm.trans (congrArg (Jz * ·) (hY i).symm))

variable {M : Type*} [Field M] [Algebra M E]

variable (E) in
/-- Evaluation of `E[z]` at the central element `x ∈ M`. -/
def cycAt (x : M) : E[X] →+* E :=
  eval₂RingHom' (RingHom.id E) (algebraMap M E x) fun e => (Algebra.commutes x e).symm

/-- `cycAt x` fixes the constants. -/
@[simp] theorem cycAt_C (x : M) (e : E) : cycAt E x (C e) = e := by
  change eval₂ (RingHom.id E) (algebraMap M E x) (C e) = e
  rw [eval₂_C, RingHom.id_apply]

/-- `cycAt x` sends `z` to `x`. -/
@[simp] theorem cycAt_X (x : M) : cycAt E x X = algebraMap M E x := by
  change eval₂ (RingHom.id E) (algebraMap M E x) X = _
  rw [eval₂_X]

variable (E) in
/-- The embedding of `E[z]` in the division ring of right fractions `E(z)`. -/
def cycFrac : E[X] →+* Frac E Unit :=
  eval₂RingHom' foldedFractionConst sqVar fun _ => (sqVar_commute _).symm

/-- `cycFrac` sends constants to constants. -/
@[simp] theorem cycFrac_C (e : E) : cycFrac E (C e) = foldedFractionConst e := by
  simp [cycFrac]

/-- `cycFrac` sends `z` to the central variable of `E(z)`. -/
@[simp] theorem cycFrac_X : cycFrac E X = sqVar := by
  simp [cycFrac]

/-- Frobenius on coefficients commutes with evaluation: `ρ(f(x)) = (ρ f)(τ x)`. -/
theorem cycAt_comp_map (τ : M →+* M) (ρ : E →+* E)
    (hρM : ∀ x : M, ρ (algebraMap M E x) = algebraMap M E (τ x)) (x : M) :
    (cycAt E (τ x)).comp (mapRingHom ρ) = ρ.comp (cycAt E x) := by
  refine Polynomial.ringHom_ext (fun e => ?_) ?_
  · simp
  · simp [hρM]

/-- Frobenius on coefficients commutes with `E[z] → E(z)`. -/
theorem cycFrac_comp_map (ρ : E →+* E) :
    (cycFrac E).comp (mapRingHom ρ) = (mapCoeffs ρ).comp (cycFrac E) := by
  refine Polynomial.ringHom_ext (fun e => ?_) ?_
  · simp
  · simp [mapCoeffs_sqVar]

/-- (7.29) evaluated at `τ x`: `A_sq(τx) J(τx) = J(τx) ρ(A_sq(x))`. -/
theorem cycSquare_frobenius_at (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g : E₀ →+* E)
    (A : Fin l → Matrix (Fin a) (Fin a) E₀) (ρ : E →+* E)
    (hρ : ∀ x : L, ρ (algebraMap L E x) = algebraMap L E (σ x))
    (hA : ∀ i p q, ρ (g (A i p q)) = g (A i p q)) (τ : M →+* M)
    (hρM : ∀ x : M, ρ (algebraMap M E x) = algebraMap M E (τ x)) (x : M) :
    (cycSquare σ α Y g A).map (cycAt E (τ x)) *
        foldedRepeatHom (foldedShift (algebraMap M E (τ x))) =
      foldedRepeatHom (foldedShift (algebraMap M E (τ x))) *
        ((cycSquare σ α Y g A).map (cycAt E x)).map ρ := by
  have h := congrArg (cycAt E (τ x)).mapMatrix (cycSquare_frobenius σ hσ α hα Y g A ρ hρ hA)
  simp only [RingHom.mapMatrix_apply, map_mul, foldedRepeat_map, foldedShift_map, cycAt_X,
    Matrix.map_map] at h
  rw [h, ← RingHom.coe_comp, cycAt_comp_map τ ρ hρM x, RingHom.coe_comp, Matrix.map_map]

/-- (7.29) over `E(z)`: `A_sq(z) J(z) = J(z) Frob(A_sq(z))`, with `Frob = mapCoeffs ρ`. -/
theorem cycSquare_frobenius_frac (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g : E₀ →+* E)
    (A : Fin l → Matrix (Fin a) (Fin a) E₀) (ρ : E →+* E)
    (hρ : ∀ x : L, ρ (algebraMap L E x) = algebraMap L E (σ x))
    (hA : ∀ i p q, ρ (g (A i p q)) = g (A i p q)) :
    (cycSquare σ α Y g A).map (cycFrac E) * foldedRepeatHom (foldedShift sqVar) =
      foldedRepeatHom (foldedShift sqVar) *
        ((cycSquare σ α Y g A).map (cycFrac E)).map (mapCoeffs ρ) := by
  have h := congrArg (cycFrac E).mapMatrix (cycSquare_frobenius σ hσ α hα Y g A ρ hρ hA)
  simp only [RingHom.mapMatrix_apply, map_mul, foldedRepeat_map, foldedShift_map, cycFrac_X,
    Matrix.map_map] at h
  rw [h, ← RingHom.coe_comp, cycFrac_comp_map ρ, RingHom.coe_comp, Matrix.map_map]

/-- `A_sq(x) = ∑_i A_i ⊗ Q_i(x)`, where `Q_i(x)` is the specialization of `Q_i(z)` over `M`. -/
theorem cycSquare_at [Algebra L M] [IsScalarTower L M E] (σ : L ≃ₐ[K] L) (α : L)
    (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g : E₀ →+* E)
    (A : Fin l → Matrix (Fin a) (Fin a) E₀) (x : M) :
    (cycSquare σ α Y g A).map (cycAt E x) =
      tensMat (fun i => (A i).map g)
        (fun i => (cycDeform σ α (Y i)).map (eval₂RingHom (algebraMap L M) x)) := by
  have hc : (cycAt E x).comp (mapRingHom (algebraMap L E)) =
      (algebraMap M E).comp (eval₂RingHom (algebraMap L M) x) := by
    refine Polynomial.ringHom_ext (fun e => ?_) ?_
    · simp [IsScalarTower.algebraMap_apply L M E]
    · simp
  refine Matrix.ext fun p q => ?_
  rw [Matrix.map_apply, cycSquare_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, cycAt_C]
  change _ = g (A i p.1 q.1) * algebraMap M E (eval₂RingHom (algebraMap L M) x
    (cycDeform σ α (Y i) p.2 q.2))
  congr 1
  exact congrFun (congrArg DFunLike.coe hc) _

end

end Counting
