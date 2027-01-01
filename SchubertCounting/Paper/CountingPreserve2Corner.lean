module

public import SchubertCounting.Paper.CountingPreserve2Step

/-! # The inverse corner at an evaluation

For basis changes `P`, `Q` of (7.49) and an evaluation `S` with central entries for which
`N̄(S)` is invertible, (7.50) writes the output `f(S)` as `π^{d_r+d_c}` times the bottom-left block
of `N(S)⁻¹`, which is integral with reduction the bottom-left block of `N̄(S)⁻¹`
(`corner_eval`). The same statement covers `𝖦`, `T` and any tuple over `K`.

* `orders_of_corner`: if that block of `N̄(S)⁻¹` is invertible, `f(S)` has minimum entry order
  `d_r + d_c` and invertible initial matrix;
* `eq_zero_of_corners`: if the sums `d_r + d_c` are unbounded above, `f(S) = 0`;
* `submatrix_tensor`: deleting the first block row and the last block column of `N̄(S)` gives
  `L(S)`.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields FixedJoin

noncomputable section

variable {R : Type*} [DivisionRing R] {m b : ℕ}

/-- Deleting the first block row and the last block column of an evaluation gives the
evaluation of the deleted pencil. -/
theorem submatrix_tensor {S' : Type*} [DivisionRing S'] (φ : R →+* S') {p : ℕ}
    (C : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) R)
    (Y : Option (Fin m) → Matrix (Fin p) (Fin p) S') :
    (divisionPencilTensor φ C Y).submatrix (Prod.map Fin.succ id) (Prod.map Fin.castSucc id) =
      divisionPencilTensor φ (delPencil C) Y :=
  rfl

/-- If `P`, `Q` are invertible, `N = P A Q` is integral and `N̄(Y)` is invertible, then `N(Y)` is
integral with invertible reduction and `A(Y)` is invertible. -/
theorem isUnit_eval_of_normalized {S' : Type*} [DivisionRing S'] (φ : R →+* S') {p : ℕ}
    (Y : Option (Fin m) → Matrix (Fin p) (Fin p) S') (hY : ∀ f x y c, Commute (Y f x y) (φ c))
    {A : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur R)}
    {P Q : Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur R)} (hP : IsUnit P) (hQ : IsUnit Q)
    (hN : ∀ i, IsIntMat (P * A i * Q))
    (hNr : IsUnit (divisionPencilTensor φ (fun i => redMat (P * A i * Q)) Y)) :
    IsUnit (letterTensorLaur φ A Y) := by
  set NY := letterTensorLaur φ (fun i => P * A i * Q) Y
  have hNYi : IsIntMat NY := isIntMat_letterTensorLaur φ _ Y hN
  rw [← redMat_letterTensorLaur φ _ Y hN] at hNr
  have hNYu : IsUnit NY := by
    obtain ⟨-, B, -, h1, h2⟩ := isIntUnit_of_isUnit_redMat hNYi hNr
    exact ⟨⟨NY, B, h1, h2⟩, rfl⟩
  have hch : NY = kronId (P.map (mapL φ)) * letterTensorLaur φ A Y * kronId (Q.map (mapL φ)) :=
    letterTensorLaur_change φ A Y hY P Q
  obtain ⟨u, hu⟩ := hP.map (RingHom.mapMatrix (mapL φ))
  obtain ⟨v, hv⟩ := hQ.map (RingHom.mapMatrix (mapL φ))
  have e : letterTensorLaur φ A Y = kronId (u⁻¹).val * NY * kronId (v⁻¹).val := by
    rw [hch]
    change _ = kronId (u⁻¹).val * (kronId (RingHom.mapMatrix (mapL φ) P) *
      letterTensorLaur φ A Y * kronId (RingHom.mapMatrix (mapL φ) Q)) * kronId (v⁻¹).val
    rw [← hu, ← hv]
    calc letterTensorLaur φ A Y = kronId ((u⁻¹).val * u.val) * letterTensorLaur φ A Y *
          kronId (v.val * (v⁻¹).val) := by
            rw [u.inv_mul, v.mul_inv, kronId_one, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [kronId_mul, kronId_mul]; simp only [Matrix.mul_assoc]
  rw [e]
  exact ((isUnit_kronId (Units.isUnit _)).mul hNYu).mul (isUnit_kronId (Units.isUnit _))

/-- **(7.50) at an evaluation.** Let `P`, `Q` be invertible with `N = P A Q` integral,
`η_r Q = π^{d_r} e_{b+1}^T` and `P η_c = π^{d_c} e_1`, and let `Y` have entries commuting with
the coefficients, with `N̄(Y)` invertible. Then `A(Y)` is invertible and
`f(Y) = π^{d_r+d_c} Z` for an integral `Z` whose reduction is the bottom-left block of
`N̄(Y)⁻¹`. -/
theorem corner_eval {S' : Type*} [DivisionRing S'] (φ : R →+* S') {p : ℕ}
    (Y : Option (Fin m) → Matrix (Fin p) (Fin p) S') (hY : ∀ f x y c, Commute (Y f x y) (φ c))
    {A : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur R)}
    {ηr ηc : Fin (b + 1) → Laur R} {P Q : Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur R)}
    {dr dc : ℤ} (hP : IsUnit P) (hQ : IsUnit Q) (hN : ∀ i, IsIntMat (P * A i * Q))
    (hNr : IsUnit (divisionPencilTensor φ (fun i => redMat (P * A i * Q)) Y))
    (hr : Matrix.vecMul ηr Q = Pi.single (Fin.last b) (piPow dr))
    (hc : P *ᵥ ηc = Pi.single (0 : Fin (b + 1)) (piPow dc)) :
    IsUnit (letterTensorLaur φ A Y) ∧ ∃ Z : Matrix (Fin p) (Fin p) (Laur S'), IsIntMat Z ∧
      redMat Z =
        cornerBlock (Ring.inverse (divisionPencilTensor φ (fun i => redMat (P * A i * Q)) Y)) ∧
      outMat (letterTensorLaur φ A Y) (mapL φ ∘ ηr) (mapL φ ∘ ηc) =
        (piPow (dr + dc) : Laur S') • Z := by
  set NY := letterTensorLaur φ (fun i => P * A i * Q) Y
  have hNYi : IsIntMat NY := isIntMat_letterTensorLaur φ _ Y hN
  have hNYr : redMat NY = divisionPencilTensor φ (fun i => redMat (P * A i * Q)) Y :=
    redMat_letterTensorLaur φ _ Y hN
  rw [← hNYr] at hNr ⊢
  have hNYu : IsUnit NY := by
    obtain ⟨-, B, -, h1, h2⟩ := isIntUnit_of_isUnit_redMat hNYi hNr
    exact ⟨⟨NY, B, h1, h2⟩, rfl⟩
  set P' := P.map (mapL φ)
  set Q' := Q.map (mapL φ)
  have hP' : IsUnit P' := hP.map (RingHom.mapMatrix (mapL φ))
  have hQ' : IsUnit Q' := hQ.map (RingHom.mapMatrix (mapL φ))
  have hch : NY = kronId P' * letterTensorLaur φ A Y * kronId Q' :=
    letterTensorLaur_change φ A Y hY P Q
  have hX : IsUnit (letterTensorLaur φ A Y) :=
    isUnit_eval_of_normalized φ Y hY hP hQ hN (by rwa [← hNYr])
  have hr' : Matrix.vecMul (mapL φ ∘ ηr) Q' = Pi.single (Fin.last b) (piPow dr) := by
    funext l
    rw [← RingHom.map_vecMul, hr]
    by_cases h : l = Fin.last b
    · subst h
      simp [mapL_piPow]
    · simp [h]
  have hc' : P' *ᵥ (mapL φ ∘ ηc) = Pi.single (0 : Fin (b + 1)) (piPow dc) := by
    funext l
    rw [← RingHom.map_mulVec, hc]
    by_cases h : l = 0
    · subst h
      simp [mapL_piPow]
    · simp [h]
  have hout := output_inverse_corner hX hP' hQ' hr' hc'
  rw [← hch] at hout
  obtain ⟨hI, hred⟩ := inverse_integral hNYi hNr
  refine ⟨hX, cornerBlock (Ring.inverse NY), fun i j => hI _ _, ?_, hout⟩
  rw [← hred]
  rfl

/-- **The orders at an evaluation with invertible corner.** If `f = π^d Z` with `Z` integral of
positive size and `Z̄` invertible, then `f` has minimum entry order `d` and `in_π(f) = Z̄` is
invertible. -/
theorem orders_of_corner {S' : Type*} [DivisionRing S'] {p : ℕ} (hp : 0 < p)
    {f Z : Matrix (Fin p) (Fin p) (Laur S')} {d : ℤ} (hf : f = (piPow d : Laur S') • Z)
    (hZ : IsIntMat Z) (hZr : IsUnit (redMat Z)) : minOrd f = d ∧ IsUnit (initMat f) := by
  have e : (piPow (-d) : Laur S') • f = Z := by
    rw [hf, smul_smul, piPow_mul, neg_add_cancel, piPow_zero, one_smul]
  have hne : redMat Z ≠ 0 := by
    intro h0
    rw [h0] at hZr
    have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    exact not_isUnit_zero hZr
  have hm : minOrd f = d := minOrd_eq_of_scaled (by rw [e]; exact hZ) (by rw [e]; exact hne)
  refine ⟨hm, ?_⟩
  rw [initMat_eq hm, e]
  exact hZr

/-- **The unbounded case.** If for every `k` there are `d ≥ k` and an integral `Z` with
`f = π^d Z`, then `f = 0`. -/
theorem eq_zero_of_corners {S' : Type*} [DivisionRing S'] {p : ℕ}
    {f : Matrix (Fin p) (Fin p) (Laur S')}
    (h : ∀ k : ℤ, ∃ d : ℤ, k ≤ d ∧ ∃ Z, IsIntMat Z ∧ f = (piPow d : Laur S') • Z) : f = 0 := by
  refine eq_zero_of_scaled fun k => ?_
  obtain ⟨d, hd, Z, hZ, rfl⟩ := h (-k)
  rw [smul_smul, piPow_mul]
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact isIntL_mul (isIntL_piPow (by omega)) (hZ i j)

end

end Counting.Preserve
