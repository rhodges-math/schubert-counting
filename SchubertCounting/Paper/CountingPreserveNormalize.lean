module

public import SchubertCounting.Paper.CountingPreserveDescent
public import SchubertCounting.Paper.CountingRankOptEnlarge
public import SchubertCounting.Paper.CountingRankOptBound

/-! # Integral normalization (Lemma 7.45, (7.46), (7.47))

A pencil `A` over `𝔅((π))` with `A(𝖦)` invertible is brought, by invertible changes of basis
`P`, `Q` on the left and right, to an integral pencil whose reduction is invertible at `𝖦`.

* (7.46) `integral_block_scaling`: in coordinates adapted to a shrunk subspace `U` and to
  `W = ∑_i Ā_i U`, `P₁ A_i Q₁ = (B_i, π C_i; D_i, F_i)` for `A_i = (B_i, C_i; π D_i, F_i)`,
  `P₁ = diag(π Id_t, Id)`, `Q₁ = diag(π⁻¹ Id_r, Id)`; the integrality of the transformed
  coefficients in arbitrary coordinates is `exists_enlarge`.
* (7.47) `normalization_decrease`: the basis changes multiply the determinant order at `𝖦` by
  the number `H` of copies: `orddet((Id ⊗ P₁) A(𝖦) (Id ⊗ Q₁)) = orddet A(𝖦) + H t - H r`.
* **Lemma 7.45** `integral_normalization`: the procedure terminates since the determinant
  order at `𝖦` is a nonnegative integer (Lemma 7.25) which strictly decreases.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields CentralMultivar FixedJoin

noncomputable section

variable {K R R₀ : Type*} [Field K] [DivisionRing R] [Algebra K R] [DivisionRing R₀]
  {m a n s H : ℕ}

/-- **(7.46)** Scaling the first `t` rows by `π` and dividing the first `r` columns by `π`
turns `(B, C; π D, F)` into `(B, π C; D, F)`. -/
theorem integral_block_scaling {t t' r r' : Type*} [Fintype t] [Fintype t'] [Fintype r]
    [Fintype r'] [DecidableEq t] [DecidableEq t'] [DecidableEq r] [DecidableEq r']
    (B : Matrix t r (Laur R)) (C : Matrix t r' (Laur R)) (D : Matrix t' r (Laur R))
    (F : Matrix t' r' (Laur R)) :
    fromBlocks (diagonal fun _ => (piPow 1 : Laur R)) 0 0 1 *
      fromBlocks B C ((piPow 1 : Laur R) • D) F *
        fromBlocks (diagonal fun _ => (piPow (-1) : Laur R)) 0 0 1 =
      fromBlocks B ((piPow 1 : Laur R) • C) D F := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
    Matrix.mul_one]
  congr 1
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [piPow_comm, mul_assoc, piPow_mul]
    simp [piPow_zero]
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, piPow_comm, mul_assoc, piPow_mul]
    simp [piPow_zero]

/-- Changes of basis `P`, `Q` on the coefficients of a pencil multiply the determinant order of
a central tensor evaluation of size `h` by `h`: `orddet = h p + orddet + h q`. -/
theorem tensor_change_order {S : Type*} [DivisionRing S] (φ : R →+* S) {h : ℕ}
    (Y : Option (Fin m) → Matrix (Fin h) (Fin h) S) (hY : ∀ i p q c, Commute (Y i p q) (φ c))
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) {P Q : Matrix (Fin a) (Fin a) (Laur R)}
    {p q d : ℤ} (hP : IsOrdDet P p) (hQ : IsOrdDet Q q) (hd : IsOrdDet (letterTensorLaur φ A Y) d) :
    IsOrdDet (letterTensorLaur φ (fun i => P * A i * Q) Y) (h * p + d + h * q) := by
  rw [letterTensorLaur_change φ A Y hY P Q]
  exact (((hP.mapL (φ := φ)).kronId (h := h)).mul hd).mul ((hQ.mapL (φ := φ)).kronId (h := h))

/-- **(7.47)** `orddet((Id_H ⊗ P₁) A(𝖦) (Id_H ⊗ Q₁)) = orddet A(𝖦) + H t - H r` for
`orddet P₁ = t` and `orddet Q₁ = -r`. -/
theorem normalization_decrease (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R))
    {P₁ Q₁ : Matrix (Fin a) (Fin a) (Laur R)} {t r d : ℤ} (hP : IsOrdDet P₁ t)
    (hQ : IsOrdDet Q₁ (-r)) (hd : IsOrdDet (genEval A H) d) :
    IsOrdDet (genEval (fun i => P₁ * A i * Q₁) H) (d + H * t - H * r) := by
  have h := tensor_change_order _ (scalarCentralTuple R m H) scalarCentralTuple_comm A hP hQ hd
  rw [show d + H * t - H * r = H * t + d + H * -r by ring]
  exact h

/-- The direction (i) ⇒ (iii) of Proposition 7.40: a pencil over `𝔅` that is not generically
invertible has a shrunk subspace over `𝔅_F`. -/
theorem SquareTest.exists_loss {e₀ : R →+* R₀} {T : Fin m → Matrix (Fin n) (Fin n) K}
    (hT : SquareTest e₀ T s H) {b : ℕ} (hb : b ≤ s) (C : Option (Fin m) → Matrix (Fin b) (Fin b) R)
    (hC : ¬ IsUnit (sqGeneric C H)) :
    ∃ V : Submodule R₀ᵐᵒᵖ (Fin b → R₀),
      finrank R₀ᵐᵒᵖ (imgSum (fun i => (C i).map e₀) V) < finrank R₀ᵐᵒᵖ V := by
  have h := hT b hb C
  by_contra hn
  exact hC (h.1.mpr (h.2.mpr fun V => not_lt.mp fun hlt => hn ⟨V, hlt⟩))

/-- The reduction of `A(𝖦)` for integral `A` is the generic evaluation of the reduced pencil. -/
theorem redMat_genEval (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R))
    (hA : ∀ i, IsIntMat (A i)) :
    redMat (genEval A H) = sqGeneric (fun i => redMat (A i)) H :=
  redMat_letterTensorLaur _ A _ hA

private theorem normalize_nat (e₀ : R →+* R₀) (he : FixedDescends e₀)
    (T : Fin m → Matrix (Fin n) (Fin n) K) (hT : SquareTest e₀ T s H) (hH : 0 < H)
    (ha : a ≤ s) (d : ℕ) (C : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R))
    (hC : ∀ i, IsIntMat (C i)) (hd : IsOrdDet (genEval C H) (d : ℤ)) :
    ∃ P Q : Matrix (Fin a) (Fin a) (Laur R), IsUnit P ∧ IsUnit Q ∧
      (∀ i, IsIntMat (P * C i * Q)) ∧ IsUnit (sqGeneric (fun i => redMat (P * C i * Q)) H) := by
  induction d using Nat.strong_induction_on generalizing C with
  | ind d ih =>
    by_cases hr : IsUnit (sqGeneric (fun i => redMat (C i)) H)
    · exact ⟨1, 1, isUnit_one, isUnit_one, by simpa using hC, by simpa using hr⟩
    obtain ⟨V, hV⟩ := hT.exists_loss ha _ hr
    obtain ⟨U, hU⟩ := descent_shrunk e₀ he (fun i => redMat (C i)) V hV
    obtain ⟨Q₁, TR, P₁, hQ₁, hTR, hPT, hC'⟩ := exists_enlarge C hC U
    have hP₁ := hTR.inv hPT
    let C' : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R) := fun i => P₁ * C i * Q₁
    have hdec := normalization_decrease C hP₁ hQ₁ hd
    let d' : ℤ := (d : ℤ) + H * (finrank Rᵐᵒᵖ (imgSum (fun i => redMat (C i)) U) : ℤ) -
      H * (finrank Rᵐᵒᵖ U : ℤ)
    have hdec' : IsOrdDet (genEval C' H) d' := by
      convert hdec using 1
      simp only [d', neg_neg]
    have hnonneg := hdec'.nonneg (isIntMat_letterTensorLaur _ C' _ hC')
    have hlt : d'.toNat < d := by
      have hH' : (0 : ℤ) < H := by exact_mod_cast hH
      have hk : (finrank Rᵐᵒᵖ (imgSum (fun i => redMat (C i)) U) : ℤ) + 1 ≤
          finrank Rᵐᵒᵖ U := by exact_mod_cast hU
      have hm : (H : ℤ) * (finrank Rᵐᵒᵖ (imgSum (fun i => redMat (C i)) U) : ℤ) + H ≤
          H * (finrank Rᵐᵒᵖ U : ℤ) := by nlinarith
      omega
    have hd' : IsOrdDet (genEval C' H) (d'.toNat : ℤ) := by
      rwa [Int.toNat_of_nonneg hnonneg]
    obtain ⟨P', Q', hP', hQ', hint, hfull⟩ := ih _ hlt C' hC' hd'
    refine ⟨P' * P₁, Q₁ * Q', hP'.mul hP₁.isUnit, hQ₁.isUnit.mul hQ', ?_, ?_⟩
    · simpa only [C', Matrix.mul_assoc] using hint
    · simpa only [C', Matrix.mul_assoc] using hfull

private theorem exists_int_left_scale (C : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) :
    ∃ P : Matrix (Fin a) (Fin a) (Laur R), IsUnit P ∧ ∀ i, IsIntMat (P * C i) := by
  let f : Option (Fin m) × Fin a × Fin a → ℤ := fun x => -ordZ (C x.1 x.2.1 x.2.2)
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  refine ⟨diagonal (fun _ => piPow b), isUnit_piPow_diag b, ?_⟩
  intro l i j k hk
  rw [Matrix.diagonal_mul, coeffL_piPow_mul]
  have hbound : -ordZ (C l i j) ≤ b := hb ⟨(l, i, j), rfl⟩
  exact coeffL_lt_ordZ (by omega)

/-- **Lemma 7.45.** Let `A` be a pencil of size `a ≤ s` over `𝔅((π))` with `A(𝖦)` invertible.
Then there are invertible `P`, `Q` such that every coefficient `P A_i Q` is integral and the
reduced pencil `N̄` of `N = P A Q` has `N̄(𝖦)` invertible. -/
theorem integral_normalization (e₀ : R →+* R₀) (he : FixedDescends e₀)
    (T : Fin m → Matrix (Fin n) (Fin n) K) (hT : SquareTest e₀ T s H) (hH : 0 < H)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) (ha : a ≤ s)
    (hA : IsUnit (genEval A H)) :
    ∃ P Q : Matrix (Fin a) (Fin a) (Laur R), IsUnit P ∧ IsUnit Q ∧
      (∀ i, IsIntMat (P * A i * Q)) ∧ IsUnit (sqGeneric (fun i => redMat (P * A i * Q)) H) := by
  obtain ⟨P₀, hP₀, hint⟩ := exists_int_left_scale A
  let C := fun i => P₀ * A i
  obtain ⟨p, hp⟩ := exists_isOrdDet hP₀
  obtain ⟨d, hd⟩ := exists_isOrdDet hA
  have hC : IsOrdDet (genEval C H) (H * p + d + H * 0) := by
    have h := tensor_change_order _ (scalarCentralTuple R m H) scalarCentralTuple_comm A hp
      isIntUnit_one.isOrdDet hd
    simp only [Matrix.mul_one] at h
    exact h
  have hnonneg := hC.nonneg (isIntMat_letterTensorLaur _ C _ hint)
  obtain ⟨P', Q, hP', hQ, hInt, hFull⟩ := normalize_nat e₀ he T hT hH ha _ C hint
    (by rwa [Int.toNat_of_nonneg hnonneg])
  refine ⟨P' * P₀, Q, hP'.mul hP₀, hQ, ?_, ?_⟩
  · simpa only [C, Matrix.mul_assoc] using hInt
  · simpa only [C, Matrix.mul_assoc] using hFull

end

end Counting.Preserve
