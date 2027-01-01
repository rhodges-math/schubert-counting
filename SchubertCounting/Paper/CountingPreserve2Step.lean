module

public import SchubertCounting.Paper.CountingPreserve2Shrink

/-! # The maximality step in the proof of Proposition 7.48

Let `P`, `Q` be basis changes of (7.49) for `A` with `d_r`, `d_c`, and let `L` be the pencil
obtained from `N̄ = \overline{P A Q}` by deleting the first row and the last column. If `L(T)`
is singular, Lemma 7.43 gives a shrunk subspace `𝒰` of `L`, (7.51) gives
`dim 𝒰 = 1 + dim ∑_i L_i 𝒰`, and the scaling (7.46) in bases adapted to `𝒰 ⊕ 0` and
`𝔅 ⊕ ∑_i L_i 𝒰` gives basis changes of (7.49) with `d_c` replaced by `d_c + 1`
(`outBasis_succ`).
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields FixedJoin

noncomputable section

variable {K R R₀ : Type*} [Field K] [DivisionRing R] [Algebra K R] [DivisionRing R₀]
  {m n b s : ℕ}


/-- **The maximality step.** If `P`, `Q` are basis changes of (7.49) for `A` with `d_r`, `d_c`
and the deleted pencil `L` of `\overline{P A Q}` is singular at `T`, then there are basis
changes of (7.49) for `A` with `d_r` and `d_c + 1`. -/
theorem outBasis_succ {e₀ : R →+* R₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : TupleTest e₀ T s) (hn : 0 < n)
    {A : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur R)} (hb : b ≤ s)
    {ηr ηc : Fin (b + 1) → Laur R} {P Q : Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur R)}
    {dr dc : ℤ} (hB : IsOutBasis T A ηr ηc P Q dr dc)
    (hL : ¬ IsUnit (tensMat (delPencil fun i => redMat (P * A i * Q)) (optLetter T))) :
    ∃ P' Q', IsOutBasis T A ηr ηc P' Q' dr (dc + 1) := by
  classical
  obtain ⟨hP, hQ, hN, hNr, hrow, hcol⟩ := hB
  set N := fun i => P * A i * Q with hNdef
  set C : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) R := fun i => redMat (N i)
  obtain ⟨U, hU⟩ := hT.exists_shrunk he hb (delPencil C) hL
  have hdim := output_equal_dimensions hn hNr U hU
  set W := imgSum (delPencil C) U
  obtain ⟨T₁, Ti, J, hT1, hT2, hJ, hlast, hrowT, hTJ⟩ := adapted_last U
  obtain ⟨T', Ti', J', h2', h1', hJ', h0, hcolT, hW'⟩ := adapted_first W
  have hLW : ∀ i, ∀ x ∈ U.map (mulVecRight extLast),
      redMat (N i) *ᵥ x ∈ W.comap (mulVecRight dropFirst) := by
    rintro i _ ⟨x, hx, rfl⟩
    change dropFirst *ᵥ (redMat (N i) *ᵥ (extLast *ᵥ x)) ∈ W
    rw [dropFirst_mul_ext]
    exact mulVec_mem_imgSum (delPencil C) i hx
  have hint := fun i => enlarge_of_adapted N hN hLW hTJ (fun x hx => hW' x hx) h2' i
  set X := dropDiag J' 1 * rankLiftMat Ti'
  set Y := rankLiftMat T₁ * dropDiag J (-1)
  have eN : ∀ i, X * P * A i * (Q * Y) = X * N i * Y := by
    intro i
    simp only [X, Y, N, Matrix.mul_assoc]
  have hX : IsOrdDet X (J'.card + 0) :=
    (isOrdDet_dropDiag_one J').mul (isIntUnit_liftMat h2' h1').isOrdDet
  have hY : IsOrdDet Y (0 + -J.card) :=
    (isIntUnit_liftMat hT1 hT2).isOrdDet.mul (isOrdDet_dropDiag J)
  have hcard : J'.card = J.card := by omega
  have hint' : ∀ i, IsIntMat (X * N i * Y) := fun i => by
    simpa only [X, Y, Matrix.mul_assoc] using hint i
  refine ⟨X * P, Q * Y, hX.isUnit.mul hP, hQ.mul hY.isUnit, fun i => by rw [eN]; exact hint' i,
    ?_, ?_, ?_⟩
  · have hd : IsOrdDet (tensMat N (optLetter T)) 0 :=
      isOrdDet_zero_of_red (isIntMat_tensMat hN T) (by rwa [redMat_tensMat hN])
    have h := tensMat_change_order T N hX hY hd
    rw [show (n : ℤ) * (J'.card + 0) + 0 + n * (0 + -J.card) = 0 by rw [hcard]; ring] at h
    have hu := (isOrdDet_zero_iff (isIntMat_tensMat hint' T)).mp h
    have hr := hu.isUnit_redMat
    rw [redMat_tensMat hint'] at hr
    simp only [eN]
    exact hr
  · rw [← Matrix.vecMul_vecMul, hrow]
    funext l
    simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Y, dropDiag, Matrix.mul_diagonal,
      rankLiftMat, Matrix.map_apply, hrowT]
    by_cases hl : l = Fin.last b
    · subst hl
      simp [hlast, piPow_zero]
    · simp [hl]
  · rw [← Matrix.mulVec_mulVec, hcol]
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, X, dropDiag, Matrix.diagonal_mul,
      rankLiftMat, Matrix.map_apply, hcolT]
    by_cases hi : i = 0
    · subst hi
      simp [h0, piPow_mul, add_comm]
    · simp [hi]

end

end Counting.Preserve
