module

public import SchubertCounting.Paper.CountingPreserveNormalize

/-! # Preservation of determinant orders at the generic tuple, a tuple and its constant joins

For a pencil `A` over `𝔅((π))` with `A(𝖦)` invertible, the normalized pencil `N = P A Q` of
Lemma 7.45 is integral with invertible reduction at `𝖦`, at `T` (Proposition 7.40) and at every
constant join (block triangularity of the join); reduction commutes with substitution of matrices
over `K`. Hence `orddet N(𝖦) = orddet N(T) = orddet N(T(B)) = 0`, and
`orddet A(S) / (size of S) = -orddet P - orddet Q` at each of the three evaluations.

The evaluations at tuples over `K` are expressed as `letterTensorLaur` with the identity
coefficient map (`tensMat_eq_laur`), so the basis change formula applies uniformly.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields CentralMultivar FixedJoin

noncomputable section

variable {K R R₀ : Type*} [Field K] [DivisionRing R] [Algebra K R] [DivisionRing R₀]
  {m a n p s H : ℕ}

private theorem mapL_id_apply (x : Laur R) : mapL (RingHom.id R) x = x :=
  laur_ext fun j => coeffL_mapL (φ := RingHom.id R) x j

/-- **The evaluation at a tuple over `K`:** `A(S)` is the central tensor evaluation with the
identity coefficient map. -/
theorem tensMat_eq_laur (C : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R))
    (Y : Fin m → Matrix (Fin p) (Fin p) K) :
    tensMat C (optLetter Y) =
      letterTensorLaur (RingHom.id R) C fun j => (optLetter Y j).map (algebraMap K R) := by
  refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_
  simp only [letterTensorLaur, divisionPencilTensor, Matrix.map_apply, tensMat, mapL_id_apply]
  rfl

/-- Entries of matrices over `K` are central. -/
theorem algebraMap_commute (Y : Fin m → Matrix (Fin p) (Fin p) K) :
    ∀ j x y (c : R), Commute (((optLetter Y j).map (algebraMap K R)) x y) (RingHom.id R c) :=
  fun _ _ _ c => Algebra.commutes _ c

/-- Integral coefficients give an integral evaluation at a tuple over `K`. -/
theorem isIntMat_tensMat {C : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)}
    (hC : ∀ i, IsIntMat (C i)) (Y : Fin m → Matrix (Fin p) (Fin p) K) :
    IsIntMat (tensMat C (optLetter Y)) := by
  rw [tensMat_eq_laur]
  exact isIntMat_letterTensorLaur _ C _ hC

/-- Reduction commutes with substitution of matrices over `K`: `\overline{N(S)} = N̄(S)`. -/
theorem redMat_tensMat {C : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)}
    (hC : ∀ i, IsIntMat (C i)) (Y : Fin m → Matrix (Fin p) (Fin p) K) :
    redMat (tensMat C (optLetter Y)) = tensMat (fun i => redMat (C i)) (optLetter Y) := by
  rw [tensMat_eq_laur, redMat_letterTensorLaur _ C _ hC]
  rfl

/-- If `P A Q` has determinant order zero at a central tuple of size `k`, then `A` has
determinant order `k (-orddet P - orddet Q)` there. -/
theorem orddet_of_normalized {S : Type*} [DivisionRing S] (φ : R →+* S) {k : ℕ}
    (Y : Option (Fin m) → Matrix (Fin k) (Fin k) S) (hY : ∀ i x y c, Commute (Y i x y) (φ c))
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) {P Q : Matrix (Fin a) (Fin a) (Laur R)}
    {p q : ℤ} (hP : IsOrdDet P p) (hQ : IsOrdDet Q q)
    (h0 : IsOrdDet (letterTensorLaur φ (fun i => P * A i * Q) Y) 0) :
    IsOrdDet (letterTensorLaur φ A Y) (k * (-p - q)) := by
  have hu := h0.isUnit
  rw [letterTensorLaur_change φ A Y hY P Q] at hu
  have hX := isUnit_of_mul_mul ((hP.mapL (φ := φ)).kronId (h := k)).isUnit
    ((hQ.mapL (φ := φ)).kronId (h := k)).isUnit hu
  obtain ⟨d, hd⟩ := exists_isOrdDet hX
  have h := isOrdDet_unique (tensor_change_order φ Y hY A hP hQ hd) h0
  have hd' : d = k * (-p - q) := by linarith
  rwa [hd'] at hd

/-- An integral square with invertible reduction has determinant order zero (Lemma 7.25). -/
theorem isOrdDet_zero_of_red {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (Laur R)}
    (hM : IsIntMat M) (hr : IsUnit (redMat M)) : IsOrdDet M 0 :=
  (isIntUnit_of_isUnit_redMat hM hr).isOrdDet

/-- The normalized pencil of Lemma 7.45 is integral with invertible reduction at `𝖦`, at `T`
and at every constant join, so its determinant order is `0` at each of them. -/
theorem normalized_orders_zero (e₀ : R →+* R₀) (T : Fin m → Matrix (Fin n) (Fin n) K)
    (hT : SquareTest e₀ T s H) (ha : a ≤ s) {N : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)}
    (hN : ∀ i, IsIntMat (N i)) (hr : IsUnit (sqGeneric (fun i => redMat (N i)) H)) :
    IsOrdDet (genEval N H) 0 ∧ IsOrdDet (tensMat N (optLetter T)) 0 ∧
      ∀ B, IsOrdDet (tensMat N (optLetter (constJoin T B))) 0 := by
  have hT' : IsUnit (tensMat (fun i => redMat (N i)) (optLetter T)) := ((hT a ha _).1).mp hr
  refine ⟨isOrdDet_zero_of_red (isIntMat_letterTensorLaur _ N _ hN) ?_,
    isOrdDet_zero_of_red (isIntMat_tensMat hN T) ?_, fun B =>
      isOrdDet_zero_of_red (isIntMat_tensMat hN _) ?_⟩
  · rwa [redMat_genEval N hN]
  · rwa [redMat_tensMat hN]
  · rw [redMat_tensMat hN]
    exact join_isUnit hT' B

end

end Counting.Preserve
