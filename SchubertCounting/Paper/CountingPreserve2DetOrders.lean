module

public import SchubertCounting.Paper.CountingPreserve2Normalize

/-! # Preservation of determinant orders under substitution of a tuple

Let `T` be a tuple of size `h_*` over `K` satisfying the conclusion of Proposition 7.40 at size
`h` (`SquareTest e₀ T s h`), with `𝔅_F` free over `𝔅` on elements commuting with `𝔅`. For a
pencil `A` over `𝔅((π))` with `A(𝖦)` invertible, `A(T)` is invertible, and the pencil
`N = P A Q` of Lemma 7.45 is integral with invertible reduction at `T`, hence at `𝖦`
(Proposition 7.40); reduction commutes with substitution. Hence
`orddet N(𝖦) = orddet N(T) = 0`, and the normalized order formula holds:
`orddet A(S) / (size of S) = -orddet P - orddet Q` for `S = 𝖦, T`.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields CentralMultivar FixedJoin

noncomputable section

variable {K R R₀ : Type*} [Field K] [DivisionRing R] [Algebra K R] [DivisionRing R₀]
  {m a n s H : ℕ}

/-- **Normalized orders vanish.** An integral pencil `N` with `N̄(T)` invertible has `N̄(𝖦)`
invertible, and `orddet N(𝖦) = orddet N(T) = 0`. -/
theorem normalized_orders_zero_at {e₀ : R →+* R₀} {T : Fin m → Matrix (Fin n) (Fin n) K}
    (hT : SquareTest e₀ T s H) (ha : a ≤ s)
    {N : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)} (hN : ∀ i, IsIntMat (N i))
    (hr : IsUnit (tensMat (fun i => redMat (N i)) (optLetter T))) :
    IsOrdDet (genEval N H) 0 ∧ IsOrdDet (tensMat N (optLetter T)) 0 := by
  have hG : IsUnit (sqGeneric (fun i => redMat (N i)) H) := ((hT a ha _).1).mpr hr
  refine ⟨isOrdDet_zero_of_red (isIntMat_letterTensorLaur _ N _ hN) ?_,
    isOrdDet_zero_of_red (isIntMat_tensMat hN T) ?_⟩
  · rwa [redMat_genEval N hN]
  · rwa [redMat_tensMat hN]

/-- **The normalized order formula:** for basis changes `P`, `Q` of orders `p`, `q`
with `P A Q` integral and `\overline{P A Q}(T)` invertible, `orddet A(𝖦) / h = orddet A(T) / h_*`
`= -p - q`. -/
theorem normalized_order_formula_at {e₀ : R →+* R₀} {T : Fin m → Matrix (Fin n) (Fin n) K}
    (hT : SquareTest e₀ T s H) (ha : a ≤ s) (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R))
    {P Q : Matrix (Fin a) (Fin a) (Laur R)} {p q : ℤ} (hP : IsOrdDet P p) (hQ : IsOrdDet Q q)
    (hN : ∀ i, IsIntMat (P * A i * Q))
    (hr : IsUnit (tensMat (fun i => redMat (P * A i * Q)) (optLetter T))) :
    IsOrdDet (genEval A H) (H * (-p - q)) ∧ IsOrdDet (tensMat A (optLetter T)) (n * (-p - q)) := by
  obtain ⟨hG, hTT⟩ := normalized_orders_zero_at hT ha hN hr
  refine ⟨orddet_of_normalized _ _ scalarCentralTuple_comm A hP hQ hG, ?_⟩
  rw [tensMat_eq_laur] at hTT ⊢
  exact orddet_of_normalized _ _ (algebraMap_commute T) A hP hQ hTT

/-- **Preservation of determinant orders.** Let `T` be a tuple of size
`h_*` over `K` satisfying the conclusion of Proposition 7.40 at size `h > 0`, with `𝔅_F` free over
`𝔅` on elements commuting with `𝔅`. Let `A` be a pencil of size `a ≤ s` over `𝔅((π))` in `m`
variables with `A(𝖦)` invertible. Then `A(T)` is invertible and
`orddet A(𝖦) / h = orddet A(T) / h_*` is an integer `q`. -/
theorem preservation_detOrders_at {e₀ : R →+* R₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : SquareTest e₀ T s H) (hH : 0 < H)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) (ha : a ≤ s)
    (hA : IsUnit (genEval A H)) :
    IsUnit (tensMat A (optLetter T)) ∧
      ∃ q : ℤ, IsOrdDet (genEval A H) (H * q) ∧ IsOrdDet (tensMat A (optLetter T)) (n * q) := by
  have hAT := isUnit_tuple_of_generic he hT hH A ha hA
  obtain ⟨P, Q, hP, hQ, hN, hr⟩ := integral_normalization_at he hT.tuple A ha hAT
  obtain ⟨p, hp⟩ := exists_isOrdDet hP
  obtain ⟨q, hq⟩ := exists_isOrdDet hQ
  exact ⟨hAT, -p - q, normalized_order_formula_at hT ha A hp hq hN hr⟩

end

end Counting.Preserve
