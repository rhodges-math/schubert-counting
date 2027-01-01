module

public import SchubertCounting.Paper.CountingPreserve2Descent
public import SchubertCounting.Paper.CountingPreserveTransfer

/-! # Integral normalization at `T` (Lemma 7.45, (7.47))

A pencil `A` over `𝔅((π))` with `A(T)` invertible is brought, by invertible changes of basis
`P`, `Q` on the left and right, to an integral pencil whose reduction is invertible at `T`.

* `TupleTest e₀ T s`: the part of the conclusion of Proposition 7.40 that concerns `T` alone;
* `normalize_of_loss`: the procedure of the proof of Lemma 7.45 for any evaluation of pencils
  that multiplies determinant orders of basis changes by a positive number of copies and whose
  singular reductions come from shrunk subspaces over `𝔅`; it terminates since the determinant
  order is a nonnegative integer (Lemma 7.25) that strictly decreases. The block scaling (7.46)
  in coordinates adapted to the shrunk subspace is `exists_enlarge`;
* (7.47) `normalization_decrease_at`: the basis changes multiply the determinant order at `T` by
  the size `h_*` of `T`;
* **Lemma 7.45** `integral_normalization_at`;
* `generic_normalization`, `isUnit_tuple_of_generic`: the same procedure at `𝖦`, which gives the
  invertibility of `A(T)` from that of `A(𝖦)` for pencils over `𝔅((π))`.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields CentralMultivar FixedJoin

noncomputable section

variable {K R R₀ : Type*} [Field K] [DivisionRing R] [Algebra K R] [DivisionRing R₀]
  {m a n s H : ℕ}

/-- **The conclusion of Proposition 7.40 at the tuple `T`**: a pencil of size at most `s` over
`𝔅` in `m` variables is invertible at `T` exactly when its coefficients admit no shrunk
subspace over `𝔅_F`. -/
def TupleTest (e₀ : R →+* R₀) (T : Fin m → Matrix (Fin n) (Fin n) K) (s : ℕ) : Prop :=
  ∀ a, a ≤ s → ∀ A : Option (Fin m) → Matrix (Fin a) (Fin a) R,
    IsUnit (tensMat A (optLetter T)) ↔ ∀ U : Submodule R₀ᵐᵒᵖ (Fin a → R₀),
      finrank R₀ᵐᵒᵖ U ≤ finrank R₀ᵐᵒᵖ (imgSum (fun i => (A i).map e₀) U)

/-- The full conclusion of Proposition 7.40 contains the one at `T`. -/
theorem SquareTest.tuple {e₀ : R →+* R₀} {T : Fin m → Matrix (Fin n) (Fin n) K}
    (hT : SquareTest e₀ T s H) : TupleTest e₀ T s :=
  fun a ha A => (hT a ha A).2

/-- A pencil over `𝔅` that is singular at `T` has a shrunk subspace over `𝔅`, by
Proposition 7.40 and Lemma 7.43. -/
theorem TupleTest.exists_shrunk {e₀ : R →+* R₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : TupleTest e₀ T s) {b : ℕ} (hb : b ≤ s)
    (C : Option (Fin m) → Matrix (Fin b) (Fin b) R) (hC : ¬ IsUnit (tensMat C (optLetter T))) :
    ∃ U : Submodule Rᵐᵒᵖ (Fin b → R), finrank Rᵐᵒᵖ (imgSum C U) < finrank Rᵐᵒᵖ U := by
  have h := hT b hb C
  obtain ⟨V, hV⟩ : ∃ V : Submodule R₀ᵐᵒᵖ (Fin b → R₀),
      finrank R₀ᵐᵒᵖ (imgSum (fun i => (C i).map e₀) V) < finrank R₀ᵐᵒᵖ V := by
    by_contra hn
    exact hC (h.mpr fun V => not_lt.mp fun hlt => hn ⟨V, hlt⟩)
  exact descent_shrunk_restrict e₀ he C V hV

private theorem exists_left_integral (C : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) :
    ∃ P : Matrix (Fin a) (Fin a) (Laur R), IsUnit P ∧ ∀ i, IsIntMat (P * C i) := by
  let f : Option (Fin m) × Fin a × Fin a → ℤ := fun x => -ordZ (C x.1 x.2.1 x.2.2)
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  refine ⟨diagonal (fun _ => piPow b), isUnit_piPow_diag b, ?_⟩
  intro l i j k hk
  rw [Matrix.diagonal_mul, coeffL_piPow_mul]
  have hbound : -ordZ (C l i j) ≤ b := hb ⟨(l, i, j), rfl⟩
  exact coeffL_lt_ordZ (by omega)

/-- **The normalization procedure** of the proof of Lemma 7.45, for an evaluation `ev` of
pencils over `𝔅((π))` such that basis changes of orders `p`, `q` change the determinant order by
`k p + k q` with `k > 0`, integral pencils have integral evaluations, and a singular reduction
of the evaluation of an integral pencil gives a shrunk subspace of the reduced coefficients
over `𝔅`. -/
theorem normalize_of_loss {X ι : Type*} [DivisionRing X] [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : 0 < k) (ev : (Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) → Matrix ι ι (Laur X))
    (hchange : ∀ (C : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R))
      (P Q : Matrix (Fin a) (Fin a) (Laur R)) (p q d : ℤ), IsOrdDet P p → IsOrdDet Q q →
        IsOrdDet (ev C) d → IsOrdDet (ev fun i => P * C i * Q) (k * p + d + k * q))
    (hint : ∀ C, (∀ i, IsIntMat (C i)) → IsIntMat (ev C))
    (hloss : ∀ C, (∀ i, IsIntMat (C i)) → ¬ IsUnit (redMat (ev C)) →
      ∃ U : Submodule Rᵐᵒᵖ (Fin a → R),
        finrank Rᵐᵒᵖ (imgSum (fun i => redMat (C i)) U) < finrank Rᵐᵒᵖ U)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) (hA : IsUnit (ev A)) :
    ∃ P Q : Matrix (Fin a) (Fin a) (Laur R), IsUnit P ∧ IsUnit Q ∧
      (∀ i, IsIntMat (P * A i * Q)) ∧ IsUnit (redMat (ev fun i => P * A i * Q)) := by
  have key : ∀ (d : ℕ) (C : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)),
      (∀ i, IsIntMat (C i)) → IsOrdDet (ev C) d →
      ∃ P Q : Matrix (Fin a) (Fin a) (Laur R), IsUnit P ∧ IsUnit Q ∧
        (∀ i, IsIntMat (P * C i * Q)) ∧ IsUnit (redMat (ev fun i => P * C i * Q)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro C hC hd
      by_cases hr : IsUnit (redMat (ev C))
      · exact ⟨1, 1, isUnit_one, isUnit_one, by simpa using hC, by simpa using hr⟩
      obtain ⟨U, hU⟩ := hloss C hC hr
      obtain ⟨Q₁, TR, P₁, hQ₁, hTR, hPT, hC'⟩ := exists_enlarge C hC U
      have hP₁ := hTR.inv hPT
      set w : ℕ := finrank Rᵐᵒᵖ (imgSum (fun i => redMat (C i)) U)
      set u : ℕ := finrank Rᵐᵒᵖ U
      have hdec : IsOrdDet (ev fun i => P₁ * C i * Q₁) ((d : ℤ) + k * w - k * u) := by
        convert hchange C P₁ Q₁ _ _ _ hP₁ hQ₁ hd using 1
        ring
      have hnonneg := hdec.nonneg (hint _ hC')
      have hk' : (0 : ℤ) < k := by exact_mod_cast hk
      have hwu : (w : ℤ) + 1 ≤ u := by exact_mod_cast hU
      have hm : (k : ℤ) * w + k ≤ k * u := by nlinarith
      have hlt : ((d : ℤ) + k * w - k * u).toNat < d := by omega
      obtain ⟨P', Q', hP', hQ', hint', hfull⟩ := ih _ hlt _ hC'
        (by rwa [Int.toNat_of_nonneg hnonneg])
      refine ⟨P' * P₁, Q₁ * Q', hP'.mul hP₁.isUnit, hQ₁.isUnit.mul hQ', ?_, ?_⟩
      · simpa only [Matrix.mul_assoc] using hint'
      · simpa only [Matrix.mul_assoc] using hfull
  obtain ⟨P₀, hP₀, hint₀⟩ := exists_left_integral A
  obtain ⟨p, hp⟩ := exists_isOrdDet hP₀
  obtain ⟨d, hd⟩ := exists_isOrdDet hA
  have hC : IsOrdDet (ev fun i => P₀ * A i) (k * p + d + k * 0) := by
    have h := hchange A P₀ 1 p 0 d hp isIntUnit_one.isOrdDet hd
    simp only [Matrix.mul_one] at h
    exact h
  have hnonneg := hC.nonneg (hint _ hint₀)
  obtain ⟨P', Q, hP', hQ, hInt, hFull⟩ := key _ _ hint₀
    (by rwa [Int.toNat_of_nonneg hnonneg])
  refine ⟨P' * P₀, Q, hP'.mul hP₀, hQ, ?_, ?_⟩
  · simpa only [Matrix.mul_assoc] using hInt
  · simpa only [Matrix.mul_assoc] using hFull

/-- Basis changes of orders `p`, `q` change the determinant order at `T` by `h_* p + h_* q`. -/
theorem tensMat_change_order (T : Fin m → Matrix (Fin n) (Fin n) K)
    (C : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) {P Q : Matrix (Fin a) (Fin a) (Laur R)}
    {p q d : ℤ} (hP : IsOrdDet P p) (hQ : IsOrdDet Q q)
    (hd : IsOrdDet (tensMat C (optLetter T)) d) :
    IsOrdDet (tensMat (fun i => P * C i * Q) (optLetter T)) (n * p + d + n * q) := by
  rw [tensMat_eq_laur] at hd ⊢
  exact tensor_change_order _ _ (algebraMap_commute T) C hP hQ hd

/-- **(7.47)** `orddet((P₁ ⊗ Id) A(T) (Q₁ ⊗ Id)) = orddet A(T) + h_* t - h_* r` for
`orddet P₁ = t` and `orddet Q₁ = -r`. -/
theorem normalization_decrease_at (T : Fin m → Matrix (Fin n) (Fin n) K)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) {P₁ Q₁ : Matrix (Fin a) (Fin a) (Laur R)}
    {t r d : ℤ} (hP : IsOrdDet P₁ t) (hQ : IsOrdDet Q₁ (-r))
    (hd : IsOrdDet (tensMat A (optLetter T)) d) :
    IsOrdDet (tensMat (fun i => P₁ * A i * Q₁) (optLetter T)) (d + n * t - n * r) := by
  have h := tensMat_change_order T A hP hQ hd
  rw [show d + n * t - n * r = n * t + d + n * -r by ring]
  exact h

/-- **Lemma 7.45 (integral normalization).** Let `T` satisfy the conclusion of Proposition 7.40
at `T`, with `𝔅_F` free over `𝔅` on elements commuting with `𝔅`. Let `A` be a pencil of size
`a ≤ s` over `𝔅((π))` with `A(T)` invertible. Then there are invertible `P`, `Q` such that every
coefficient `P A_i Q` is integral and the reduced pencil `N̄` of `N = P A Q` has `N̄(T)`
invertible. -/
theorem integral_normalization_at {e₀ : R →+* R₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : TupleTest e₀ T s)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) (ha : a ≤ s)
    (hA : IsUnit (tensMat A (optLetter T))) :
    ∃ P Q : Matrix (Fin a) (Fin a) (Laur R), IsUnit P ∧ IsUnit Q ∧
      (∀ i, IsIntMat (P * A i * Q)) ∧
        IsUnit (tensMat (fun i => redMat (P * A i * Q)) (optLetter T)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    obtain ⟨P₀, hP₀, hint₀⟩ := exists_left_integral A
    exact ⟨P₀, 1, hP₀, isUnit_one, by simpa using hint₀, isUnit_of_subsingleton _⟩
  obtain ⟨P, Q, hP, hQ, hint, hred⟩ := normalize_of_loss hn
    (fun C => tensMat C (optLetter T))
    (fun C P Q p q d hP hQ hd => tensMat_change_order T C hP hQ hd)
    (fun C hC => isIntMat_tensMat hC T)
    (fun C hC hr => by
      rw [redMat_tensMat hC] at hr
      exact hT.exists_shrunk he ha _ hr) A hA
  refine ⟨P, Q, hP, hQ, hint, ?_⟩
  rwa [redMat_tensMat hint] at hred

/-- The procedure of Lemma 7.45 at `𝖦`: if `A(𝖦)` is invertible, there are invertible `P`, `Q`
with every `P A_i Q` integral and `N̄(𝖦)` invertible. -/
theorem generic_normalization {e₀ : R →+* R₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : SquareTest e₀ T s H) (hH : 0 < H)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) (ha : a ≤ s)
    (hA : IsUnit (genEval A H)) :
    ∃ P Q : Matrix (Fin a) (Fin a) (Laur R), IsUnit P ∧ IsUnit Q ∧
      (∀ i, IsIntMat (P * A i * Q)) ∧ IsUnit (sqGeneric (fun i => redMat (P * A i * Q)) H) := by
  obtain ⟨P, Q, hP, hQ, hint, hred⟩ := normalize_of_loss hH (fun C => genEval C H)
    (fun C P Q p q d hP hQ hd =>
      tensor_change_order _ (scalarCentralTuple R m H) scalarCentralTuple_comm C hP hQ hd)
    (fun C hC => isIntMat_letterTensorLaur _ C _ hC)
    (fun C hC hr => by
      rw [redMat_genEval C hC] at hr
      obtain ⟨V, hV⟩ := hT.exists_loss ha _ hr
      exact descent_shrunk_restrict e₀ he _ V hV) A hA
  refine ⟨P, Q, hP, hQ, hint, ?_⟩
  rwa [redMat_genEval _ hint] at hred

/-- **Proposition 7.40 for pencils over `𝔅((π))`**, in the direction used in §7.3: if `A(𝖦)`
is invertible, so is `A(T)`. -/
theorem isUnit_tuple_of_generic {e₀ : R →+* R₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : SquareTest e₀ T s H) (hH : 0 < H)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) (ha : a ≤ s)
    (hA : IsUnit (genEval A H)) : IsUnit (tensMat A (optLetter T)) := by
  obtain ⟨P, Q, hP, hQ, hint, hred⟩ := generic_normalization he hT hH A ha hA
  have hredT := ((hT a ha _).1).mp hred
  obtain ⟨p, hp⟩ := exists_isOrdDet hP
  obtain ⟨q, hq⟩ := exists_isOrdDet hQ
  have h0 : IsOrdDet (tensMat (fun i => P * A i * Q) (optLetter T)) 0 :=
    isOrdDet_zero_of_red (isIntMat_tensMat hint T) (by rwa [redMat_tensMat hint])
  rw [tensMat_eq_laur] at h0 ⊢
  exact (orddet_of_normalized _ _ (algebraMap_commute T) A hp hq h0).isUnit

end

end Counting.Preserve
