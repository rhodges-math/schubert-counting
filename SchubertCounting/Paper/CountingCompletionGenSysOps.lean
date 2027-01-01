module

public import SchubertCounting.Paper.CountingCompletionGenSys

/-!
# Products, inverses and constant factors of realized matrices

* `IsRealized.mul`: successive applications use separate unknowns for the intermediate outputs:
  for `Y X` the unknowns are those of `X`, the intermediate output `y = Out₁ u` and those of `Y`,
  with the square `[[S₁, 0, 0], [-Out₁, 1, 0], [0, -In₂, S₂]]`;
* `IsRealized.inv`: `X⁻¹` by the bordered square `[[S, -In], [Out, 0]]` (solve `X z = y`, as when
  solving with `H(Y)`);
* `IsRealized.const`: constant matrices on both sides (insertion in a slice, projection to a
  slice, the scalar linear combinations of `H(Y)`);
* `IsRealized.kron`: `X ⊗ I_h` (`h` copies of the system).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {K : Type*} [Field K] {r : ℕ} {a : Fin r → ℤ} {M : ℕ}

/-- **Products** with separate unknowns for the intermediate output. -/
theorem IsRealized.mul {N₁ N₂ : ℕ} {m p n : Type} [Fintype p] [DecidableEq p]
    {X : Matrix p n (Laur (SkewD K r))} {Y : Matrix m p (Laur (SkewD K r))}
    (hX : IsRealized a M N₁ X) (hY : IsRealized a M N₂ Y) :
    IsRealized a M (N₁ + Fintype.card p + N₂) (Y * X) := by
  obtain ⟨σ₁, _, _, S₁, I₁, O₁, Si₁, hc₁, hS₁, hI₁, hO₁, h₁, h₁', rfl⟩ := hX
  obtain ⟨σ₂, _, _, S₂, I₂, O₂, Si₂, hc₂, hS₂, hI₂, hO₂, h₂, h₂', rfl⟩ := hY
  have hT := fromBlocks_lower_inv (-(I₂.map (AffData.evL a)))
    (Matrix.one_mul (1 : Matrix p p (Laur (SkewD K r))))
    (Matrix.one_mul (1 : Matrix p p (Laur (SkewD K r)))) h₂ h₂'
  have hO := fromBlocks_lower_inv
    (Matrix.fromRows (-(O₁.map (AffData.evL a))) (0 : Matrix σ₂ σ₁ (Laur (SkewD K r)))) h₁ h₁'
    hT.1 hT.2
  have hSm : (Matrix.fromBlocks S₁ 0 (Matrix.fromRows (-O₁) 0)
      (Matrix.fromBlocks (oneD p) 0 (-I₂) S₂)).map (AffData.evL a) =
      Matrix.fromBlocks (S₁.map (AffData.evL a)) 0
        (Matrix.fromRows (-(O₁.map (AffData.evL a))) 0)
        (Matrix.fromBlocks 1 0 (-(I₂.map (AffData.evL a))) (S₂.map (AffData.evL a))) := by
    simp only [fromBlocks_map, fromRows_map, map_evL_zero, map_evL_neg, map_oneD]
  refine ⟨σ₁ ⊕ (p ⊕ σ₂), inferInstance, inferInstance,
    Matrix.fromBlocks S₁ 0 (Matrix.fromRows (-O₁) 0) (Matrix.fromBlocks (oneD p) 0 (-I₂) S₂),
    Matrix.fromRows I₁ 0, Matrix.fromCols 0 (Matrix.fromCols 0 O₂),
    Matrix.fromBlocks Si₁ 0 (-(Matrix.fromBlocks 1 0
        (-(Si₂ * -(I₂.map (AffData.evL a)) * (1 : Matrix p p (Laur (SkewD K r))))) Si₂ *
      Matrix.fromRows (-(O₁.map (AffData.evL a))) 0 * Si₁))
      (Matrix.fromBlocks 1 0
        (-(Si₂ * -(I₂.map (AffData.evL a)) * (1 : Matrix p p (Laur (SkewD K r))))) Si₂), ?_,
    hS₁.fromBlocks bddM_zero (hO₁.neg.fromRows bddM_zero)
      (bddM_oneD.fromBlocks bddM_zero hI₂.neg hS₂),
    hI₁.fromRows bddM_zero, bddM_zero.fromCols (bddM_zero.fromCols hO₂),
    by rw [hSm]; exact hO.1, by rw [hSm]; exact hO.2, ?_⟩
  · simp only [Fintype.card_sum]
    omega
  · simp only [fromCols_map, fromRows_map, map_evL_zero, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, ← Matrix.mul_assoc, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_one]

/-- **Inverses**: `X⁻¹` is the output of the bordered square `[[S, -In], [Out, 0]]` with input
`(0, y)` and output `z`. -/
theorem IsRealized.inv {N : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {X Xi : Matrix n n (Laur (SkewD K r))} (hX : IsRealized a M N X) (h1 : X * Xi = 1)
    (h2 : Xi * X = 1) : IsRealized a M (N + Fintype.card n) Xi := by
  obtain ⟨σ, _, _, S, In, Out, Si, hc, hS, hI, hO, hS1, hS2, rfl⟩ := hX
  set Se := S.map (AffData.evL a)
  set Ie := In.map (AffData.evL a)
  set Oe := Out.map (AffData.evL a)
  have h2' : Xi * Oe * Si * Ie = 1 := by simpa only [Matrix.mul_assoc] using h2
  have L2 : ∀ {l : Type} (W : Matrix l σ (Laur (SkewD K r))), W * Si * Se = W := fun W => by
    rw [Matrix.mul_assoc, hS2, Matrix.mul_one]
  have L4 : ∀ {l : Type} (W : Matrix l n (Laur (SkewD K r))), W * Xi * Oe * Si * Ie = W :=
    fun W => by simp only [Matrix.mul_assoc] at h2' ⊢; rw [h2', Matrix.mul_one]
  have hQ : (Matrix.fromBlocks S (-In) Out 0).map (AffData.evL a) =
      Matrix.fromBlocks Se (-Ie) Oe 0 := by
    simp only [fromBlocks_map, map_evL_neg, map_evL_zero, Se, Ie, Oe]
  refine ⟨σ ⊕ n, inferInstance, inferInstance, Matrix.fromBlocks S (-In) Out 0,
    Matrix.fromRows 0 (oneD n), Matrix.fromCols 0 (oneD n),
    Matrix.fromBlocks (Si - Si * Ie * Xi * Oe * Si) (Si * Ie * Xi) (-(Xi * Oe * Si)) Xi, ?_,
    hS.fromBlocks hI.neg hO bddM_zero, bddM_zero.fromRows bddM_oneD,
    bddM_zero.fromCols bddM_oneD, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum]
    omega
  · rw [hQ, fromBlocks_multiply]
    simp only [Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.zero_mul,
      add_zero, ← Matrix.mul_assoc, hS1, h1, Matrix.one_mul, sub_add_cancel, add_neg_cancel,
      sub_self, neg_zero, fromBlocks_one]
  · rw [hQ, fromBlocks_multiply]
    simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_zero,
      add_zero, hS2, h2', L2, L4, sub_add_cancel, sub_self, neg_add_cancel, neg_zero,
      fromBlocks_one]
  · simp only [fromCols_map, fromRows_map, map_evL_zero, map_oneD, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.mul_zero,
      Matrix.mul_one]

/-- **Constant factors** on both sides. -/
theorem IsRealized.const {N : ℕ} {m n m' n' : Type} [Fintype m] [Fintype n]
    {X : Matrix m n (Laur (SkewD K r))} (hX : IsRealized a M N X) (A : Matrix m' m K)
    (B : Matrix n n' K) : IsRealized a M N (A.map (constL K r) * X * B.map (constL K r)) := by
  obtain ⟨σ, _, _, S, In, Out, Si, hc, hS, hI, hO, h1, h2, rfl⟩ := hX
  refine ⟨σ, inferInstance, inferInstance, S, Matrix.of fun x j => ∑ q, B q j • In x q,
    Matrix.of fun i x => ∑ q, A i q • Out q x, Si, hc, hS,
    fun x j => AffData.bdd_sum _ fun q _ => (hI x q).smul _,
    fun i x => AffData.bdd_sum _ fun q _ => (hO q x).smul _, h1, h2, ?_⟩
  have eO : (Matrix.of fun i x => ∑ q, A i q • Out q x).map (AffData.evL a) =
      A.map (constL K r) * Out.map (AffData.evL a) := by
    refine Matrix.ext fun i x => ?_
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, AffData.evL, AffData.ev_sum,
      AffData.ev_smul]
  have eI : (Matrix.of fun x j => ∑ q, B q j • In x q).map (AffData.evL a) =
      In.map (AffData.evL a) * B.map (constL K r) := by
    refine Matrix.ext fun x j => ?_
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, AffData.evL, AffData.ev_sum,
      AffData.ev_smul]
    exact Finset.sum_congr rfl fun q _ => constL_comm (K := K) (r := r) _ _
  rw [eO, eI]
  simp only [Matrix.mul_assoc]

/-- **`X ⊗ I_h`**: `h` copies of the system. -/
theorem IsRealized.kron {N : ℕ} {m n : Type} (h : ℕ) {X : Matrix m n (Laur (SkewD K r))}
    (hX : IsRealized a M N X) : IsRealized a M (N * h) (kronI h X) := by
  obtain ⟨σ, _, _, S, In, Out, Si, hc, hS, hI, hO, h1, h2, rfl⟩ := hX
  have hb : ∀ {m n : Type} {A : Matrix m n (AffData K r)}, BddM M A → BddM M (kronI h A) :=
    fun hA p q => by
      unfold kronI
      split_ifs
      exacts [hA _ _, AffData.bdd_zero]
  refine ⟨σ × Fin h, inferInstance, inferInstance, kronI h S, kronI h In, kronI h Out,
    kronI h Si, ?_, hb hS, hb hI, hb hO, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right h hc
  · rw [kronI_map _ _ (evL_zero a), kronI_mul, h1, kronI_one]
  · rw [kronI_map _ _ (evL_zero a), kronI_mul, h2, kronI_one]
  · rw [kronI_map _ _ (evL_zero a), kronI_map _ _ (evL_zero a), kronI_mul, kronI_mul]

end Counting
