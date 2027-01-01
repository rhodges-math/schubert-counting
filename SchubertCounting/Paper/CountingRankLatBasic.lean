module

public import SchubertCounting.Paper.CountingRankOrdProd
public import SchubertCounting.Paper.CountingRankStatementsB

/-!
# Extension of constants, repeated bases and reductions

* For a homomorphism `φ : D →+* D'` of division rings (here the extension of constants
  `𝔻 → 𝔻_K`), `mapL φ : D((π)) →+* D'((π))` acts on coefficients; it preserves integrality,
  reductions, powers of `π`, units over `𝒪` and determinant orders (`IsOrdDet.mapL`).
* `kronId G = G ⊗ I_h` (a repeated basis): multiplicative, and `orddet(G ⊗ I_h) = h orddet G`
  (`IsOrdDet.kronId`).
* `redMat M`: the reduction of an integral matrix, multiplicative (`redMat_mul`); **an integral
  square with invertible reduction is a unit over `𝒪`** (`isIntUnit_of_isUnit_redMat`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Map

variable {D D' : Type*} [DivisionRing D] [DivisionRing D'] (φ : D →+* D')

/-- The coefficientwise map `D((π)) → D'((π))`. -/
noncomputable def mapL : Laur D →+* Laur D' := MNSeries.mapCoeffHom φ

variable {φ}

/-- The coefficients of `mapL φ x` are the images of those of `x`. -/
theorem coeffL_mapL (x : Laur D) (a : ℤ) : coeffL (mapL φ x) a = φ (coeffL x a) := rfl

/-- `mapL` preserves integrality. -/
theorem isIntL_mapL {x : Laur D} (hx : IsIntL x) : IsIntL (mapL φ x) := fun j hj => by
  rw [coeffL_mapL, hx j hj, map_zero]

/-- `mapL` commutes with reduction. -/
theorem redL_mapL (x : Laur D) : redL (mapL φ x) = φ (redL x) := rfl

/-- `mapL` fixes the powers of `π`. -/
theorem mapL_piPow (j : ℤ) : mapL φ (piPow j) = piPow j :=
  laur_ext fun a => by rw [coeffL_mapL, coeffL_piPow, coeffL_piPow]; split_ifs <;> simp

/-- `mapL` on constants is `φ`. -/
theorem mapL_C (c : D) : mapL φ (MNSeries.C c) = MNSeries.C (φ c) :=
  laur_ext fun a => by rw [coeffL_mapL, coeffL_C, coeffL_C]; split_ifs <;> simp

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- `mapL` preserves integral matrices. -/
theorem isIntMat_map {M : Matrix n n (Laur D)} (hM : IsIntMat M) : IsIntMat (M.map (mapL φ)) :=
  fun i j => isIntL_mapL (hM i j)

/-- `mapL` preserves units over `𝒪`. -/
theorem IsIntUnit.map {P : Matrix n n (Laur D)} (hP : IsIntUnit P) :
    IsIntUnit (P.map (mapL φ)) := by
  obtain ⟨hPi, P', hP', h1, h2⟩ := hP
  refine ⟨isIntMat_map hPi, P'.map (mapL φ), isIntMat_map hP', ?_, ?_⟩
  · rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Determinant orders are preserved on extending constants.** -/
theorem IsOrdDet.mapL {M : Matrix n n (Laur D)} {d : ℤ} (h : IsOrdDet M d) :
    IsOrdDet (M.map (Counting.mapL φ)) d := by
  obtain ⟨P, Q, μ, hP, hQ, rfl, rfl⟩ := h
  refine ⟨_, _, μ, hP.map (φ := φ), hQ.map (φ := φ), ?_, rfl⟩
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _)]
  simp only [mapL_piPow]

end Map

section Kron

variable {α : Type*} {n h : ℕ}

/-- Entries of the repeated matrix `G ⊗ I_h`. -/
theorem kronId_apply [Zero α] (G : Matrix (Fin n) (Fin n) α) (p q : Fin n × Fin h) :
    (kronId G : Matrix (Fin n × Fin h) (Fin n × Fin h) α) p q =
      if p.2 = q.2 then G p.1 q.1 else 0 := rfl

/-- `(AB) ⊗ I_h = (A ⊗ I_h)(B ⊗ I_h)`. -/
theorem kronId_mul [Ring α] (A B : Matrix (Fin n) (Fin n) α) :
    (kronId (A * B) : Matrix (Fin n × Fin h) (Fin n × Fin h) α) = kronId A * kronId B := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single p.2]
  · by_cases h1 : p.2 = q.2
    · simp [kronId_apply, h1, Matrix.mul_apply]
    · simp [kronId_apply, h1]
  · intro c _ hc
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [kronId_apply, Ne.symm hc]
  · simp

/-- `I ⊗ I_h = I`. -/
theorem kronId_one [Ring α] :
    (kronId (1 : Matrix (Fin n) (Fin n) α) : Matrix (Fin n × Fin h) (Fin n × Fin h) α) = 1 := by
  refine Matrix.ext fun p q => ?_
  rw [kronId_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : p.2 = q.2 <;> by_cases h2 : p.1 = q.1 <;> simp [h1, h2, Prod.ext_iff]

/-- A repeated diagonal matrix is diagonal. -/
theorem kronId_diagonal [Zero α] (d : Fin n → α) :
    (kronId (diagonal d) : Matrix (Fin n × Fin h) (Fin n × Fin h) α) =
      diagonal fun p => d p.1 := by
  refine Matrix.ext fun p q => ?_
  rw [kronId_apply, diagonal_apply, diagonal_apply]
  by_cases h1 : p.2 = q.2 <;> by_cases h2 : p.1 = q.1 <;> simp [h1, h2, Prod.ext_iff]

variable {D : Type*} [DivisionRing D]

/-- Repeating a unit over `𝒪` gives a unit over `𝒪`. -/
theorem IsIntUnit.kronId {P : Matrix (Fin n) (Fin n) (Laur D)} (hP : IsIntUnit P) :
    IsIntUnit (kronId P : Matrix (Fin n × Fin h) (Fin n × Fin h) (Laur D)) := by
  obtain ⟨hPi, P', hP', h1, h2⟩ := hP
  have hint : ∀ {X : Matrix (Fin n) (Fin n) (Laur D)}, IsIntMat X →
      IsIntMat (Counting.kronId X : Matrix (Fin n × Fin h) (Fin n × Fin h) (Laur D)) :=
    fun hX p q => by
      rw [kronId_apply]; split_ifs
      · exact hX _ _
      · exact isIntL_zero
  exact ⟨hint hPi, Counting.kronId P', hint hP', by rw [← kronId_mul, h1, kronId_one],
    by rw [← kronId_mul, h2, kronId_one]⟩

/-- **`orddet(G ⊗ I_h) = h orddet G`.** -/
theorem IsOrdDet.kronId {G : Matrix (Fin n) (Fin n) (Laur D)} {d : ℤ} (hG : IsOrdDet G d) :
    IsOrdDet (Counting.kronId G : Matrix (Fin n × Fin h) (Fin n × Fin h) (Laur D)) (h * d) := by
  obtain ⟨P, Q, μ, hP, hQ, rfl, rfl⟩ := hG
  refine ⟨_, _, fun p => μ p.1, hP.kronId, hQ.kronId, ?_, ?_⟩
  · rw [kronId_mul, kronId_mul, kronId_diagonal]
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]

end Kron

section Red

variable {D : Type*} [DivisionRing D] {n : Type*} [Fintype n] [DecidableEq n]

/-- The reduction of a matrix over `D((π))`: the constant coefficients. -/
def redMat {m l : Type*} (M : Matrix m l (Laur D)) : Matrix m l D := M.map redL

/-- Reduction is additive over finite sums. -/
theorem redL_sum {ι : Type*} (s : Finset ι) (f : ι → Laur D) :
    redL (∑ i ∈ s, f i) = ∑ i ∈ s, redL (f i) := coeffL_sum s f 0

omit [DecidableEq n] in
/-- **Reduction is multiplicative** on integral matrices. -/
theorem redMat_mul {m l : Type*} {A : Matrix m n (Laur D)} {B : Matrix n l (Laur D)}
    (hA : IsIntMat A) (hB : IsIntMat B) : redMat (A * B) = redMat A * redMat B := by
  refine Matrix.ext fun i j => ?_
  simp only [redMat, Matrix.map_apply, Matrix.mul_apply, redL_sum]
  exact Finset.sum_congr rfl fun k _ => redL_mul (hA i k) (hB k j)

omit [Fintype n] in
/-- The reduction of the identity is the identity. -/
theorem redMat_one : redMat (1 : Matrix n n (Laur D)) = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [redMat, Matrix.map_apply, Matrix.one_apply]
  split_ifs
  · exact redL_one
  · rfl

/-- A unit over `𝒪` has invertible reduction. -/
theorem IsIntUnit.isUnit_redMat {P : Matrix n n (Laur D)} (hP : IsIntUnit P) :
    IsUnit (redMat P) := by
  obtain ⟨hPi, P', hP', h1, h2⟩ := hP
  exact ⟨⟨redMat P, redMat P', by rw [← redMat_mul hPi hP', h1, redMat_one],
    by rw [← redMat_mul hP' hPi, h2, redMat_one]⟩, rfl⟩

omit [DecidableEq n] in
/-- A nonzero column has a multiple by a power of `π` that is integral with nonzero reduction. -/
theorem exists_normalize {v : n → Laur D} (hv : v ≠ 0) :
    ∃ j : ℤ, (∀ i, IsIntL (piPow j * v i)) ∧ ∃ i, redL (piPow j * v i) ≠ 0 := by
  classical
  have hne : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hv (funext fun i => not_not.mp (h (Finset.mem_univ i)))
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ (fun i => ordZ (v i)) hne
  have h0 : v i0 ≠ 0 := (Finset.mem_filter.mp hi0).2
  refine ⟨-ordZ (v i0), fun i a ha => ?_, i0, ?_⟩
  · rw [coeffL_piPow_mul]
    by_cases hi : v i = 0
    · rw [hi]; rfl
    · exact coeffL_lt_ordZ (by
        have := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩); omega)
  · rw [redL, coeffL_piPow_mul, zero_sub, neg_neg]
    exact coeffL_ordZ h0

/-- **An integral square with invertible reduction is a unit over `𝒪`.** -/
theorem isIntUnit_of_isUnit_redMat {M : Matrix n n (Laur D)} (hM : IsIntMat M)
    (hr : IsUnit (redMat M)) : IsIntUnit M := by
  have hMu : IsUnit M := by
    rw [isUnit_iff_mulVec_eq_zero]
    intro v hv
    by_contra hv0
    obtain ⟨j, hint, i, hi⟩ := exists_normalize hv0
    have hz : M *ᵥ (fun i => piPow j * v i) = 0 := by
      funext p
      have := congrFun hv p
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
      calc ∑ k, M p k * (piPow j * v k) = piPow j * ∑ k, M p k * v k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← mul_assoc, ← piPow_comm j (M p k), mul_assoc]
        _ = 0 := by rw [this, mul_zero]
    have hred : redMat M *ᵥ (fun i => redL (piPow j * v i)) = 0 := by
      funext p
      have := congrFun hz p
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
      calc ∑ k, redMat M p k * redL (piPow j * v k) =
            redL (∑ k, M p k * (piPow j * v k)) := by
            rw [redL_sum]
            exact Finset.sum_congr rfl fun k _ => (redL_mul (hM p k) (hint k)).symm
        _ = 0 := by rw [this]; rfl
    exact hi (congrFun ((isUnit_iff_mulVec_eq_zero _).mp hr _ hred) i)
  obtain ⟨d, hd⟩ := exists_isOrdDet hMu
  obtain ⟨P, Q, μ, hP, hQ, hMe, hsum⟩ := hd.exists_nat hM
  obtain ⟨hPm, Pinv, hPi, hPr, hPl⟩ := hP
  obtain ⟨hQm, Qi, hQi, hQr, hQl⟩ := hQ
  have e1 : Pinv * M * Qi = diagonal fun i => piPow (μ i) := by
    rw [hMe]
    simp only [← Matrix.mul_assoc, hPl, Matrix.one_mul]
    rw [Matrix.mul_assoc, hQr, Matrix.mul_one]
  have hΔ : IsUnit (redMat (diagonal fun i => (piPow (μ i) : Laur D))) := by
    rw [← e1, redMat_mul (isIntMat_mul hPi hM) hQi, redMat_mul hPi hM]
    exact ((IsIntUnit.isUnit_redMat ⟨hPi, P, hPm, hPl, hPr⟩).mul hr).mul
      (IsIntUnit.isUnit_redMat ⟨hQi, Q, hQm, hQl, hQr⟩)
  have hμ : ∀ i, μ i = 0 := fun i => by
    by_contra hne
    have h0 : redMat (diagonal fun i => (piPow (μ i) : Laur D)) *ᵥ Pi.single i 1 = 0 := by
      funext p
      simp only [Matrix.mulVec, dotProduct, redMat, Matrix.map_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Pi.zero_apply, diagonal_apply]
      split_ifs with h
      · subst h
        rw [redL, coeffL_piPow, ite_eq_right (by omega)]
      · rfl
    have := congrFun ((isUnit_iff_mulVec_eq_zero _).mp hΔ _ h0) i
    simp at this
  have hd0 : d = 0 := by rw [← hsum]; simp [hμ]
  exact (isOrdDet_zero_iff hM).mp (hd0 ▸ hd)

end Red

end Counting
