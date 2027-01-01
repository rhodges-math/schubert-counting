module

public import SchubertCounting.Paper.CountingProbePairSolvesTuple

/-! # Lemma 8.31: two solves

Let `N` be an affine linear pencil of size `d` over `K(π)` in the `m_G` variables of the second
list, with `N(𝖸)` invertible over `E(π)`, and let `d + t ≤ s`, where `s` is the size bound of the
tuple `T` (in §8.4, `T = T_Y` with bound `2ps`). Then `N(S)` is invertible, and integral solutions
over `E(π)` of the column and row equations of Lemma 8.31 give integral solutions at `S`.

The proof follows the text: Proposition 7.40 and Lemma 8.16 give the invertibility at `S`
(through `OutputPreservation`, the conclusion of Proposition 7.48 for `T`); Lemma 8.19 (with its
pivot minor, `integral_columns_pivots`) chooses `J` and `I` with `R_{I,J}` invertible; the
auxiliary pencil (8.32) of size `d + |J| ≤ d + t ≤ s` is invertible with residual (8.33);
Proposition 7.48 applied to it, with Proposition 5.29(i) after splitting
(`isIntMat_genOut_of_letters`, `genOut_eq_zero_of_letters`), carries integrality and vanishing to
the solution of (8.34) at `S`; and the solution is extended by zero blocks.

* `two_solves_column_at`, `two_solves_row_at`: **Lemma 8.31** (i), (ii) at any tuple `S` that
  receives fullness from `T` up to size `s`.
* `two_solves_column`, `two_solves_row`: **Lemma 8.31** at the probe tuple `S_Y` of `T`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve BitStep CentralMultivar

noncomputable section

variable {K : Type} [Field K] {E Ω : Type} [DivisionRing E] [Algebra K E] [DivisionRing Ω]
  {m h nT s : ℕ}

local notation "ι" => mapL (algebraMap K E)

private theorem rows_injective {r a b : ℕ} {R : Matrix (Fin a) (Fin b) (Laur E)}
    (I : Fin r → Fin a) (J : Fin r → Fin b) (Pv : (Matrix (Fin r) (Fin r) (Laur E))ˣ)
    (hPv : Pv.val = R.submatrix I J) : Function.Injective I := by
  intro k₁ k₂ hk
  by_contra hne
  have hrow : Pv.val k₁ = Pv.val k₂ := by
    rw [hPv]
    funext j
    simp [hk]
  have e : (Pv.val * (Pv⁻¹).val) k₁ k₁ = (Pv.val * (Pv⁻¹).val) k₂ k₁ := by
    simp only [Matrix.mul_apply, hrow]
  rw [Pv.mul_inv, Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm hne)] at e
  exact one_ne_zero e

private theorem cols_injective {r a b : ℕ} {R : Matrix (Fin a) (Fin b) (Laur E)}
    (I : Fin r → Fin a) (J : Fin r → Fin b) (Pv : (Matrix (Fin r) (Fin r) (Laur E))ˣ)
    (hPv : Pv.val = R.submatrix I J) : Function.Injective J := by
  intro k₁ k₂ hk
  by_contra hne
  have hcol : ∀ i, Pv.val i k₁ = Pv.val i k₂ := by
    intro i
    rw [hPv]
    simp [hk]
  have e : ((Pv⁻¹).val * Pv.val) k₁ k₁ = ((Pv⁻¹).val * Pv.val) k₁ k₂ := by
    simp only [Matrix.mul_apply, hcol]
  rw [Pv.inv_mul, Matrix.one_apply_eq, Matrix.one_apply_ne hne] at e
  exact one_ne_zero e

private theorem empty_mul_zero {p : ℕ} {a b : Type*} (A : Matrix a (Fin 0 × Fin p) (Laur K))
    (B : Matrix (Fin 0 × Fin p) b (Laur K)) : A * B = 0 :=
  Matrix.ext fun i j => by simp [Matrix.mul_apply]

/-- **Lemma 8.31 (i)** at a tuple `S` receiving fullness from `T`. Let `T` satisfy the conclusion
of Proposition 7.48 for pencils over `K` of size at most `s` at generic size `h`, let `N(𝖸)` be
invertible over `E(π)` and `d + t ≤ s`. Then `N(S)` is invertible, and if
`(P N(𝖸)⁻¹ Q) x = P N(𝖸)⁻¹ η_c` has an integral solution `x ∈ E(π)^n`, then
`(P ⊗ Id) N(S)⁻¹ (Q ⊗ Id) x = (P ⊗ Id) N(S)⁻¹ (η_c ⊗ Id)` has an integral solution
`x ∈ Mat_{np × p}(K(π))`. -/
theorem two_solves_column_at {T : Fin m → Matrix (Fin nT) (Fin nT) K}
    (hP : OutputPreservation K T s h) {p : ℕ} (hp : 0 < p) (S : Fin m → Matrix (Fin p) (Fin p) K)
    (hS : ∀ b, b ≤ s → ∀ C : Option (Fin m) → Matrix (Fin b) (Fin b) K,
      IsUnit (tensMat C (optLetter T)) → IsUnit (tensMat C (optLetter S)))
    (G : LetterSplit K E Ω m h) {d t n : ℕ} (N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K))
    (hN : IsUnit (evalLetters G.letter N)) (hdt : d + t ≤ s)
    (P : Matrix (Fin t) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin n) (Laur K))
    (ηc : Fin d → Laur K)
    (hx : ∃ x : Fin n → Laur E, (∀ j, IsIntL (x j)) ∧
      (P.map ι * Ring.inverse (evalLetters G.letter N) * Q.map ι) *ᵥ x =
      (P.map ι * Ring.inverse (evalLetters G.letter N)) *ᵥ fun i => ι (ηc i)) :
    IsUnit (tensMat N (optLetter S)) ∧
    ∃ x : Matrix (Fin n × Fin p) (Fin p) (Laur K), IsIntMat x ∧
      rankKronR P * Ring.inverse (tensMat N (optLetter S)) * rankKronR Q * x =
        rankKronR P * Ring.inverse (tensMat N (optLetter S)) * repeatCol ηc := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨isUnit_of_subsingleton _, 0, fun _ _ => isIntL_zero, ?_⟩
    rw [empty_mul_zero (rankKronR P), Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  obtain ⟨-, hNS, -⟩ := hP.2 hp S hS hd (by omega) N (isUnit_genEval_of_letters G hN)
  obtain ⟨x₀, hx₀int, hx₀⟩ := hx
  set R := P.map ι * Ring.inverse (evalLetters G.letter N) * Q.map ι
  set z := (P.map ι * Ring.inverse (evalLetters G.letter N)) *ᵥ fun i => ι (ηc i)
  have htest : ColumnOrderTest R z := (integral_columns_iff R z).mp ⟨x₀, hx₀int, hx₀⟩
  obtain ⟨I, J, Pv, hPv, hJ, hclaim⟩ := integral_columns_pivots R (rightRank R) rfl
  let x : Fin n → Laur E := Function.extend J ((Pv⁻¹).val *ᵥ fun k => z (I k)) 0
  have hx0 : ∀ j ∉ Set.range J, x j = 0 := fun j hj => by
    simp only [x]
    rw [Function.extend_apply' _ _ _ (by simpa using hj)]
    rfl
  obtain ⟨hxint, hxeq⟩ := hclaim z htest x (fun k => hJ.extend_apply _ _ k) hx0
  have hr : rightRank R ≤ t := by
    simpa using Fintype.card_le_of_injective I (rows_injective I J Pv hPv)
  have hR : IsUnit (R.submatrix I J) := hPv ▸ Pv.isUnit
  obtain ⟨hB, hk, hi⟩ := border_column_outputs G.letter hN P Q ηc I J hJ hR x hx0 hxeq
  obtain ⟨-, hBS, hOut⟩ := hP.2 hp S hS (by omega) (by omega) _ (isUnit_genEval_of_letters G hB)
  refine ⟨hNS, specialized_column S hNS P Q ηc I J hBS (fun k => ?_) (fun i => ?_)⟩
  · have hg := isIntMat_genOut_of_letters G hB (by rw [hk k]; exact hxint (J k))
    rw [isIntMat_iff_minOrd, ← (hOut _ _).2.1]
    exact (isIntMat_iff_minOrd _).mp hg
  · rw [← minOrd_eq_top, ← (hOut _ _).2.1, minOrd_eq_top]
    exact genOut_eq_zero_of_letters G hB (hi i)

/-- **Lemma 8.31 (ii)** at a tuple `S` receiving fullness from `T`. Under the hypotheses of
`two_solves_column_at`, if `y (P N(𝖸)⁻¹ Q) = η_r N(𝖸)⁻¹ Q` has an integral solution
`y ∈ Mat_{1×n}(E(π))`, then `y (P ⊗ Id) N(S)⁻¹ (Q ⊗ Id) = (η_r ⊗ Id) N(S)⁻¹ (Q ⊗ Id)` has an
integral solution `y ∈ Mat_{p × np}(K(π))`. -/
theorem two_solves_row_at {T : Fin m → Matrix (Fin nT) (Fin nT) K}
    (hP : OutputPreservation K T s h) {p : ℕ} (hp : 0 < p) (S : Fin m → Matrix (Fin p) (Fin p) K)
    (hS : ∀ b, b ≤ s → ∀ C : Option (Fin m) → Matrix (Fin b) (Fin b) K,
      IsUnit (tensMat C (optLetter T)) → IsUnit (tensMat C (optLetter S)))
    (G : LetterSplit K E Ω m h) {d t n : ℕ} (N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K))
    (hN : IsUnit (evalLetters G.letter N)) (hdt : d + t ≤ s)
    (P : Matrix (Fin n) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin t) (Laur K))
    (ηr : Fin d → Laur K)
    (hy : ∃ y : Fin n → Laur E, (∀ i, IsIntL (y i)) ∧
      y ᵥ* (P.map ι * Ring.inverse (evalLetters G.letter N) * Q.map ι) =
      ((fun i => ι (ηr i)) ᵥ* Ring.inverse (evalLetters G.letter N)) ᵥ* Q.map ι) :
    IsUnit (tensMat N (optLetter S)) ∧
    ∃ y : Matrix (Fin p) (Fin n × Fin p) (Laur K), IsIntMat y ∧
      y * rankKronR (h := p) P * Ring.inverse (tensMat N (optLetter S)) * rankKronR Q =
        repeatRow ηr * Ring.inverse (tensMat N (optLetter S)) * rankKronR Q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨isUnit_of_subsingleton _, 0, fun _ _ => isIntL_zero, ?_⟩
    rw [Matrix.mul_assoc _ (Ring.inverse _), Matrix.mul_assoc (repeatRow ηr),
      empty_mul_zero (Ring.inverse _), Matrix.mul_zero, Matrix.mul_zero]
  obtain ⟨-, hNS, -⟩ := hP.2 hp S hS hd (by omega) N (isUnit_genEval_of_letters G hN)
  obtain ⟨y₀, hy₀int, hy₀⟩ := hy
  set C := P.map ι * Ring.inverse (evalLetters G.letter N) * Q.map ι
  set z := ((fun i => ι (ηr i)) ᵥ* Ring.inverse (evalLetters G.letter N)) ᵥ* Q.map ι
  have htest : RowOrderTest C z := (integral_rows_iff C z).mp ⟨y₀, hy₀int, hy₀⟩
  obtain ⟨I, J, Pv, hPv, hI, hclaim⟩ := integral_rows_pivots C (rightRank C) rfl
  let y : Fin n → Laur E := Function.extend I ((fun k => z (J k)) ᵥ* (Pv⁻¹).val) 0
  have hy0 : ∀ i ∉ Set.range I, y i = 0 := fun i hi => by
    simp only [y]
    rw [Function.extend_apply' _ _ _ (by simpa using hi)]
    rfl
  obtain ⟨hyint, hyeq⟩ := hclaim z htest y (fun k => hI.extend_apply _ _ k) hy0
  have hr : rightRank C ≤ t := by
    simpa using Fintype.card_le_of_injective J (cols_injective I J Pv hPv)
  have hC : IsUnit (C.submatrix I J) := hPv ▸ Pv.isUnit
  obtain ⟨hB, hk, hj⟩ := border_row_outputs G.letter hN P Q ηr I J hI hC y hy0 hyeq
  obtain ⟨-, hBS, hOut⟩ := hP.2 hp S hS (by omega) (by omega) _ (isUnit_genEval_of_letters G hB)
  refine ⟨hNS, specialized_row S hNS P Q ηr I J hBS (fun k => ?_) (fun j => ?_)⟩
  · have hg := isIntMat_genOut_of_letters G hB (by rw [hk k]; exact hyint (I k))
    rw [isIntMat_iff_minOrd, ← (hOut _ _).2.1]
    exact (isIntMat_iff_minOrd _).mp hg
  · rw [← minOrd_eq_top, ← (hOut _ _).2.1, minOrd_eq_top]
    exact genOut_eq_zero_of_letters G hB (hj j)

/-- **Lemma 8.31 (i)** at the probe tuple `S_Y = probeTuple T e` of Construction 8.12, of size
`q = (m_G + 2) n_T`: `N(S_Y)` is invertible and integral solutions over `E(π)` give integral
solutions in `Mat_{nq × q}(K(π))`. -/
theorem two_solves_column {T : Fin m → Matrix (Fin nT) (Fin nT) K}
    (hP : OutputPreservation K T s h) (e : Fin nT) (G : LetterSplit K E Ω m h) {d t n : ℕ}
    (N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K))
    (hN : IsUnit (evalLetters G.letter N)) (hdt : d + t ≤ s)
    (P : Matrix (Fin t) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin n) (Laur K))
    (ηc : Fin d → Laur K)
    (hx : ∃ x : Fin n → Laur E, (∀ j, IsIntL (x j)) ∧
      (P.map ι * Ring.inverse (evalLetters G.letter N) * Q.map ι) *ᵥ x =
      (P.map ι * Ring.inverse (evalLetters G.letter N)) *ᵥ fun i => ι (ηc i)) :
    IsUnit (tensMat N (optLetter (probeTuple T e))) ∧
    ∃ x : Matrix (Fin n × Fin ((m + 2) * nT)) (Fin ((m + 2) * nT)) (Laur K), IsIntMat x ∧
      rankKronR P * Ring.inverse (tensMat N (optLetter (probeTuple T e))) * rankKronR Q * x =
        rankKronR P * Ring.inverse (tensMat N (optLetter (probeTuple T e))) * repeatCol ηc :=
  two_solves_column_at hP (probe_size_pos hP.1) (probeTuple T e) (probe_preserves T e s) G N hN
    hdt P Q ηc hx

/-- **Lemma 8.31 (ii)** at the probe tuple `S_Y = probeTuple T e` of Construction 8.12, of size
`q = (m_G + 2) n_T`: `N(S_Y)` is invertible and integral solutions over `E(π)` give integral
solutions in `Mat_{q × nq}(K(π))`. -/
theorem two_solves_row {T : Fin m → Matrix (Fin nT) (Fin nT) K}
    (hP : OutputPreservation K T s h) (e : Fin nT) (G : LetterSplit K E Ω m h) {d t n : ℕ}
    (N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K))
    (hN : IsUnit (evalLetters G.letter N)) (hdt : d + t ≤ s)
    (P : Matrix (Fin n) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin t) (Laur K))
    (ηr : Fin d → Laur K)
    (hy : ∃ y : Fin n → Laur E, (∀ i, IsIntL (y i)) ∧
      y ᵥ* (P.map ι * Ring.inverse (evalLetters G.letter N) * Q.map ι) =
      ((fun i => ι (ηr i)) ᵥ* Ring.inverse (evalLetters G.letter N)) ᵥ* Q.map ι) :
    IsUnit (tensMat N (optLetter (probeTuple T e))) ∧
    ∃ y : Matrix (Fin ((m + 2) * nT)) (Fin n × Fin ((m + 2) * nT)) (Laur K), IsIntMat y ∧
      y * rankKronR (h := (m + 2) * nT) P * Ring.inverse (tensMat N (optLetter (probeTuple T e)))
        * rankKronR Q =
        repeatRow ηr * Ring.inverse (tensMat N (optLetter (probeTuple T e))) * rankKronR Q :=
  two_solves_row_at hP (probe_size_pos hP.1) (probeTuple T e) (probe_preserves T e s) G N hN
    hdt P Q ηr hy

end

end Counting.ProbePair
