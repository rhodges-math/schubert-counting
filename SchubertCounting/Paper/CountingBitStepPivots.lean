module

public import SchubertCounting.Paper.CountingBitStepIntegral

/-! # The pivot submatrix of Lemma 8.19

The pivot columns `J` of the row reduction are independent; some rows `I` give an invertible
submatrix `R_{I,J}` of size the rank `r` of `R`, and whenever the order test (8.20) holds the
integral solution is `x_J = R_{I,J}⁻¹ z_I` with all other coordinates zero.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields

variable {D : Type*} [DivisionRing D]

/-- The column selection of an invertible square submatrix is injective. -/
theorem injective_of_unit_cols {r : ℕ} {κ : Type*} (A : (Matrix (Fin r) (Fin r) (Laur D))ˣ)
    (B : Matrix (Fin r) κ (Laur D)) (f : Fin r → κ) (h : A.val = B.submatrix id f) :
    Function.Injective f := by
  intro k l hkl
  by_contra hne
  have hk : A.val *ᵥ Pi.single k 1 = A.val *ᵥ Pi.single l 1 := by
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    funext i
    simp [Matrix.col_apply, h, hkl]
  have h2 := congrArg (fun v => (A⁻¹).val *ᵥ v) hk
  simp only [Matrix.mulVec_mulVec, A.inv_mul, Matrix.one_mulVec] at h2
  have h3 := congrFun h2 k
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h3
  exact one_ne_zero h3

variable {a n : ℕ}

/-- The pivot data of a complete row reduction: an invertible submatrix `R_{I,J}` whose size
is the rank of `R`, a factorization of `R` through its columns `J`, and the solution formula
`x_J = R_{I,J}⁻¹ z_I` under the order test (8.20). -/
theorem exists_pivot_minor (R : Matrix (Fin a) (Fin n) (Laur D)) :
    ∃ (r : ℕ) (I : Fin r → Fin a) (J : Fin r → Fin n) (P : (Matrix (Fin r) (Fin r) (Laur D))ˣ),
      P.val = R.submatrix I J ∧ Function.Injective J ∧
      (∃ N : Matrix (Fin r) (Fin n) (Laur D), R = R.submatrix id J * N) ∧
      rightRank R = r ∧
      ∀ z, ColumnOrderTest R z → ∀ x : Fin n → Laur D,
        (∀ k, x (J k) = ((P⁻¹).val *ᵥ fun k => z (I k)) k) → (∀ j ∉ Set.range J, x j = 0) →
        (∀ j, IsIntL (x j)) ∧ R *ᵥ x = z := by
  classical
  obtain ⟨S, hS⟩ := PivotState.exists_complete R
  set r := S.piv.card with hr
  let e : Fin r ≃ S.piv := S.piv.equivFin.symm
  let Ip : Fin r → Fin a := fun k => (e k).1.1
  let J : Fin r → Fin n := fun k => (e k).1.2
  have hmem (k : Fin r) : (e k).1 ∈ S.piv := (e k).2
  have hIp : Function.Injective Ip := fun k l h =>
    e.injective (Subtype.ext (S.row_inj _ (hmem k) _ (hmem l) h))
  set M := S.W * R with hM
  have hcol (i : Fin a) (k : Fin r) : M i (J k) = if i = Ip k then 1 else 0 :=
    S.col_unit _ (hmem k) i
  have hJ : Function.Injective J := by
    intro k l h
    by_contra hkl
    have h1 : M (Ip k) (J k) = 1 := by rw [hcol, ite_eq_left rfl]
    have h2 := hcol (Ip k) l
    rw [← h, h1, ite_eq_right (hIp.ne hkl)] at h2
    exact one_ne_zero h2
  have hrows (i : Fin a) : (∃ k, Ip k = i) ∨ ∀ j, M i j = 0 := by
    by_cases hi : i ∈ S.rows
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
      exact Or.inl ⟨e.symm ⟨q, hq⟩, by simp [Ip]⟩
    · exact Or.inr (hS i hi)
  have hWunit : IsUnit S.W := ⟨⟨S.W, S.W', S.mul_inv, S.inv_mul⟩, rfl⟩
  let Q := R.submatrix id J
  have hQr : rightRank Q = r := by
    rw [← rightRank_isUnit_mul hWunit]
    have h := rightRank_eq_card (S.W * Q) (Finset.univ : Finset (Fin r)) Ip
      (fun k _ l _ h => hIp h) (fun p q => by
        change M p (J q) = _
        rw [hcol]
        simp [eq_comm])
    rw [h, Finset.card_univ, Fintype.card_fin]
  let N : Matrix (Fin r) (Fin n) (Laur D) := Matrix.of fun k j => M (Ip k) j
  have hMN : M = M.submatrix id J * N := by
    refine Matrix.ext fun i j => ?_
    change M i j = ∑ k, M i (J k) * M (Ip k) j
    simp only [hcol, ite_mul, one_mul, zero_mul]
    rcases hrows i with ⟨k₀, rfl⟩ | hz
    · rw [Finset.sum_eq_single k₀ (fun k _ hk => ite_eq_right fun h => hk (hIp h.symm))
        (fun h => absurd (Finset.mem_univ k₀) h), ite_eq_left rfl]
    · rw [hz j]
      exact (Finset.sum_eq_zero fun k _ => by split_ifs with h <;> [exact h ▸ hz j; rfl]).symm
  have hRN : R = Q * N := by
    calc R = S.W' * M := by rw [hM, ← Matrix.mul_assoc, S.inv_mul, Matrix.one_mul]
      _ = (S.W' * M).submatrix id J * N := by
          conv_lhs => rw [hMN]
          rw [← Matrix.mul_assoc]
          rfl
      _ = Q * N := by rw [hM, ← Matrix.mul_assoc, S.inv_mul, Matrix.one_mul]
  have hmin := FixedJoin.exists_min_rank_minor Q
  simp only at hmin
  rw [hQr] at hmin
  obtain ⟨I', J', A, hA, -⟩ := hmin
  have hJ' : Function.Injective J' := injective_of_unit_cols A (Q.submatrix I' id) J' hA
  let σ : Fin r ≃ Fin r := Equiv.ofBijective J' (Finite.injective_iff_bijective.mp hJ')
  let I : Fin r → Fin a := fun k => I' (σ.symm k)
  have hsub : R.submatrix I J = (Matrix.reindexRingEquiv (Laur D) σ) A.val := by
    refine Matrix.ext fun k l => ?_
    change R (I' (σ.symm k)) (J l) = A.val (σ.symm k) (σ.symm l)
    rw [hA]
    change R (I' (σ.symm k)) (J l) = R (I' (σ.symm k)) (J (J' (σ.symm l)))
    rw [show J' (σ.symm l) = l from σ.apply_symm_apply l]
  obtain ⟨P, hP⟩ : IsUnit (R.submatrix I J) := hsub ▸ A.isUnit.map _
  have hrank : rightRank R = r := by
    refine le_antisymm ?_ ?_
    · rw [hRN]
      exact (rightRank_mul_le Q N).trans (hQr.le)
    · have h := (FPNormRank.rightRank_eq_iff_isUnit (R.submatrix I J)).mpr ⟨P, hP⟩
      rw [← h]
      exact rightRank_submatrix_le R I J
  refine ⟨r, I, J, P, hP, hJ, ⟨N, hRN⟩, hrank, fun z hz x hxJ hx0 => ?_⟩
  obtain ⟨hint, hsol⟩ := S.sol_spec hS z hz
  have hsupp (j : Fin n) (hj : j ∉ Set.range J) : S.sol z j = 0 := by
    simp only [PivotState.sol, Finset.sum_apply]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Pi.single_apply, ite_eq_right]
    rintro rfl
    exact hj ⟨e.symm ⟨q, hq⟩, by simp [J]⟩
  have hPx : P.val *ᵥ (fun k => S.sol z (J k)) = fun k => z (I k) := by
    funext k
    rw [hP, show z (I k) = (R *ᵥ S.sol z) (I k) from (congrFun hsol (I k)).symm]
    change ∑ l, R (I k) (J l) * S.sol z (J l) = ∑ j, R (I k) j * S.sol z j
    exact Fintype.sum_of_injective J hJ _ _
      (fun j hj => by rw [hsupp j hj, mul_zero]) (fun _ => rfl)
  have hxeq : x = S.sol z := by
    funext j
    by_cases hj : j ∈ Set.range J
    · obtain ⟨k, rfl⟩ := hj
      rw [hxJ, ← hPx, Matrix.mulVec_mulVec, P.inv_mul, Matrix.one_mulVec]
    · rw [hx0 j hj, hsupp j hj]
  rw [hxeq]
  exact ⟨hint, hsol⟩

/-- **Lemma 8.19**, second assertion (columns): if `R` has rank `r`, there is an
invertible `r × r` submatrix `R_{I,J}` such that, whenever the order test (8.20) holds, the
column with `x_J = R_{I,J}⁻¹ z_I` and all other coordinates zero is an integral solution of
`R x = z`. For `r = 0` this says that `z = 0`. -/
theorem integral_columns_pivots (R : Matrix (Fin a) (Fin n) (Laur D)) (r : ℕ)
    (hr : rightRank R = r) :
    ∃ (I : Fin r → Fin a) (J : Fin r → Fin n) (P : (Matrix (Fin r) (Fin r) (Laur D))ˣ),
      P.val = R.submatrix I J ∧ Function.Injective J ∧
      ∀ z, ColumnOrderTest R z → ∀ x : Fin n → Laur D,
        (∀ k, x (J k) = ((P⁻¹).val *ᵥ fun k => z (I k)) k) → (∀ j ∉ Set.range J, x j = 0) →
        (∀ j, IsIntL (x j)) ∧ R *ᵥ x = z := by
  obtain ⟨r', I, J, P, hP, hJ, -, hrank, hclaim⟩ := exists_pivot_minor R
  obtain rfl : r' = r := hrank.symm.trans hr
  exact ⟨I, J, P, hP, hJ, hclaim⟩

end Counting.BitStep
