module

public import SchubertCounting.Paper.CountingDifferentialPair

/-!
# Flag covectors and the upper variable (the differential identity, the third flag)

Covectors pulled back from the flag `g E•` (`η g` strictly upper) and from `U P_{w₀} E•`
(`ν U` strictly lower) see the same alternating tensor when `g η = U ν`
(`btr_altForm_transfer`): both are `tr(g η' r₀(g η))`, the terms from the coordinate flag
vanishing. On the upper unitriangular `U`, replacing `ν` by `ν + G U⁻¹` with `G` upper changes the
tensor only through the diagonal of `G` (`btr_altForm_upper`); for `G = -(μ U)_≥` the two cross
terms cancel (`btr_altForm_shift`): this is the cancellation of `ρρ*` and `-ρρ*`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {n h : ℕ}

/-- `r₀` is the identity on strictly upper matrices. -/
theorem rzero_of_strictUpper {S : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hS : IsStrictUpperTri S) : rzero S = S := by
  ext i j : 1
  simp only [rzero, Matrix.sub_apply, projGt_apply, projLt_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, not_lt.mpr hij.le]
  · simp [hS _ _ le_rfl]
  · simp [not_lt.mpr hij.le, hij, hS _ _ hij.le]

/-- `r₀` is minus the identity on strictly lower matrices. -/
theorem rzero_of_strictLower {L : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hL : IsStrictLowerTri L) : rzero L = -L := by
  ext i j : 1
  simp only [rzero, Matrix.sub_apply, projGt_apply, projLt_apply, Matrix.neg_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, not_lt.mpr hij.le, hL _ _ hij.le]
  · simp [hL _ _ le_rfl]
  · simp [not_lt.mpr hij.le, hij]

/-- Two strictly lower matrices pair to zero. -/
theorem btr_mul_of_strictLower {L L' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hL : IsStrictLowerTri L) (hL' : IsStrictLowerTri L') : btr (L * L') = 0 := by
  rw [btr_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  rcases le_or_gt i k with hik | hik
  · rw [hL i k hik, Matrix.zero_mul, Matrix.trace_zero]
  · rw [hL' k i hik.le, Matrix.mul_zero, Matrix.trace_zero]

/-- A strictly upper matrix is upper. -/
theorem IsStrictUpperTri.isUpper {S : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hS : IsStrictUpperTri S) : IsUpper S := fun r c hcr => hS r c hcr.le

/-- **The same tensor on flag covectors**: if `g η = U ν`, `g η' = U ν'`, `η g, η' g` are strictly
upper and `ν U, ν' U` strictly lower, then `tr(η' π_g η) = tr(ν' π_U ν)`. -/
theorem btr_altForm_transfer {T U η η' ν ν' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (e : T * η = U * ν) (e' : T * η' = U * ν') (hη : IsStrictUpperTri (η * T))
    (hη' : IsStrictUpperTri (η' * T)) (hν : IsStrictLowerTri (ν * U))
    (hν' : IsStrictLowerTri (ν' * U)) :
    btr (η' * altForm T η) = btr (ν' * altForm U ν) := by
  rw [altForm, altForm, rzero_of_strictUpper hη, rzero_of_strictLower hν, Matrix.mul_sub,
    Matrix.mul_sub, btr_sub, btr_sub, ← Matrix.mul_assoc η', ← Matrix.mul_assoc η' T,
    btr_mul_comm _ T, ← Matrix.mul_assoc T, btr_mul_eq_zero_of_strictUpper hη' hη.isUpper,
    ← Matrix.mul_assoc ν', ← Matrix.mul_assoc ν' U, btr_mul_comm _ U, ← Matrix.mul_assoc U,
    Matrix.mul_neg, btr_neg, btr_mul_of_strictLower hν' hν, e, e']
  simp

/-- `r₀` of an upper matrix is its strictly upper part `M - diag M`. -/
theorem rzero_of_upper {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hM : IsUpper M) :
    rzero M = M - diagonal fun k => M k k := by
  ext i j : 1
  simp only [rzero, Matrix.sub_apply, projGt_apply, projLt_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, not_lt.mpr hij.le, diagonal_apply_ne _ hij.ne]
  · simp
  · simp [not_lt.mpr hij.le, hij, hM _ _ hij, diagonal_apply_ne _ hij.ne']

/-- Conjugation by upper unitriangular matrices keeps upper matrices upper, with the same
diagonal. -/
theorem IsUpper.conj_uni {U Ui G : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hU : IsUpperUni U) (hUi : IsUpperUni Ui) (hG : IsUpper G) :
    IsUpper (U * G * Ui) ∧ ∀ k, (U * G * Ui) k k = G k k := by
  refine ⟨(hU.1.mul hG).mul hUi.1, fun k => ?_⟩
  have s1 : ∀ m, m ≠ k → (U * G) k m * Ui m k = 0 := fun m hm => by
    rcases lt_or_gt_of_ne hm with h | h
    · rw [(hU.1.mul hG) k m h, Matrix.zero_mul]
    · rw [hUi.1 m k h, Matrix.mul_zero]
  have s2 : ∀ m, m ≠ k → U k m * G m k = 0 := fun m hm => by
    rcases lt_or_gt_of_ne hm with h | h
    · rw [hU.1 k m h, Matrix.zero_mul]
    · rw [hG m k h, Matrix.mul_zero]
  rw [Matrix.mul_apply, Finset.sum_eq_single k (fun m _ hm => s1 m hm) (by simp), hUi.2,
    Matrix.mul_one, Matrix.mul_apply, Finset.sum_eq_single k (fun m _ hm => s2 m hm) (by simp),
    hU.2, Matrix.one_mul]

/-- **The cross term with an upper shift**: for `G` upper and `diag(U μ) = 0`,
`tr(μ π_U (G U⁻¹)) = ∑_k tr((μ U)_kk G_kk)`. -/
theorem btr_altForm_upper {U Ui μ G : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hU : IsUpperUni U) (hUi : IsUpperUni Ui) (hUiU : Ui * U = 1) (hG : IsUpper G)
    (hμ : ∀ k, (U * μ) k k = 0) :
    btr (μ * altForm U (G * Ui)) = ∑ k, ((μ * U) k k * G k k).trace := by
  obtain ⟨hc, hcd⟩ := IsUpper.conj_uni hU hUi hG
  have e1 : G * Ui * U = G := by rw [Matrix.mul_assoc, hUiU, Matrix.mul_one]
  rw [altForm, e1, ← Matrix.mul_assoc U, rzero_of_upper hc, rzero_of_upper hG]
  simp only [hcd]
  set Gd : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) := diagonal fun k => G k k
  have e2 : btr (μ * ((U * G * Ui - Gd) * U - U * (G - Gd))) =
      btr (μ * U * Gd) - btr (U * μ * Gd) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, btr_sub,
      btr_sub, btr_sub, show U * G * Ui * U = U * G by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hUiU, Matrix.mul_one],
      ← Matrix.mul_assoc μ Gd U, btr_mul_comm (μ * Gd) U, ← Matrix.mul_assoc U μ Gd,
      Matrix.mul_assoc μ U Gd]
    abel
  rw [e2, btr_mul_diagonal, btr_mul_diagonal, ← Finset.sum_sub_distrib]
  simp [hμ]

/-- Two upper shifts pair to zero under `π_U`. -/
theorem btr_altForm_upper_upper {U Ui G G' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hU : IsUpperUni U) (hUi : IsUpperUni Ui) (hUiU : Ui * U = 1) (hG : IsUpper G)
    (hG' : IsUpper G') : btr (G' * Ui * altForm U (G * Ui)) = 0 := by
  obtain ⟨hc, -⟩ := IsUpper.conj_uni hU hUi hG
  have e1 : G * Ui * U = G := by rw [Matrix.mul_assoc, hUiU, Matrix.mul_one]
  have hs : ∀ M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R), IsUpper M →
      IsStrictUpperTri (rzero M) := fun M hM i j hji => by
    rw [rzero_of_upper hM, Matrix.sub_apply]
    rcases hji.lt_or_eq with h' | rfl
    · rw [hM i j h', diagonal_apply_ne _ h'.ne', sub_zero]
    · simp
  rw [altForm, e1, ← Matrix.mul_assoc U, Matrix.mul_sub, btr_sub,
    show G' * Ui * (rzero (U * G * Ui) * U) = (G' * Ui) * rzero (U * G * Ui) * U by
      simp only [Matrix.mul_assoc], btr_mul_comm _ U, ← Matrix.mul_assoc U,
    btr_mul_comm (U * (G' * Ui)), btr_mul_eq_zero_of_strictUpper (hs _ hc)
      (hU.1.mul (hG'.mul hUi.1)),
    show G' * Ui * (U * rzero G) = G' * rzero G by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ui, hUiU, Matrix.one_mul],
    btr_mul_comm, btr_mul_eq_zero_of_strictUpper (hs _ hG) hG', sub_zero]

/-- The inverse of an upper unitriangular matrix is upper unitriangular. -/
theorem IsUpperUni.of_mul_eq_one {U Ui : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hU : IsUpperUni U) (hUi : IsUpper Ui) (hUiU : Ui * U = 1) : IsUpperUni Ui := by
  refine ⟨hUi, fun k => ?_⟩
  have e := congrFun (congrFun hUiU k) k
  have s : ∀ m, m ≠ k → Ui k m * U m k = 0 := fun m hm => by
    rcases lt_or_gt_of_ne hm with h' | h'
    · rw [hUi k m h', Matrix.zero_mul]
    · rw [hU.1 m k h', Matrix.mul_zero]
  rw [Matrix.mul_apply, Finset.sum_eq_single k (fun m _ hm => s m hm) (by simp), hU.2,
    Matrix.mul_one, Matrix.one_apply_eq] at e
  exact e

/-- `r₀` is additive. -/
theorem rzero_add (M N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    rzero (M + N) = rzero M + rzero N := by
  ext i j : 1
  simp only [rzero, Matrix.sub_apply, Matrix.add_apply, projGt_apply, projLt_apply]
  split_ifs <;> abel

/-- The tensor `π_g` is additive. -/
theorem altForm_add (g η η' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    altForm g (η + η') = altForm g η + altForm g η' := by
  simp only [altForm, Matrix.mul_add, Matrix.add_mul, rzero_add]
  abel

/-- `r₀` is skew for the block trace pairing. -/
theorem btr_rzero_skew (A B : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (A * rzero B) = -btr (B * rzero A) := by
  rw [btr_mul_rzero, btr_mul_rzero, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i k => sgnDiff i k • (B k i * A i k).trace), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sgnDiff_swap k i, neg_smul, neg_neg, Matrix.trace_mul_comm (B i k)]

/-- **`π_g` is skew**: `tr (X π_g Y) = -tr (Y π_g X)`. -/
theorem btr_altForm_skew (g X Y : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (X * altForm g Y) = -btr (Y * altForm g X) := by
  have a1 : ∀ X Y : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      btr (X * altForm g Y) = btr (g * X * rzero (g * Y)) - btr (X * g * rzero (Y * g)) := by
    intro X Y
    rw [altForm, Matrix.mul_sub, btr_sub]
    congr 1
    · rw [← Matrix.mul_assoc, btr_mul_comm, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc]
  rw [a1, a1, btr_rzero_skew (g * Y), btr_rzero_skew (Y * g)]
  ring

/-- **The cancellation of the cross terms** (`ρρ*` against `-ρρ*`): for `diag(U μ) = 0`,
`diag(U μ') = 0`, the flag covectors `(μ U)_< U⁻¹`, `(μ' U)_< U⁻¹` see the tensor of `μ, μ'`. -/
theorem btr_altForm_shift {U Ui μ μ' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hU : IsUpperUni U) (hUi : IsUpperUni Ui) (hUiU : Ui * U = 1) (hUUi : U * Ui = 1)
    (hμ : ∀ k, (U * μ) k k = 0) (hμ' : ∀ k, (U * μ') k k = 0) :
    btr (projLt (μ' * U) * Ui * altForm U (projLt (μ * U) * Ui)) = btr (μ' * altForm U μ) := by
  have dec : ∀ ν : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      projLt (ν * U) * Ui = ν + -projGe (ν * U) * Ui := fun ν => by
    rw [eq_sub_of_add_eq' (projGe_add_projLt (ν * U)), Matrix.sub_mul, Matrix.mul_assoc, hUUi,
      Matrix.mul_one, Matrix.neg_mul, sub_eq_add_neg]
  have hG : ∀ ν : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R), IsUpper (-projGe (ν * U)) :=
    fun ν r c hcr => by simp [not_le.mpr hcr]
  rw [dec μ', dec μ, altForm_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, btr_add, btr_add,
    btr_add, btr_altForm_upper_upper hU hUi hUiU (hG μ) (hG μ'), add_zero,
    btr_altForm_upper hU hUi hUiU (hG μ) hμ', btr_altForm_skew U (-projGe (μ' * U) * Ui) μ,
    btr_altForm_upper hU hUi hUiU (hG μ') hμ]
  have e : ∀ k, ((μ' * U) k k * (-projGe (μ * U)) k k).trace =
      ((μ * U) k k * (-projGe (μ' * U)) k k).trace := fun k => by
    simp only [Matrix.neg_apply, projGe_apply, le_refl, ↓reduceIte, Matrix.mul_neg,
      Matrix.trace_neg, neg_inj]
    exact Matrix.trace_mul_comm _ _
  rw [Finset.sum_congr rfl fun k _ => e k]
  abel

end Counting
