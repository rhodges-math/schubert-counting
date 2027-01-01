module

public import SchubertCounting.Paper.CountingRankSecondBound
public import SchubertCounting.Paper.CountingRankOptBound

/-!
# The rank upper bound of the maximum normalized rank, continued

Since `M(Y)` takes `L^{⊕h}` into `C(L)^{⊕h}`, its rank divided by `h` is at most
`r - dim L + dim C(L)`. With `B_L`, `B_W` bases of `L` and `W = C(L)` and `C_i B_L = B_W X_i`,
`M(Y)(B_L ⊗ I_h) = (B_W ⊗ I_h) ∑_i X_i ⊗ Y_i`; Sylvester's inequality gives the bound.

* `secondMat_eq`: `M(Y) = ∑_i (C_i ⊗ I_h)(I ⊗ Y_i)`;
* `rank_secondMat_le`: **`rank M(Y) ≤ (n - (dim L - dim C(L))) h`** for every subspace `L`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Restrict

variable {E : Type*} [DivisionRing E] {m : Type*} {n : ℕ}

/-- A vector supported on `J` is applied through the columns in `J`. -/
theorem mulVec_restrict (T : Matrix m (Fin n) E) (J : Finset (Fin n)) (u : Fin n → E)
    (hu : ∀ j ∉ J, u j = 0) : T *ᵥ u = (fun i (j : J) => T i j) *ᵥ fun j => u j := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by rw [hu j hj, mul_zero])]
  exact (Finset.sum_coe_sort J (fun j => T i j * u j)).symm

/-- The columns in `J` of an invertible matrix are independent. -/
theorem rightNullity_restrict {T : Matrix (Fin n) (Fin n) E} (hT : IsUnit T)
    (J : Finset (Fin n)) : rightNullity (fun i (j : J) => T i j) = 0 := by
  classical
  refine Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr fun v hv => ?_)
  rw [Submodule.mem_bot]
  let u : Fin n → E := fun j => if h : j ∈ J then v ⟨j, h⟩ else 0
  have hu : T *ᵥ u = 0 := by
    rw [mulVec_restrict T J u fun j hj => dite_eq_right hj]
    convert mem_rightKer.mp hv using 2
    funext j
    exact dite_eq_left j.2
  have := (isUnit_iff_mulVec_eq_zero T).mp hT u hu
  funext j
  have h := congrFun this j
  simp only [u, dite_eq_left j.2] at h
  exact h

end Restrict

section Tensor

variable {k : Type} [Field k] {r : ℕ} {K : Type} [Field K] [Algebra k K] {h : ℕ}

variable (r) in
/-- `I ⊗ Y` over `𝔻_K` with the constants `Y`. -/
noncomputable def cMat (m : Type*) (Y : Matrix (Fin h) (Fin h) K) [DecidableEq m] :
    Matrix (m × Fin h) (m × Fin h) (SkewD K r) :=
  fun p q => if p.1 = q.1 then constD K r (Y p.2 q.2) else 0

variable {m m' m'' : Type*} [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']

omit [Fintype m] [DecidableEq m] in
/-- Entries of `(A ⊗ I_h)(I ⊗ Y)`. -/
theorem kronR_mul_cMat (A : Matrix m'' m' (SkewD K r)) (Y : Matrix (Fin h) (Fin h) K)
    (p : m'' × Fin h) (q : m' × Fin h) :
    (rankKronR A * cMat r m' Y : Matrix (m'' × Fin h) (m' × Fin h) (SkewD K r)) p q =
      A p.1 q.1 * constD K r (Y p.2 q.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp [rankKronR, cMat, ite_mul]
  · intro b _ hb
    simp [cMat, hb]
  · simp

omit [DecidableEq m'] in
/-- `(I ⊗ Y)(A ⊗ I_h) = (A ⊗ I_h)(I ⊗ Y)`. -/
theorem cMat_mul_kronR (A : Matrix m m' (SkewD K r)) (Y : Matrix (Fin h) (Fin h) K)
    [DecidableEq m'] : cMat r m Y * rankKronR A = rankKronR A * cMat r m' Y := by
  refine Matrix.ext fun p q => ?_
  rw [kronR_mul_cMat, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp [rankKronR, cMat, mul_ite, constD_comm]
  · intro b _ hb
    simp [cMat, Ne.symm hb]
  · simp

omit [Fintype m] [DecidableEq m] [DecidableEq m'] in
/-- `(A ⊗ I_h)(B ⊗ I_h) = AB ⊗ I_h`. -/
theorem kronR_mul_kronR {R : Type*} [Ring R] (A : Matrix m'' m' R) (B : Matrix m' m R) :
    (rankKronR A * rankKronR B : Matrix (m'' × Fin h) (m × Fin h) R) = rankKronR (A * B) := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single q.2]
  · by_cases h1 : p.2 = q.2
    · simp [rankKronR, h1, Matrix.mul_apply]
    · simp [rankKronR, h1]
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [rankKronR, hb]
  · simp

/-- `M(Y) = ∑_i (C_i ⊗ I_h)(I ⊗ Y_i)`. -/
theorem secondMat_eq {F : Type} [Fintype F] {n : ℕ} (C : F → Matrix (Fin n) (Fin n) (SkewD k r))
    (Y : F → Matrix (Fin h) (Fin h) K) :
    secondMat K C Y = ∑ f, rankKronR ((C f).map (extendD K r)) * cMat r (Fin n) (Y f) := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun f _ =>
    (kronR_mul_cMat (K := K) (r := r) ((C f).map (extendD K r)) (Y f) p q).symm


/-- **The rank upper bound of the maximum normalized rank**:
`rank M(Y) ≤ (n - (dim L - dim C(L))) h` for every right subspace `L ⊆ 𝔻ⁿ`, every finite or infinite
extension `K` and every `Y_i ∈ Mat_h(K)`. -/
theorem rank_secondMat_le {F : Type} [Fintype F] {n : ℕ}
    (C : F → Matrix (Fin n) (Fin n) (SkewD k r))
    (L : Submodule (SkewD k r)ᵐᵒᵖ (Fin n → SkewD k r)) (Y : F → Matrix (Fin h) (Fin h) K) :
    (rightRank (secondMat K C Y) : ℤ) ≤ (n - defect C L) * h := by
  classical
  obtain ⟨T, J, hT, hJ, hTJ, -⟩ := exists_adapted L
  obtain ⟨T', J', -, hJ', -, hW⟩ := exists_adapted (imgSum C L)
  let BL : Matrix (Fin n) J (SkewD k r) := fun i j => T i j
  let BW : Matrix (Fin n) J' (SkewD k r) := fun i j => T' i j
  have hX : ∀ f, ∃ X : Matrix J' J (SkewD k r), C f * BL = BW * X := by
    intro f
    have : ∀ j : J, ∃ u : J' → SkewD k r, C f *ᵥ (fun i => T i j) = BW *ᵥ u := by
      intro j
      obtain ⟨u, hu, he⟩ := hW _ (mulVec_mem_imgSum C f (hTJ j j.2))
      exact ⟨fun j' => u j', he.trans (mulVec_restrict T' J' u hu)⟩
    choose u hu using this
    refine ⟨fun j' j => u j j', Matrix.ext fun i j => ?_⟩
    rw [Matrix.mul_apply]
    exact congrFun (hu j) i
  choose X hX using hX
  let Z : Matrix (J' × Fin h) (J × Fin h) (SkewD K r) :=
    ∑ f, rankKronR ((X f).map (extendD K r)) * cMat r J (Y f)
  have key : secondMat K C Y * rankKronR (BL.map (extendD K r)) =
      rankKronR (BW.map (extendD K r)) * Z := by
    rw [secondMat_eq, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.mul_assoc, cMat_mul_kronR, ← Matrix.mul_assoc, kronR_mul_kronR, ← Matrix.map_mul,
      hX f, Matrix.map_mul, ← kronR_mul_kronR, Matrix.mul_assoc]
  have hBL : rightRank (rankKronR (h := h) (BL.map (extendD K r))) = J.card * h := by
    have h0 : rightNullity (rankKronR (h := h) (BL.map (extendD K r))) = 0 :=
      rightNullity_kronR (by rw [rightNullity_map_ringHom]; exact rightNullity_restrict hT J)
    have := rightRank_add_rightNullity (rankKronR (h := h) (BL.map (extendD K r)))
    rw [h0, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at this
    omega
  have hBW : rightRank (rankKronR (BW.map (extendD K r)) * Z) ≤ J'.card * h :=
    (rightRank_mul_le _ _).trans ((rightRank_le_card _).trans
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
  have hsyl := rightRank_add_le_mul (secondMat K C Y) (rankKronR (h := h) (BL.map (extendD K r)))
  rw [key, hBL, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsyl
  have e1 : (rightRank (secondMat K C Y) : ℤ) + (J.card : ℤ) * h ≤
      (rightRank (rankKronR (BW.map (extendD K r)) * Z) : ℤ) + n * h := by exact_mod_cast hsyl
  have e2 : (rightRank (rankKronR (BW.map (extendD K r)) * Z) : ℤ) ≤ (J'.card : ℤ) * h := by
    exact_mod_cast hBW
  unfold defect
  rw [← hJ, ← hJ']
  have e3 : ((n : ℤ) - ((J.card : ℤ) - J'.card)) * h = n * h - J.card * h + J'.card * h := by ring
  rw [e3]
  linarith

/-- The first clause of **the maximum normalized rank**: `rank M(Y) ≤ t h` for
`t = n - (dim L - dim C(L))`. -/
theorem rank_secondMat_le_of {F : Type} [Fintype F] {n t : ℕ}
    {C : F → Matrix (Fin n) (Fin n) (SkewD k r)}
    {L : Submodule (SkewD k r)ᵐᵒᵖ (Fin n → SkewD k r)} (ht : (t : ℤ) = n - defect C L)
    (Y : F → Matrix (Fin h) (Fin h) K) : rightRank (secondMat K C Y) ≤ t * h := by
  have := rank_secondMat_le C L Y
  rw [← ht] at this
  exact_mod_cast this

end Tensor

end Counting
