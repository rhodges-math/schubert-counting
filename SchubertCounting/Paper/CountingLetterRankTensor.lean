module

public import SchubertCounting.SkewFields.LetterRankSeries
public import SchubertCounting.Paper.CountingRankSecondUpper

/-! # Rank under central matrix substitutions

A tensor substitution takes copies of each coefficient subspace into copies
of the sum of its coefficient images. A maximizing subspace from the last-letter
rank formula bounds the substituted rank, even at a singular substitution.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields Module

noncomputable section

variable {E S : Type*} [DivisionRing E] [DivisionRing S]

/-- Evaluate coefficient matrices on tensor blocks using an embedding of the coefficient ring. -/
def divisionPencilTensor {F m n : Type*} [Fintype F] {h : ℕ} (φ : E →+* S)
    (C : F → Matrix m n E) (Y : F → Matrix (Fin h) (Fin h) S) :
    Matrix (m × Fin h) (n × Fin h) S := fun p q =>
  ∑ j, φ (C j p.1 q.1) * Y j p.2 q.2

private def tensorScale {n : Type*} [DecidableEq n] {h : ℕ} (Y : Matrix (Fin h) (Fin h) S) :
    Matrix (n × Fin h) (n × Fin h) S :=
  fun p q => if p.1 = q.1 then Y p.2 q.2 else 0

private theorem kron_mul_scale {m n : Type*} [Fintype n] [DecidableEq n] {h : ℕ}
    (A : Matrix m n S) (Y : Matrix (Fin h) (Fin h) S) (p : m × Fin h) (q : n × Fin h) :
    (rankKronR A * tensorScale Y : Matrix (m × Fin h) (n × Fin h) S) p q =
      A p.1 q.1 * Y p.2 q.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp [rankKronR, tensorScale, ite_mul]
  · intro b _ hb
    simp [tensorScale, hb]
  · simp

private theorem scale_mul_kron {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {h : ℕ} (A : Matrix m n S) (Y : Matrix (Fin h) (Fin h) S)
    (hY : ∀ i j p q, Commute (Y p q) (A i j)) :
    tensorScale Y * rankKronR A = rankKronR A * tensorScale Y := by
  refine Matrix.ext fun p q => ?_
  rw [kron_mul_scale, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simpa [rankKronR, tensorScale, mul_ite] using (hY p.1 q.1 p.2 q.2).eq
  · intro b _ hb
    simp [tensorScale, Ne.symm hb]
  · simp

private theorem divisionPencilTensor_eq {F m n : Type*} [Fintype F] [Fintype n] [DecidableEq n]
    {h : ℕ} (φ : E →+* S) (C : F → Matrix m n E) (Y : F → Matrix (Fin h) (Fin h) S) :
    divisionPencilTensor φ C Y = ∑ j, rankKronR ((C j).map φ) * tensorScale (Y j) := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (kron_mul_scale ((C j).map φ) (Y j) p q).symm

/-- Base changes on the coefficients tensor with the identity under a central substitution. -/
theorem divisionPencilTensor_change {F m n : Type*} [Fintype F] [Fintype m] [Fintype n]
    [DecidableEq n] {h : ℕ} (φ : E →+* S) (C : F → Matrix m n E)
    (Y : F → Matrix (Fin h) (Fin h) S) (hY : ∀ f p q c, Commute (Y f p q) (φ c))
    (P : Matrix m m E) (Q : Matrix n n E) :
    divisionPencilTensor φ (fun i => P * C i * Q) Y =
      rankKronR (P.map φ) * divisionPencilTensor φ C Y * rankKronR (Q.map φ) := by
  simp only [divisionPencilTensor_eq, Matrix.map_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hc := scale_mul_kron (Q.map φ) (Y f) (fun i j p q => hY f p q (Q i j))
  simp only [← kronR_mul_kronR, Matrix.mul_assoc, hc]

/-- The rank under central substitutions is bounded by the coefficient defect of any subspace. -/
theorem divisionPencilTensor_rank_bound {F : Type*} [Fintype F] {n h : ℕ} (φ : E →+* S)
    (C : F → Matrix (Fin n) (Fin n) E) (Y : F → Matrix (Fin h) (Fin h) S)
    (hY : ∀ f p q c, Commute (Y f p q) (φ c)) (U : Submodule Eᵐᵒᵖ (Fin n → E)) :
    (rightRank (divisionPencilTensor φ C Y) : ℤ) ≤ (n - defect C U) * h := by
  classical
  obtain ⟨T, J, hT, hJ, hTJ, -⟩ := exists_adapted U
  obtain ⟨T', J', -, hJ', -, hW⟩ := exists_adapted (imgSum C U)
  let BL : Matrix (Fin n) J E := fun i j => T i j
  let BW : Matrix (Fin n) J' E := fun i j => T' i j
  have hX : ∀ f, ∃ X : Matrix J' J E, C f * BL = BW * X := by
    intro f
    have hcol : ∀ j : J, ∃ u : J' → E,
        C f *ᵥ (fun i => T i j) = BW *ᵥ u := by
      intro j
      obtain ⟨u, hu, he⟩ := hW _ (mulVec_mem_imgSum C f (hTJ j j.2))
      exact ⟨fun j' => u j', he.trans (mulVec_restrict T' J' u hu)⟩
    choose u hu using hcol
    refine ⟨fun j' j => u j j', Matrix.ext fun i j => ?_⟩
    exact congrFun (hu j) i
  choose X hX using hX
  let Z : Matrix (J' × Fin h) (J × Fin h) S :=
    ∑ f, rankKronR ((X f).map φ) * tensorScale (Y f)
  have hcomp : divisionPencilTensor φ C Y * rankKronR (BL.map φ) =
      rankKronR (BW.map φ) * Z := by
    rw [divisionPencilTensor_eq, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hc := scale_mul_kron (BL.map φ) (Y f) (fun i j p q => hY f p q (BL i j))
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, kronR_mul_kronR, ← Matrix.map_mul,
      hX f, Matrix.map_mul,
      ← kronR_mul_kronR, Matrix.mul_assoc]
  have hBL : rightRank (rankKronR (h := h) (BL.map φ)) = J.card * h := by
    have hzero : rightNullity (rankKronR (h := h) (BL.map φ)) = 0 :=
      rightNullity_kronR (by rw [rightNullity_map_ringHom]; exact rightNullity_restrict hT J)
    have he := rightRank_add_rightNullity (rankKronR (h := h) (BL.map φ))
    rw [hzero, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at he
    omega
  have hBW : rightRank (rankKronR (BW.map φ) * Z) ≤ J'.card * h :=
    (rightRank_mul_le _ _).trans ((rightRank_le_card _).trans
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
  have hsyl := rightRank_add_le_mul (divisionPencilTensor φ C Y) (rankKronR (h := h) (BL.map φ))
  rw [hcomp, hBL, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsyl
  have h1 : (rightRank (divisionPencilTensor φ C Y) : ℤ) + (J.card : ℤ) * h ≤
      (rightRank (rankKronR (BW.map φ) * Z) : ℤ) + n * h := by exact_mod_cast hsyl
  have h2 : (rightRank (rankKronR (BW.map φ) * Z) : ℤ) ≤ (J'.card : ℤ) * h := by
    exact_mod_cast hBW
  unfold defect
  rw [← hJ, ← hJ']
  have h3 : ((n : ℤ) - ((J.card : ℤ) - J'.card)) * h = n * h - J.card * h + J'.card * h := by ring
  rw [h3]
  linarith

/-- Every central tensor substitution has rank at most the tuple size times the pencil rank. -/
theorem letterTensor_rank_le {ι G T : Type*} [Fintype ι] [DecidableEq ι] [Group G]
    [DivisionRing T] {n h : ℕ} {φ : E →+* S} {P : FreeProj ι G} {word : G →* S}
    (F : LetterCoefficients φ P word) (ψ : E →+* T) (C : Option ι → Matrix (Fin n) (Fin n) E)
    (Y : Option ι → Matrix (Fin h) (Fin h) T) (hY : ∀ f p q c, Commute (Y f p q) (ψ c)) :
    rightRank (divisionPencilTensor ψ C Y) ≤ rightRank (F.pencil C) * h := by
  obtain ⟨U, hU⟩ := (F.isGreatest_nullity C).1
  have he := rightRank_add_rightNullity (F.pencil C)
  have hd : (rightRank (F.pencil C) : ℤ) = n - defect C U := by
    change (rightNullity (F.pencil C) : ℤ) = defect C U at hU
    rw [Fintype.card_fin] at he
    omega
  have hbound := divisionPencilTensor_rank_bound ψ C Y hY U
  rw [← hd] at hbound
  exact_mod_cast hbound

end

end Counting
