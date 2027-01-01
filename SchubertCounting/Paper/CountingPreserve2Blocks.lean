module

public import SchubertCounting.Paper.CountingPreserve2Basis

/-! # Block bases for the proof of Proposition 7.48

For a pencil of size `b + 1`, the proof of Proposition 7.48 changes bases in the first `b`
domain coordinates and in the last `b` codomain coordinates.

* `diagLast M = diag(M, 1)` and `diagFirst M = diag(1, M)`; they fix the last domain coordinate
  and the first codomain coordinate;
* `extLast` embeds `𝔅^b` as the first `b` coordinates of `𝔅^{b+1}` (`𝒰 ↦ 𝒰 ⊕ 0`), and
  `dropFirst` forgets the first coordinate (`𝔅 ⊕ 𝒲` is the preimage of `𝒲`);
* `not_shrunk_of_isUnit`: a pencil over `𝔅` invertible at `T` has no shrunk subspace
  (Lemma 7.2 for the tuple `(Id, T_1, …, T_{m₀-1})`);
* `enlarge_of_adapted`: the scaling of (7.46) in bases adapted to a subspace `𝒰` and a
  subspace containing `∑_i N̄_i 𝒰`, which keeps the coefficients integral.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields FixedJoin

noncomputable section

section Diag

variable {X : Type*} {b : ℕ}

/-- `diag(M, 1)`: `M` on the first `b` coordinates and `1` on the last one. -/
def diagLast [Zero X] [One X] (M : Matrix (Fin b) (Fin b) X) :
    Matrix (Fin (b + 1)) (Fin (b + 1)) X :=
  Matrix.of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
    (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i

/-- `diag(1, M)`: `1` on the first coordinate and `M` on the last `b` ones. -/
def diagFirst [Zero X] [One X] (M : Matrix (Fin b) (Fin b) X) :
    Matrix (Fin (b + 1)) (Fin (b + 1)) X :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

variable [Zero X] [One X] (M : Matrix (Fin b) (Fin b) X)

/-- The `M` block of `diag(M, 1)`. -/
@[simp] theorem diagLast_cc (i j : Fin b) : diagLast M i.castSucc j.castSucc = M i j := by
  simp [diagLast]
/-- An off-diagonal entry of `diag(M, 1)`. -/
@[simp] theorem diagLast_cl (i : Fin b) : diagLast M i.castSucc (Fin.last b) = 0 := by
  simp [diagLast]
/-- An off-diagonal entry of `diag(M, 1)`. -/
@[simp] theorem diagLast_lc (j : Fin b) : diagLast M (Fin.last b) j.castSucc = 0 := by
  simp [diagLast]
/-- The last diagonal entry of `diag(M, 1)`. -/
@[simp] theorem diagLast_ll : diagLast M (Fin.last b) (Fin.last b) = 1 := by
  simp [diagLast]
/-- The `M` block of `diag(1, M)`. -/
@[simp] theorem diagFirst_ss (i j : Fin b) : diagFirst M i.succ j.succ = M i j := by
  simp [diagFirst]
/-- An off-diagonal entry of `diag(1, M)`. -/
@[simp] theorem diagFirst_s0 (i : Fin b) : diagFirst M i.succ 0 = 0 := by
  simp [diagFirst]
/-- An off-diagonal entry of `diag(1, M)`. -/
@[simp] theorem diagFirst_0s (j : Fin b) : diagFirst M 0 j.succ = 0 := by
  simp [diagFirst]
/-- The first diagonal entry of `diag(1, M)`. -/
@[simp] theorem diagFirst_00 : diagFirst M 0 0 = 1 := by
  simp [diagFirst]

end Diag

section DiagMul

variable {X : Type*} [Semiring X] {b : ℕ}

/-- `diag(M, 1) diag(M', 1) = diag(M M', 1)` and `diag(1, 1) = 1`. -/
theorem diagLast_mul_one (M M' : Matrix (Fin b) (Fin b) X) :
    diagLast M * diagLast M' = diagLast (M * M') ∧
      diagLast (1 : Matrix (Fin b) (Fin b) X) = 1 := by
  constructor
  · refine Matrix.ext fun i j => ?_
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · refine Matrix.ext fun i j => ?_
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

/-- `diag(1, M) diag(1, M') = diag(1, M M')` and `diag(1, 1) = 1`. -/
theorem diagFirst_mul_one (M M' : Matrix (Fin b) (Fin b) X) :
    diagFirst M * diagFirst M' = diagFirst (M * M') ∧
      diagFirst (1 : Matrix (Fin b) (Fin b) X) = 1 := by
  constructor
  · refine Matrix.ext fun i j => ?_
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · refine Matrix.ext fun i j => ?_
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

end DiagMul

section Sub

variable {R : Type*} [DivisionRing R] {b : ℕ}

/-- The inclusion of `𝔅^b` as the first `b` coordinates of `𝔅^{b+1}`. -/
def extLast : Matrix (Fin (b + 1)) (Fin b) R :=
  Matrix.of fun i j => if i = j.castSucc then 1 else 0

/-- The projection of `𝔅^{b+1}` onto its last `b` coordinates. -/
def dropFirst : Matrix (Fin b) (Fin (b + 1)) R :=
  Matrix.of fun k l => if l = k.succ then 1 else 0

/-- The first `b` coordinates of `x ⊕ 0`. -/
@[simp] theorem extLast_mulVec_castSucc (x : Fin b → R) (i : Fin b) :
    (extLast *ᵥ x) i.castSucc = x i := by
  simp [extLast, Matrix.mulVec, dotProduct, Fin.castSucc_inj]

/-- The last coordinate of `x ⊕ 0`. -/
@[simp] theorem extLast_mulVec_last (x : Fin b → R) : (extLast *ᵥ x) (Fin.last b) = 0 := by
  simp [extLast, Matrix.mulVec, dotProduct, (Fin.castSucc_ne_last _).symm]

/-- The coordinates of the projection to the last `b` coordinates. -/
@[simp] theorem dropFirst_mulVec (y : Fin (b + 1) → R) (k : Fin b) :
    (dropFirst *ᵥ y) k = y k.succ := by
  simp [dropFirst, Matrix.mulVec, dotProduct]

/-- The inclusion `extLast` is injective. -/
theorem extLast_injective :
    Function.Injective (mulVecRight (extLast : Matrix (Fin (b + 1)) (Fin b) R)) := by
  intro x y h
  funext i
  have := congrFun h i.castSucc
  simpa [mulVecRight_apply] using this

end Sub

section Shrunk

variable {K R : Type*} [Field K] [DivisionRing R] [Algebra K R] {m n c : ℕ}

/-- **No shrunk subspaces at an invertible evaluation** (Lemma 7.2 for the square tuple
`(Id, T_1, …, T_{m₀-1})`): if `C(T)` is invertible and `T` is nonempty, then
`dim 𝒰 ≤ dim ∑_i C_i 𝒰` for every right subspace `𝒰`. -/
theorem not_shrunk_of_isUnit {T : Fin m → Matrix (Fin n) (Fin n) K} (hn : 0 < n)
    {C : Option (Fin m) → Matrix (Fin c) (Fin c) R} (hC : IsUnit (tensMat C (optLetter T)))
    (U : Submodule Rᵐᵒᵖ (Fin c → R)) : finrank Rᵐᵒᵖ U ≤ finrank Rᵐᵒᵖ (imgSum C U) := by
  have hr := divisionPencilTensor_rank_bound (RingHom.id R) C
    (fun j => (optLetter T j).map (algebraMap K R)) (algebraMap_commute T) U
  rw [← tensMat_eq_tensor] at hr
  have hnull := (isUnit_iff_rightNullity_eq_zero _).mp hC
  have hs := rightRank_add_rightNullity (tensMat C (optLetter T))
  rw [hnull, add_zero, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hs
  rw [hs, defect] at hr
  push_cast at hr
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  by_contra hlt
  have hlt' : (finrank Rᵐᵒᵖ (imgSum C U) : ℤ) + 1 ≤ finrank Rᵐᵒᵖ U := by
    exact_mod_cast lt_of_not_ge hlt
  nlinarith

end Shrunk

section Enlarge

variable {D : Type*} [DivisionRing D] {c : ℕ}

/-- `orddet diag(π^{[j ∈ J]}) = |J|`. -/
theorem isOrdDet_dropDiag_one (J : Finset (Fin c)) :
    IsOrdDet (dropDiag (D := D) J 1) J.card := by
  refine ⟨1, 1, fun j => if j ∈ J then 1 else 0, isIntUnit_one, isIntUnit_one, by
    rw [Matrix.one_mul, Matrix.mul_one]; rfl, ?_⟩
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **The scaling (7.46) in adapted bases.** Let `T` be invertible over `𝔅` with columns
`T_j ∈ 𝒰` for `j ∈ J`, and let `T'` be invertible with inverse `T'⁻¹` such that every vector of
a subspace `𝒲 ⊇ ∑_i \overline{A_i} 𝒰` is `T' u` with `u` supported on `J'`. Then
`diag(π^{[j ∈ J']}) T'⁻¹ A_i T diag(π^{-[j ∈ J]})` is integral for every integral `A_i`. -/
theorem enlarge_of_adapted {ι : Type*} (A : ι → Matrix (Fin c) (Fin c) (Laur D))
    (hA : ∀ i, IsIntMat (A i)) {L W : Submodule Dᵐᵒᵖ (Fin c → D)}
    (hLW : ∀ i, ∀ x ∈ L, redMat (A i) *ᵥ x ∈ W) {T T' Ti' : Matrix (Fin c) (Fin c) D}
    {J J' : Finset (Fin c)} (hTJ : ∀ j ∈ J, (fun i => T i j) ∈ L)
    (hW : ∀ x ∈ W, ∃ u : Fin c → D, (∀ j ∉ J', u j = 0) ∧ x = T' *ᵥ u) (h2' : Ti' * T' = 1)
    (i : ι) :
    IsIntMat (dropDiag J' 1 * rankLiftMat Ti' * A i * (rankLiftMat T * dropDiag J (-1))) := by
  classical
  let N := rankLiftMat Ti' * A i * rankLiftMat T
  have hN : IsIntMat N := isIntMat_mul (isIntMat_mul (isIntMat_liftMat _) (hA i))
    (isIntMat_liftMat _)
  have hred : redMat N = Ti' * redMat (A i) * T := by
    rw [redMat_mul (isIntMat_mul (isIntMat_liftMat _) (hA i)) (isIntMat_liftMat _),
      redMat_mul (isIntMat_liftMat _) (hA i), redMat_liftMat, redMat_liftMat]
  have e : dropDiag J' 1 * rankLiftMat Ti' * A i * (rankLiftMat T * dropDiag J (-1)) =
      dropDiag J' 1 * N * dropDiag J (-1) := by
    simp only [N, Matrix.mul_assoc]
  rw [e]
  intro k l
  rw [dropDiag, dropDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hl : l ∈ J
  · rw [ite_eq_left hl]
    by_cases hk : k ∈ J'
    · rw [ite_eq_left hk, mul_assoc, piPow_comm 1, mul_assoc, piPow_mul]
      simpa [piPow_zero] using hN k l
    · rw [ite_eq_right hk, piPow_zero, one_mul]
      refine isIntL_mul_piPow_neg_one (hN k l) ?_
      have hmem := hLW i _ (hTJ l hl)
      obtain ⟨u, hu, hue⟩ := hW _ hmem
      have : redL (N k l) = (Ti' *ᵥ (redMat (A i) *ᵥ fun k => T k l)) k := by
        change redMat N k l = _
        rw [hred, Matrix.mulVec_mulVec]
        rfl
      rw [this, hue, Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
      exact hu k hk
  · rw [ite_eq_right hl, piPow_zero, mul_one]
    split_ifs
    · exact isIntL_mul (isIntL_piPow (by norm_num)) (hN k l)
    · rw [piPow_zero, one_mul]
      exact hN k l

end Enlarge

end

end Counting.Preserve
