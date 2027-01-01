module

public import SchubertCounting.Paper.CountingCyclicKernelValuation
public import SchubertCounting.Paper.CountingDetOrderLemma
public import SchubertCounting.Paper.CountingRankSecondMove
public import SchubertCounting.Paper.CountingRankRoundBlocks
public import SchubertCounting.Paper.CountingRankSecondCentral

/-! # The rank of the deformation at `z = 1` and over `E(z)` ((7.28), (7.31), (7.32))

Let `H_0, …, H_{ℓ-1}` be `k × b_c` matrices over `K` (`k = m + 1`, the text's `b_r`) with
`A_rect(H)` injective over `E₀`, and let `Q_i(z)` be the cyclic deformations of `(H_i 0)`
(`foldedPadded`).

* `cycKernel_bound` is (7.28): `A_sq(1)` has rank `a b_c`, so its kernel has dimension
  `a(k - b_c) < k` when `a ≤ s` and `s(k - b_c) < k`. Injectivity passes from `E₀` to `E` through
  a left inverse; appending zero columns and conjugating by `Id_a ⊗ V_α` preserve the rank.
* `cycRank_comparison` is (7.31): `rank A_sq(z) ≥ rank A_sq(1)` over `E(z)`, hence (7.32)
  `dim ker A_sq(z) ≤ dim ker A_sq(1)` (`cycNullity_bound`). An invertible
  square of `A_sq(1)` of size `rank A_sq(1)` lifts to an integral square of `A_sq(z)` for
  `ord_{z-1}` with invertible reduction, which has determinant order zero by Lemma 7.25 and is
  therefore invertible.
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Polynomial SkewFields

noncomputable section

attribute [local instance] sqFracDivisionRing

section Compare

variable {E : Type*} [DivisionRing E]

private theorem cycUnit_rank {r : ℕ} {S : Matrix (Fin r) (Fin r) E} (hS : IsUnit S) :
    rightRank S = r := by
  have h := rightRank_add_rightNullity S
  rw [(isUnit_iff_rightNullity_eq_zero S).mp hS, add_zero, Fintype.card_fin] at h
  exact h

private theorem cycExists_unit_square {n n' : Type*} [Fintype n] [Fintype n']
    (B : Matrix n n' E) :
    ∃ (I : Fin (rightRank B) → n) (J : Fin (rightRank B) → n'), IsUnit (B.submatrix I J) := by
  classical
  obtain ⟨J, -, hJ⟩ := exists_cols B (le_refl (rightRank B))
  obtain ⟨G, hG⟩ := exists_leftInv (B.submatrix id J) hJ
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hG' : G.submatrix id e * B.submatrix e J = 1 := by
    rw [← hG]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    exact Equiv.sum_comp e fun x => G i x * B x (J j)
  obtain ⟨I, hI⟩ := exists_rows_isUnit (B.submatrix e J) (G.submatrix id e) hG'
  exact ⟨e ∘ I, J, by simpa using hI⟩

/-- **(7.31).** For a matrix `B(z)` over `E[z]` with entries of degree at most one,
`rank B(z) ≥ rank B(1)`, the rank of `B(z)` taken over `E(z)`. -/
theorem cycRank_comparison {n n' : Type*} [Fintype n] [Fintype n']
    (B : Matrix n n' E[X]) (hB : ∀ p q, (B p q).natDegree ≤ 1) :
    rightRank (B.map fun f => f.eval 1) ≤ rightRank (B.map (cycFrac E)) := by
  classical
  let ν := cycOrdOne E
  obtain ⟨I, J, hU⟩ := cycExists_unit_square (B.map fun f => f.eval 1)
  let S : Matrix (Fin _) (Fin _) ν.toValuation.integer := fun i j =>
    ⟨cycFrac E (B (I i) (J j)), (cycOrdOne_frac _ (hB _ _)).1⟩
  let c : E →+* ν.toValuation.integer :=
    (foldedFractionConst (ι := Unit)).codRestrict ν.toValuation.integer fun x => by
      change 0 ≤ ν (foldedFractionConst x)
      rw [cycOrdOne_const]
      exact cycTrivVal_nonneg x
  have hRed : S.map (divisionRingReduce ν) =
      ((B.map fun f => f.eval 1).submatrix I J).map ((divisionRingReduce ν).comp c) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.map_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub,
      divisionRingReduce_eq_zero_iff]
    exact (cycOrdOne_frac _ (hB _ _)).2
  have hRedUnit : IsUnit (S.map (divisionRingReduce ν)) := by
    rw [hRed]
    exact hU.map ((divisionRingReduce ν).comp c).mapMatrix
  have hOrd := ((det_order ν (S.map ν.toValuation.integer.subtype) 1).2 S rfl).2.mpr hRedUnit
  have hSU : IsUnit (S.map ν.toValuation.integer.subtype) := by
    by_contra h
    rw [(divisionRingDetOrder_eq_top_iff ν _).mpr h] at hOrd
    exact WithTop.top_ne_zero hOrd
  have hS : S.map ν.toValuation.integer.subtype = (B.map (cycFrac E)).submatrix I J := rfl
  calc rightRank (B.map fun f => f.eval 1) = _ := (cycUnit_rank hU).symm.trans rfl
    _ = rightRank ((B.map (cycFrac E)).submatrix I J) := by
      rw [cycUnit_rank hU, ← hS, cycUnit_rank hSU]
    _ ≤ rightRank (B.map (cycFrac E)) := rightRank_submatrix_le _ _ _

/-- **(7.32).** For a matrix `B(z)` over `E[z]` with entries of degree at most one,
`dim ker B(z) ≤ dim ker B(1)`, the kernel of `B(z)` taken over `E(z)`. -/
theorem cycNullity_bound {n n' : Type*} [Fintype n] [Fintype n']
    (B : Matrix n n' E[X]) (hB : ∀ p q, (B p q).natDegree ≤ 1) :
    rightNullity (B.map (cycFrac E)) ≤ rightNullity (B.map fun f => f.eval 1) := by
  have h1 := rightRank_add_rightNullity (B.map (cycFrac E))
  have h2 := rightRank_add_rightNullity (B.map fun f => f.eval 1)
  have h3 := cycRank_comparison B hB
  omega

end Compare

variable {K L M E₀ E : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M]
  [DivisionRing E₀] [Algebra K E₀] [DivisionRing E] [Algebra K E] [Algebra L E] [Algebra M E]
  [IsScalarTower K L E] [IsScalarTower L M E] {m l a b s : ℕ}

/-- Evaluation at the central element `1` is evaluation of polynomials at `1`. -/
theorem cycAt_one (f : E[X]) : cycAt E (1 : M) f = f.eval 1 := by
  change eval₂ (RingHom.id E) (algebraMap M E 1) f = eval₂ (RingHom.id E) 1 f
  rw [map_one]

private theorem cycRect_injective (g : E₀ →+* E)
    (hg : ∀ x : K, g (algebraMap K E₀ x) = algebraMap K E x)
    (A : Fin l → Matrix (Fin a) (Fin a) E₀) (H : Fin l → Matrix (Fin (m + 1)) (Fin b) K)
    (hH : Function.Injective (mulVecRight (foldedTensor A H))) :
    Function.Injective (mulVecRight (foldedTensor (fun i => (A i).map g) H)) := by
  classical
  obtain ⟨G, hG⟩ := exists_leftInv (foldedTensor A H) fun v hv =>
    hH (by rw [mulVecRight_apply, hv, map_zero])
  have hMap : (foldedTensor A H).map g = foldedTensor (fun i => (A i).map g) H := by
    refine Matrix.ext fun p q => ?_
    simp [foldedTensor, map_sum, hg]
  have hG' : G.map g * foldedTensor (fun i => (A i).map g) H = 1 := by
    rw [← hMap, ← Matrix.map_mul, hG, Matrix.map_one _ (map_zero g) (map_one g)]
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  rw [mulVecRight_apply] at hv
  rw [← Matrix.one_mulVec v, ← hG', ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

private theorem cycPadded_factor (A : Fin l → Matrix (Fin a) (Fin a) E)
    (H : Fin l → Matrix (Fin (m + 1)) (Fin b) K) :
    tensMat A (fun i => foldedPadded (H i)) = foldedTensor A H *
      (Matrix.of fun (x : Fin a × Fin b) (y : Fin a × Fin (m + 1)) =>
        if x.1 = y.1 ∧ x.2.val = y.2.val then (1 : E) else 0) := by
  classical
  refine Matrix.ext fun ⟨r, j⟩ ⟨r', q⟩ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single r']
  · by_cases hq : q.val < b
    · rw [Finset.sum_eq_single ⟨q.val, hq⟩]
      · simp [tensMat, foldedTensor, foldedPadded, hq]
      · intro x _ hx
        rw [ite_eq_right (fun h => hx (Fin.ext h.2)), mul_zero]
      · simp
    · rw [Finset.sum_eq_zero fun (x : Fin b) _ => by
        rw [ite_eq_right (fun (h : r' = r' ∧ x.val = q.val) => hq (h.2 ▸ x.isLt)), mul_zero]]
      simp [tensMat, foldedPadded, hq]
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by rw [ite_eq_right (fun h => hx h.1), mul_zero]
  · simp

/-- **(7.28).** If `A_rect(H)` is injective over `E₀`, then `A_sq(1)` has rank `a b_c` over `E`,
so `dim ker A_sq(1) = a(k - b_c)`; and `a(k - b_c) < k` when `a ≤ s` and `s(k - b_c) < k`. -/
theorem cycKernel_bound (σ : L ≃ₐ[K] L) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (g : E₀ →+* E) (hg : ∀ x : K, g (algebraMap K E₀ x) = algebraMap K E x)
    (A : Fin l → Matrix (Fin a) (Fin a) E₀) (ha : a ≤ s) (hb : b ≤ m + 1)
    (hgap : s * (m + 1 - b) < m + 1) (H : Fin l → Matrix (Fin (m + 1)) (Fin b) K)
    (hH : Function.Injective (mulVecRight (foldedTensor A H))) :
    rightRank ((cycSquare σ α (fun i => foldedPadded (H i)) g A).map (cycAt E (1 : M))) =
        a * b ∧
      rightNullity ((cycSquare σ α (fun i => foldedPadded (H i)) g A).map (cycAt E (1 : M))) =
        a * (m + 1 - b) ∧
      a * (m + 1 - b) < m + 1 := by
  let A' := fun i => (A i).map g
  let Y := fun i => foldedPadded (H i)
  have hOne : (cycSquare σ α Y g A).map (cycAt E (1 : M)) =
      tensMat A' fun i => foldedConjugate σ α (Y i) := by
    rw [cycSquare_at]
    refine Matrix.ext fun p q => ?_
    simp only [tensMat, cycDeform, Matrix.map_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [IsScalarTower.algebraMap_apply L M E]
    congr 1
    split_ifs <;> simp
  have hRank : rightRank (tensMat A' fun i => foldedConjugate σ α (Y i)) = a * b := by
    rw [foldedConjugate_rank σ α hα A' Y]
    refine le_antisymm ?_ (foldedPadded_rank_of_injective A' H hb
      (cycRect_injective g hg A H hH))
    rw [cycPadded_factor A' H]
    refine (rightRank_mul_le _ _).trans ((rightRank_le_card _).trans ?_)
    simp
  have hSum := rightRank_add_rightNullity (tensMat A' fun i => foldedConjugate σ α (Y i))
  rw [hRank, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hSum
  have hlt : a * (m + 1 - b) < m + 1 := (Nat.mul_le_mul_right _ ha).trans_lt hgap
  refine ⟨by rw [hOne, hRank], ?_, hlt⟩
  rw [hOne, Nat.mul_sub]
  omega

end

end Counting
