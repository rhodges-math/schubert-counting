module

public import SchubertCounting.Paper.CountingFixedJoinProductXReindex
public import SchubertCounting.Paper.CountingFixedJoinProductWitnessBlocks

/-! # Reindexing the two specialized witness equations into the scalar coefficient system -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {E : Type} [Field E] {ι κ : Type*} {s hX hY : ℕ}

/-- Enumerate the old coefficient state and the passive coordinate as the state of a
fixed-passive scalar section. -/
def passiveStateIndex (y : JoinPoint κ) : Fin s × Fin (y.size hY) ≃ Fin (s * y.size hY) :=
  (Equiv.prodCongr (Equiv.refl _) (y.finIndex hY)).trans (productYStateIndex y).symm

private theorem rankKronR_rowPick {m n : Type*} [DecidableEq m] {h : ℕ} (I : n → m) :
    rankKronR (h := h) (rowPick I : Matrix n m (Laur E)) =
      rowPick (fun i : n × Fin h => (I i.1, i.2)) := by
  refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  by_cases hij : I i = j <;> by_cases hab : a = b <;>
      simp [rankKronR, rowPick, Prod.ext_iff, hij, hab]

private theorem rankKronR_colPick {m n : Type*} [DecidableEq m] {h : ℕ} (I : n → m) :
    rankKronR (h := h) (rowPick I : Matrix n m (Laur E)).transpose =
      (rowPick (fun i : n × Fin h => (I i.1, i.2))).transpose := by
  refine Matrix.ext fun ⟨j, b⟩ ⟨i, a⟩ => ?_
  by_cases hij : I i = j <;> by_cases hab : a = b <;>
    simp [rankKronR, rowPick, Prod.ext_iff, hij, hab, Ne.symm]

private theorem passiveSlice_comp (x : JoinPoint ι) (y : JoinPoint κ) (a : x.Index hX) :
    (passiveSectionIndex (s := s) x y ∘ fun i : Fin s × Fin (y.size hY) => ((i.1, a), i.2)) =
      fun i => (passiveStateIndex y i, a) := rfl

/-- A block row of the right inverse output in the passive tensor order is the
corresponding slice in the solver's grouped scalar state coordinates. -/
theorem passiveRightSlice_reindex
    (x : JoinPoint ι) (y : JoinPoint κ) (a : x.Index hX)
    (A : Matrix (Fin (s * y.size hY) × x.Index hX) (Fin (s * y.size hY) × x.Index hX) (Laur E))
    (v : Fin s → Laur E) :
    rankKronR (h := y.size hY) (rowPick (fun i : Fin s => (i, a))) *
        A.submatrix (passiveSectionIndex x y) (passiveSectionIndex x y) *
        rankKronR (h := y.size hY) (repeatCol (α := x.Index hX) v) =
      (A * passiveEndpointRight (fun c => productYEnd y c v)).submatrix
        (fun i => (passiveStateIndex y i, a)) (Equiv.prodCongr (Equiv.refl _) (y.finIndex hY)) := by
  rw [Matrix.mul_assoc, rankKronR_rowPick, ← passiveEndpointRight_reindex v x y,
      Matrix.submatrix_mul_equiv,
    rowPick_mul, Matrix.submatrix_submatrix, passiveSlice_comp, Function.comp_id]

/-- A block column of the left inverse output in the passive tensor order is the
corresponding slice in the solver's grouped scalar state coordinates. -/
theorem passiveLeftSlice_reindex
    (x : JoinPoint ι) (y : JoinPoint κ) (a : x.Index hX)
    (A : Matrix (Fin (s * y.size hY) × x.Index hX) (Fin (s * y.size hY) × x.Index hX) (Laur E))
    (u : Fin s → Laur E) :
    rankKronR (h := y.size hY) (repeatRow (α := x.Index hX) u) *
        A.submatrix (passiveSectionIndex x y) (passiveSectionIndex x y) *
        rankKronR (h := y.size hY) (rowPick (fun i : Fin s => (i, a))).transpose =
      (passiveEndpointLeft (fun c => productYEnd y c u) * A).submatrix
        (Equiv.prodCongr (Equiv.refl _) (y.finIndex hY)) (fun j => (passiveStateIndex y j, a)) := by
  rw [rankKronR_colPick, ← passiveEndpointLeft_reindex u x y, Matrix.submatrix_mul_equiv,
    mul_rowPick_transpose, Matrix.submatrix_submatrix, Function.comp_id, passiveSlice_comp]

/-- The scalar block on the first-list right factor is the selected slice at the base
copy, with all passive columns retained. -/
theorem passiveRightBlock_eq
    (y : JoinPoint κ) (e : Fin hX)
    (J : Matrix (Fin (s * y.size hY) × Fin hX) (Fin (s * y.size hY) × Fin hX) (Laur E))
    (v : Fin s → Laur E) :
    passiveRightBlock (fun c => rightSlice e (J * repeatCol (productYEnd y c v))) =
      (J * passiveEndpointRight (fun c => productYEnd y c v)).submatrix (fun i => (i, e)) id := by
  refine Matrix.ext fun i j => ?_
  rfl

/-- The scalar block on the first-list left factor is the selected slice at the base
copy, with all passive rows retained. -/
theorem passiveLeftBlock_eq
    (y : JoinPoint κ) (e : Fin hX)
    (J : Matrix (Fin (s * y.size hY) × Fin hX) (Fin (s * y.size hY) × Fin hX) (Laur E))
    (u : Fin s → Laur E) :
    passiveLeftBlock (fun a => leftSlice e (repeatRow (productYEnd y a u) * J)) =
      (passiveEndpointLeft (fun a => productYEnd y a u) * J).submatrix id (fun j => (j, e)) := by
  refine Matrix.ext fun i j => ?_
  rfl


/-- The identity embedding of Laurent coefficients acts entrywise as the identity. -/
theorem matrix_mapL_id {m n : Type*} (M : Matrix m n (Laur E)) :
    M.map (mapL (RingHom.id E)) = M := by
  refine Matrix.ext fun i j => laur_ext fun a => ?_
  exact coeffL_mapL (φ := RingHom.id E) (M i j) a

/-- The scale on an endpoint is copied to every passive coefficient block. -/
theorem rankKronR_piScale_endpoint {m n : Type*} {h : ℕ} (b : ℤ) (M : Matrix m n (Laur E)) :
    rankKronR (h := h) (piScale b M) = piScale b (rankKronR M) := by
  refine Matrix.ext fun i j => ?_
  simp only [rankKronR, piScale, Matrix.of_apply]
  split_ifs <;> simp

/-- A central scale commutes with a rectangular contraction on its right. -/
theorem piScale_mul_endpoint {D : Type} [DivisionRing D] {m n p : Type*} [Fintype n] (b : ℤ)
    (M : Matrix m n (Laur D)) (N : Matrix n p (Laur D)) :
    piScale b M * N = piScale b (M * N) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

/-- A Laurent coefficient solve in enumerated rows, states, and outputs gives the same
integral right solve on the original indices. -/
theorem integral_right_solve_of_reindex {p n q p' n' q' : Type*} [Fintype n] [Fintype n']
    (M : Matrix p n (Laur E)) (Z : Matrix p q (Laur E))
    (eP : p' ≃ p) (eN : n' ≃ n) (eQ : q' ≃ q)
    (W : Matrix n' q' (Laur E)) (hInt : IsIntMat W)
    (h : M.submatrix eP eN * W = Z.submatrix eP eQ) :
    ∃ W' : Matrix n q (Laur E), IsIntMat W' ∧ M * W' = Z := by
  refine ⟨W.submatrix eN.symm eQ.symm, fun i j => hInt (eN.symm i) (eQ.symm j), ?_⟩
  have he := congrArg (fun M : Matrix p' q' (Laur E) => M.submatrix eP.symm eQ.symm) h
  rw [← Matrix.submatrix_mul_equiv _ _ eP.symm eN.symm eQ.symm] at he
  have hM : (M.submatrix eP eN).submatrix eP.symm eN.symm = M :=
    Matrix.ext fun i j => by simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  have hZ : (Z.submatrix eP eQ).submatrix eP.symm eQ.symm = Z :=
    Matrix.ext fun i j => by simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rwa [hM, hZ] at he

/-- A Laurent coefficient solve in enumerated rows, states, and outputs gives the same
integral left solve on the original indices. -/
theorem integral_left_solve_of_reindex {p n q p' n' q' : Type*} [Fintype n] [Fintype n']
    (M : Matrix n q (Laur E)) (Z : Matrix p q (Laur E))
    (eP : p' ≃ p) (eN : n' ≃ n) (eQ : q' ≃ q)
    (W : Matrix p' n' (Laur E)) (hInt : IsIntMat W)
    (h : W * M.submatrix eN eQ = Z.submatrix eP eQ) :
    ∃ W' : Matrix p n (Laur E), IsIntMat W' ∧ W' * M = Z := by
  refine ⟨W.submatrix eP.symm eN.symm, fun i j => hInt (eP.symm i) (eN.symm j), ?_⟩
  have he := congrArg (fun M : Matrix p' q' (Laur E) => M.submatrix eP.symm eQ.symm) h
  rw [← Matrix.submatrix_mul_equiv _ _ eP.symm eN.symm eQ.symm] at he
  have hM : (M.submatrix eN eQ).submatrix eN.symm eQ.symm = M :=
    Matrix.ext fun i j => by simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  have hZ : (Z.submatrix eP eQ).submatrix eP.symm eQ.symm = Z :=
    Matrix.ext fun i j => by simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rwa [hM, hZ] at he

end Counting.FixedJoin
