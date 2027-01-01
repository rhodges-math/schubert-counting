module

public import SchubertCounting.Paper.CountingBitStep3Example
public import SchubertCounting.Paper.CountingBitStep3Update

/-! # Example 8.14: the blocks, orders and products

For the pencil `probeExPencil j` of Example 8.14 (`A_0 = 0`, `A_1 = [[π^j, -π^{2j}], [0, π^j]]`),
`r = 1`, `c = 2`, a tuple `T = (T_1)` with `T_1` invertible (`V = T_1⁻¹`) and the probe tuple
`S = probeTuple T e`:

* `probeEx_out_blocks`: `A(S)⁻¹_{1,2} = S_1⁻¹` and `A(S)⁻¹_{2,2} = π^{-j} S_1⁻¹`;
* `probeEx_minOrd`: their minimum entry orders are `0` and `-j`;
* `probeEx_rowColumn`: `R = (1, π^{-j})^T e^T V`, `C = V e (π^{-j}, 1)`;
* `probeEx_products`: `e_1^T R = e^T V`, `C e_2 = V e`, `C A_0 R = 0`, `C A_1 R = V E_{ee} V`;
* `probeEx_recovery`: the first block row of `A(S)⁻¹_{1,2} = S_1⁻¹` is
  `(V, -V E_{ee} V, -E_{ee} V)`, and `probeRead` returns `C A_1 R` and `C A_0 R = 0`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {n : ℕ}

local notation "alg" => algebraMap K (Laur D)

/-- The minimum entry order of `π^t V` is `t` for a nonzero matrix `V` over `K`. -/
theorem minOrd_piScale_map {p : ℕ} (t : ℤ) (V : Matrix (Fin p) (Fin p) K) (hV : V ≠ 0) :
    minOrd (piScale t (V.map alg) : Matrix (Fin p) (Fin p) (Laur D)) = t := by
  refine le_antisymm ?_ (Finset.le_inf fun q _ => ?_)
  · obtain ⟨x, y, hxy⟩ : ∃ x y, V x y ≠ 0 := by
      by_contra h
      push Not at h
      exact hV (Matrix.ext h)
    refine (minOrd_le_ordL _ x y).trans (le_of_eq ?_)
    exact ordL_piPow_alg t hxy
  · change (t : WithTop ℤ) ≤ ordL (piPow t * alg (V q.1 q.2))
    by_cases h : V q.1 q.2 = 0
    · rw [h, map_zero, mul_zero, (ordL_eq_top).mpr rfl]
      exact le_top
    · exact le_of_eq (ordL_piPow_alg t h).symm

variable (T : Fin 1 → Matrix (Fin n) (Fin n) K) (e : Fin n) (j : ℤ)

/-- **Example 8.14**: `A(S)⁻¹_{1,2} = S_1⁻¹` and `A(S)⁻¹_{2,2} = π^{-j} S_1⁻¹`. -/
theorem probeEx_out_blocks (hT : IsUnit (T 0)) :
    tupOut (probeExPencil (D := D) j) (probeTuple T e) (Pi.single 0 1) (Pi.single 1 1) =
      (Ring.inverse (probeTuple T e 0)).map alg ∧
    tupOut (probeExPencil (D := D) j) (probeTuple T e) (Pi.single 1 1) (Pi.single 1 1) =
      piScale (-j) ((Ring.inverse (probeTuple T e 0)).map alg) := by
  have hS := probeEx_inverse (D := D) j (probeTuple T e) (probeEx_probe_isUnit T e hT)
  refine ⟨Matrix.ext fun x y => ?_, Matrix.ext fun x y => ?_⟩
  · rw [tupOut, outMat_single_apply, hS]
    simp [kronLaur, probeExB]
  · rw [tupOut, outMat_single_apply, hS]
    simp [kronLaur, probeExB, piScale]

/-- **Example 8.14**: `A(S)⁻¹_{1,2} = S_1⁻¹` has minimum entry order `0` and
`A(S)⁻¹_{2,2} = π^{-j} S_1⁻¹` has minimum entry order `-j` (for `n ≥ 1`). -/
theorem probeEx_minOrd (hn : 0 < n) (hT : IsUnit (T 0)) :
    minOrd (tupOut (probeExPencil (D := D) j) (probeTuple T e) (Pi.single 0 1)
      (Pi.single 1 1)) = 0 ∧
    minOrd (tupOut (probeExPencil (D := D) j) (probeTuple T e) (Pi.single 1 1)
      (Pi.single 1 1)) = -j := by
  obtain ⟨h1, h2⟩ := probeEx_out_blocks (D := D) T e j hT
  have : Nonempty (Fin ((1 + 2) * n)) := ⟨⟨0, probe_size_pos hn⟩⟩
  have hV : Ring.inverse (probeTuple T e 0) ≠ 0 := by
    intro h
    have := Ring.mul_inverse_cancel _ (probeEx_probe_isUnit T e hT)
    rw [h, mul_zero] at this
    exact zero_ne_one this
  refine ⟨?_, ?_⟩
  · rw [h1, ← piScale_zero_eq ((Ring.inverse (probeTuple T e 0)).map alg)]
    exact_mod_cast minOrd_piScale_map 0 _ hV
  · rw [h2]
    exact minOrd_piScale_map (-j) _ hV

/-- **Example 8.14**: `R = (1, π^{-j})^T e^T T_1⁻¹` and `C = T_1⁻¹ e (π^{-j}, 1)`. -/
theorem probeEx_rowColumn (hT : IsUnit (T 0)) :
    rowBlock (probeExPencil (D := D) j) T (Pi.single 1 1) e =
      Matrix.of (fun u x => probeExB j u 1 * alg (Ring.inverse (T 0) e x)) ∧
    colBlock (probeExPencil (D := D) j) T (Pi.single 0 1) e =
      Matrix.of (fun x u => probeExB j 0 u * alg (Ring.inverse (T 0) x e)) := by
  refine ⟨Matrix.ext fun u x => ?_, Matrix.ext fun x u => ?_⟩
  · rw [rowBlock_single, probeEx_inverse j T hT]
    rfl
  · rw [colBlock_single, probeEx_inverse j T hT]
    rfl

/-- **Example 8.14**: the products (8.11): `e_1^T R = e^T T_1⁻¹`, `C e_2 = T_1⁻¹ e`,
`C A_0 R = 0` and `C A_1 R = T_1⁻¹ E_{ee} T_1⁻¹`. -/
theorem probeEx_products (hT : IsUnit (T 0)) :
    (Pi.single 0 1 ᵥ* rowBlock (probeExPencil (D := D) j) T (Pi.single 1 1) e =
      fun x => alg (Ring.inverse (T 0) e x)) ∧
    (colBlock (probeExPencil (D := D) j) T (Pi.single 0 1) e *ᵥ Pi.single 1 1 =
      fun x => alg (Ring.inverse (T 0) x e)) ∧
    (colBlock (probeExPencil (D := D) j) T (Pi.single 0 1) e * probeExPencil j none *
      rowBlock (probeExPencil (D := D) j) T (Pi.single 1 1) e : Matrix (Fin n) (Fin n) (Laur D)) =
        0 ∧
    colBlock (probeExPencil (D := D) j) T (Pi.single 0 1) e * probeExPencil j (some 0) *
      rowBlock (probeExPencil (D := D) j) T (Pi.single 1 1) e =
        (Ring.inverse (T 0) * Matrix.single e e 1 * Ring.inverse (T 0)).map alg := by
  obtain ⟨hR, hC⟩ := probeEx_rowColumn (D := D) T e j hT
  set V := Ring.inverse (T 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hR]
    funext x
    simp [vecMul, dotProduct, Pi.single_apply, probeExB]
  · rw [hC]
    funext x
    simp [mulVec, dotProduct, Pi.single_apply, probeExB]
  · simp only [probeExPencil, Option.elim, Matrix.mul_zero, Matrix.zero_mul]
  · let colV : Matrix (Fin n) (Fin 1) (Laur D) := Matrix.of fun x _ => alg (V x e)
    let rowV : Matrix (Fin 1) (Fin n) (Laur D) := Matrix.of fun _ y => alg (V e y)
    let rowB : Matrix (Fin 1) (Fin 2) (Laur D) := Matrix.of fun _ u => probeExB j 0 u
    let colB : Matrix (Fin 2) (Fin 1) (Laur D) := Matrix.of fun u _ => probeExB j u 1
    have hC' : colBlock (probeExPencil (D := D) j) T (Pi.single 0 1) e =
        (colV * rowB : Matrix (Fin n) (Fin 2) (Laur D)) := by
      rw [hC]
      refine Matrix.ext fun x u => ?_
      simp only [colV, rowB, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique,
        Finset.sum_singleton]
      exact (Algebra.commutes _ _).symm
    have hR' : rowBlock (probeExPencil (D := D) j) T (Pi.single 1 1) e =
        (colB * rowV : Matrix (Fin 2) (Fin n) (Laur D)) := by
      rw [hR]
      refine Matrix.ext fun u x => ?_
      simp [colB, rowV, Matrix.mul_apply]
    have hmid : (rowB * probeExPencil j (some 0) * colB : Matrix (Fin 1) (Fin 1) (Laur D)) =
        1 := by
      have hB : (probeExB (D := D) j * probeExA1 j * probeExB j :
          Matrix (Fin 2) (Fin 2) (Laur D)) 0 1 = 1 := by
        rw [probeExB_mul_A1, Matrix.one_mul]
        simp [probeExB]
      refine Matrix.ext fun a b => ?_
      have ha : a = 0 := Subsingleton.elim _ _
      have hb : b = 0 := Subsingleton.elim _ _
      subst ha hb
      refine Eq.trans ?_ (hB.trans (Matrix.one_apply_eq 0).symm)
      simp [rowB, colB, probeExPencil, Matrix.mul_apply]
    have hassoc : (colV * rowB * probeExPencil j (some 0) * (colB * rowV) :
        Matrix (Fin n) (Fin n) (Laur D)) =
        colV * (rowB * probeExPencil j (some 0) * colB) * rowV := by
      simp only [Matrix.mul_assoc]
    rw [hC', hR', hassoc, hmid, Matrix.mul_one]
    refine Matrix.ext fun x y => ?_
    simp [colV, rowV, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

/-- **Example 8.14**: `f(T) = A(T)⁻¹_{1,2} = T_1⁻¹`. -/
theorem probeEx_tuple_out (hT : IsUnit (T 0)) :
    tupOut (probeExPencil (D := D) j) T (Pi.single 0 1) (Pi.single 1 1) =
      (Ring.inverse (T 0)).map alg := by
  refine Matrix.ext fun x y => ?_
  rw [tupOut, outMat_single_apply, probeEx_inverse j T hT]
  simp [kronLaur, probeExB]

/-- **Example 8.14**, recovery: the first block row of `A(S)⁻¹_{1,2} = S_1⁻¹` is
`(T_1⁻¹, -T_1⁻¹ E_{ee} T_1⁻¹, -E_{ee} T_1⁻¹)` (blocks `0`, `1`, `2`); negating the second block
gives `C A_1 R` and adding `E_{ee} T_1⁻¹` to the third gives `C A_0 R = 0`. -/
theorem probeEx_recovery (hT : IsUnit (T 0)) :
    let F := tupOut (probeExPencil (D := D) j) (probeTuple T e) (Pi.single 0 1) (Pi.single 1 1)
    probeBlk F 0 0 = (Ring.inverse (T 0)).map alg ∧
    probeBlk F 0 (probeCol 0) =
      -(Ring.inverse (T 0) * Matrix.single e e 1 * Ring.inverse (T 0)).map alg ∧
    probeBlk F 0 (Fin.last 2) = -(Matrix.single e e 1 * Ring.inverse (T 0)).map alg ∧
    probeRead e F (some 0) =
      (Ring.inverse (T 0) * Matrix.single e e 1 * Ring.inverse (T 0)).map alg ∧
    probeRead e F none = 0 := by
  intro F
  have hA := (probeEx_isUnit_iff (D := D) j T).mpr hT
  obtain ⟨hdiag, hlet, hlast, -, -, hread⟩ := (probe_recovery (probeExPencil j) T e).2 hA
    (Pi.single 0 1) (Pi.single 1 1)
  obtain ⟨-, -, h0, h1⟩ := probeEx_products (D := D) T e j hT
  have hfT := probeEx_tuple_out (D := D) T j hT
  refine ⟨by rw [hdiag, hfT], by rw [hlet, h1], ?_, by rw [← hread, h1], by rw [← hread, h0]⟩
  rw [hlast, h0, hfT, zero_sub]
  congr 1
  refine Matrix.ext fun x y => ?_
  simp [Matrix.mul_apply, Matrix.single_apply, apply_ite alg]

end

end Counting.BitStep
