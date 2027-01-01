module

public import SchubertCounting.Paper.CountingRankDigitExpr

/-!
# Orders of generic determinants at two costs (for the weight-change bounds)

`Δ = ∏_i det X_i` clears the denominators of a signed square at the generic matrices: `pVal B`
is a polynomial matrix with `pVal B = Δ · wVal B`, and each of its entries has group degrees
within total distance `1` of `(ℓ, …, ℓ)` (`nearDeg_pVal`). For a square of size `n` the
determinant of the flattened matrix, of size `nℓ`, has group degrees within `nℓ` of
`(nℓ², …, nℓ²)`, and so does `Δ^{nℓ}`, exactly.

At costs `a` the order of a polynomial is its least weight `∑_i a_i deg_i` (`exists_order_wtMap`),
so changing the costs from `a` to `a' = m a + ε` (`|ε_i| ≤ 1`) moves `m` times the order by at most
the distance `nℓ` (`abs_order_shift_le`). Dividing by `Δ^{nℓ}`: if the determinant order of the
square at costs `a` and `a'`, multiplied by `ℓ`, is the order of the generic determinant
(evaluation at generic matrices), the two orders satisfy `|d' - m d| ≤ n` (`abs_detOrder_sub_le`).
-/

@[expose] public section

namespace Counting

namespace CostChange

open SkewFields Matrix MvPolynomial Finset

variable {k : Type*} [Field k] {r ℓ : ℕ}

/-- `Δ` times the signed letters at the generic matrices, as polynomial matrices:
`Δ X_i` and `(∏_{j ≠ i} det X_j) adj X_i`. -/
noncomputable def sgnPoly : Fin r × Bool → Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (GVar r ℓ) k)
  | (i, true) => fun p q => genDelta * X (i, p, q)
  | (i, false) => fun p q =>
      (∏ j ∈ univ.erase i, (genPoly (k := k) (ℓ := ℓ) j).det) * (genPoly i).adjugate p q

/-- `Δ` times the value of a signed square at the generic matrices. -/
noncomputable def pVal {m n : Type*} (B : Option (Fin r × Bool) → Matrix m n k) (x : m) (y : n) :
    Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (GVar r ℓ) k) := fun p q =>
  (if p = q then C (B none x y) * genDelta else 0) + ∑ j, C (B (some j) x y) * sgnPoly j p q

private theorem alg_C (c : k) :
    algebraMap (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ) (C c) =
      algebraMap k (GenField k r ℓ) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ),
    MvPolynomial.algebraMap_eq]

private theorem algebraMap_mul_apply {T : Type*} [CommRing T] [Algebra k T] (c : k)
    (M : Matrix (Fin ℓ) (Fin ℓ) T) (p q : Fin ℓ) :
    (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) T) c * M) p q = algebraMap k T c * M p q := by
  rw [← Algebra.smul_def, Matrix.smul_apply, Algebra.smul_def]

/-- The polynomial signed pencil commutes with ring maps. -/
theorem sgnPoly_map (j : Fin r × Bool) (p q : Fin ℓ) :
    algebraMap (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ) (sgnPoly j p q) =
      algebraMap (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ) genDelta *
        sgnVal (genLetterW (k := k)) (fun i => (genMatW (k := k) i)⁻¹) j p q := by
  obtain ⟨i, _ | _⟩ := j
  · have hd := det_genMatW_ne_zero (k := k) (ℓ := ℓ) i
    rw [det_genMatW] at hd
    simp only [sgnPoly, sgnVal]
    rw [Matrix.inv_def, Ring.inverse_eq_inv', det_genMatW, Matrix.smul_apply, smul_eq_mul, genMatW,
      ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, map_apply,
      genDelta, ← Finset.mul_prod_erase univ _ (mem_univ i), map_mul, map_mul]
    field_simp
  · simp only [sgnPoly, sgnVal, genLetterW, genMatW, genPoly, map_apply, map_mul]

/-- The polynomial values commute with ring maps. -/
theorem pVal_map {m n : Type*} (B : Option (Fin r × Bool) → Matrix m n k) (x : m) (y : n) :
    (pVal B x y).map (algebraMap (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ)) =
      algebraMap (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ) genDelta • wVal (ℓ := ℓ) B x y := by
  ext p q
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, wVal, Matrix.add_apply, Matrix.sum_apply,
    algebraMap_matrix_apply, pVal, map_add, map_sum, mul_add, Finset.mul_sum]
  congr 1
  · split_ifs <;> simp [alg_C, mul_comm]
  · refine sum_congr rfl fun j _ => ?_
    rw [map_mul, sgnPoly_map, algebraMap_mul_apply, alg_C]
    ring

private theorem sum_abs_single (i : Fin r) (c : ℤ) :
    ∑ t, |(Pi.single i c : Fin r → ℤ) t| = |c| := by
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp

private theorem center_prod (i t : Fin r) :
    (∑ j ∈ univ.erase i, (ℓ • Pi.single j 1 : Fin r → ℤ)) t = if t = i then 0 else (ℓ : ℤ) := by
  rw [Finset.sum_apply]
  by_cases ht : t = i
  · subst ht
    exact (Finset.sum_eq_zero fun j hj => by
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj).symm]).trans (ite_eq_left rfl).symm
  · rw [Finset.sum_eq_single t (fun b _ hb => by simp [Pi.single_eq_of_ne' hb])
      (fun h => absurd (Finset.mem_erase.mpr ⟨ht, mem_univ t⟩) h), ite_eq_right ht]
    simp

private theorem center_adj (i t : Fin r) (q : Fin ℓ) :
    (∑ row : Fin ℓ, if row = q then 0 else (Pi.single i 1 : Fin r → ℤ)) t =
      if t = i then (ℓ : ℤ) - 1 else 0 := by
  rw [Finset.sum_apply]
  have : ∀ row : Fin ℓ, (if row = q then 0 else (Pi.single i 1 : Fin r → ℤ)) t =
      (Pi.single i 1 : Fin r → ℤ) t - if row = q then (Pi.single i 1 : Fin r → ℤ) t else 0 :=
      fun row => by
    split_ifs <;> simp
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases ht : t = i
  · subst ht; simp
  · simp [ht]

/-- Near-degree bound for the polynomial signed pencil. -/
theorem nearDeg_sgnPoly (j : Fin r × Bool) (p q : Fin ℓ) :
    NearDeg (fun _ => (ℓ : ℤ)) 1 (sgnPoly (k := k) j p q) := by
  obtain ⟨i, _ | _⟩ := j
  · have h := ((NearDeg.prod (s := univ.erase i) (d := fun j => ℓ • Pi.single j 1)
      (R := fun _ => 0) fun j _ => nearDeg_det_genPoly (k := k) (ℓ := ℓ) j).mul
      (nearDeg_adj_genPoly (k := k) i p q)).weaken (fun _ => (ℓ : ℤ))
    refine h.mono (le_of_eq ?_)
    simp only [sum_const_zero, add_zero, zero_add, Pi.add_apply, center_prod, center_adj]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · have h := (nearDeg_genDelta (k := k) (r := r) (ℓ := ℓ).mul
      (nearDeg_X (k := k) (i, p, q))).weaken (fun _ => (ℓ : ℤ))
    refine h.mono (le_of_eq ?_)
    simp only [add_zero, zero_add, Pi.add_apply, add_sub_cancel_left]
    exact (sum_abs_single i 1).trans (by simp)

/-- Near-degree bound for the polynomial values. -/
theorem nearDeg_pVal {m n : Type*} (B : Option (Fin r × Bool) → Matrix m n k) (x : m) (y : n)
    (p q : Fin ℓ) : NearDeg (fun _ => (ℓ : ℤ)) 1 (pVal B x y p q) := by
  refine NearDeg.add ?_ (NearDeg.sum fun j _ => (nearDeg_sgnPoly j p q).C_mul _)
  split_ifs
  · exact ((nearDeg_genDelta (k := k)).C_mul _).mono zero_le_one
  · exact NearDeg.zero _ _

/-- The flattened determinant has group degrees within `nℓ` of `(nℓ², …, nℓ²)`. -/
theorem nearDeg_det_pVal {n : ℕ} (B : Option (Fin r × Bool) → Matrix (Fin n) (Fin n) k) :
    NearDeg (fun _ => ((n * ℓ * ℓ : ℕ) : ℤ)) (n * ℓ : ℕ)
      (flatMat (fun x y => pVal (ℓ := ℓ) B x y)).det := by
  have := NearDeg.det (flatMat (fun x y => pVal (ℓ := ℓ) B x y)) (fun _ => fun _ => (ℓ : ℤ))
    (fun _ => 1) fun i j => nearDeg_pVal B i.1 j.1 i.2 j.2
  refine (this.congr ?_).mono (le_of_eq ?_)
  · ext t; simp [Finset.sum_apply]
  · simp

/-- `Δ^N` is homogeneous of degree `Nℓ` in every group. -/
theorem nearDeg_genDelta_pow (N : ℕ) :
    NearDeg (fun _ => ((N * ℓ : ℕ) : ℤ)) 0 (genDelta (k := k) (r := r) (ℓ := ℓ) ^ N) := by
  induction N with
  | zero =>
    rw [pow_zero, ← C_1]
    exact (nearDeg_C (k := k) (r := r) (ℓ := ℓ) 1).congr (funext fun _ => by simp)
  | succ N ih =>
    rw [pow_succ]
    refine (ih.mul nearDeg_genDelta).congr (funext fun _ => ?_) |>.mono (le_of_eq (by simp))
    simp; ring

end CostChange

end Counting
