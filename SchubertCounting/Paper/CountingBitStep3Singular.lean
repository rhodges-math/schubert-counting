module

public import SchubertCounting.Paper.CountingBitStep3ExampleRead

/-! # Example 8.26: a singular congruence that determines the updated block

For the pencil `probeExPencil j` of Example 8.14, `r = 1`, `c = 2`, `ε = (0, 1)` (`probeExEps`)
and `b = 2`, at a tuple `T = (T_1)` with `T_1` invertible (`V = T_1⁻¹`), the probe tuple
`S = probeTuple T e` and `W = S_1⁻¹`:

* `probeExS_vanish`: for `0 ≤ k ≤ j`, both `A_0` and `A_1` vanish modulo `π^k`;
* `probeExS_output`, `probeExS_minOrd`: `A_ε(S)⁻¹_{1,2} = π^{-1} W`, so
  `π^4 A_ε(S)⁻¹_{1,2} = π^3 W` and the updated block has minimum entry order `-1`;
* `probeExS_system`: the congruence (8.24) reads
  `(π V E_{ee} V ⊗ S_1) x ≡ π^2 (V e ⊗ Id_p)`, with output multiplier `π^2 (e^T V ⊗ Id_p)`;
* `probeExS_singular`: for `n ≥ 2` its coefficient matrix is singular;
* `probeExS_solution`: `x = π (T_1 e ⊗ W)` is an integral solution;
* `probeExS_every`: every integral solution gives `π^2 (e^T V ⊗ Id_p) x ≡ π^3 W (mod π^k)`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {n : ℕ}

local notation "alg" => algebraMap K (Laur D)

/-- The exponent vector `ε = (0, 1)` of Example 8.26: keep `A_0`, replace `A_1` by `π A_1`. -/
def probeExEps : Option (Fin 1) → Bool := fun i => i.isSome

/-- **Example 8.26**: `A_ε(Z) = π A_1 ⊗ Z_1`. -/
theorem probeExS_eval {p : ℕ} (j : ℤ) (Z : Fin 1 → Matrix (Fin p) (Fin p) K) :
    tensMat (bitPencil probeExEps (probeExPencil (D := D) j)) (optLetter Z) =
      kronLaur (piScale 1 (probeExA1 j)) (Z 0) := by
  refine Matrix.ext fun x y => ?_
  simp [tensMat, kronLaur, probeExPencil, optLetter, bitPencil, probeExEps, piScale]

/-- **Example 8.26**: `A_ε(Z)⁻¹ = π^{-1} A(Z)⁻¹` when `Z_1` is invertible. -/
theorem probeExS_inverse {p : ℕ} (j : ℤ) (Z : Fin 1 → Matrix (Fin p) (Fin p) K)
    (hZ : IsUnit (Z 0)) :
    Ring.inverse (tensMat (bitPencil probeExEps (probeExPencil (D := D) j)) (optLetter Z)) =
      kronLaur (piScale (-1) (probeExB j)) (Ring.inverse (Z 0)) := by
  have hAB : piScale 1 (probeExA1 (D := D) j) * piScale (-1) (probeExB j) = 1 := by
    rw [piScale_mulL, mul_piScaleR, piScale_piScale_add, add_neg_cancel, piScale_zero_eq,
      probeExA1_mul_B]
  have hBA : piScale (-1) (probeExB (D := D) j) * piScale 1 (probeExA1 j) = 1 := by
    rw [piScale_mulL, mul_piScaleR, piScale_piScale_add, neg_add_cancel, piScale_zero_eq,
      probeExB_mul_A1]
  have h1 : kronLaur (piScale 1 (probeExA1 (D := D) j)) (Z 0) *
      kronLaur (piScale (-1) (probeExB j)) (Ring.inverse (Z 0)) = 1 := by
    rw [kronLaur_mul, hAB, Ring.mul_inverse_cancel _ hZ, kronLaur_one]
  have h2 : kronLaur (piScale (-1) (probeExB (D := D) j)) (Ring.inverse (Z 0)) *
      kronLaur (piScale 1 (probeExA1 j)) (Z 0) = 1 := by
    rw [kronLaur_mul, hBA, Ring.inverse_mul_cancel _ hZ, kronLaur_one]
  rw [probeExS_eval]
  exact Ring.inverse_unit ⟨_, _, h1, h2⟩

/-- **Example 8.26**: for `0 ≤ k ≤ j`, both coefficient matrices `A_0 = 0` and `A_1` vanish
modulo `π^k`. -/
theorem probeExS_vanish (j k : ℤ) (hjk : k ≤ j) (hk : 0 ≤ k) :
    ModPi k (probeExPencil (D := D) j none) 0 ∧ ModPi k (probeExPencil (D := D) j (some 0)) 0 := by
  refine ⟨ModPi.of_eq rfl, fun x y t ht => ?_⟩
  have hint : IsIntL (piPow (-k) * (probeExA1 (D := D) j x y - 0)) := by
    rw [sub_zero]
    fin_cases x <;> fin_cases y
    · change IsIntL (piPow (-k) * piPow j : Laur D)
      rw [piPow_mul]
      exact isIntL_piPow (by omega)
    · change IsIntL (piPow (-k) * -piPow (2 * j) : Laur D)
      have hn : ∀ x y : Laur D, x * -y = -(x * y) := fun x y => mul_neg x y
      rw [hn, piPow_mul]
      exact isIntL_neg (isIntL_piPow (by omega))
    · change IsIntL (piPow (-k) * 0 : Laur D)
      rw [mul_zero]
      exact isIntL_zero
    · change IsIntL (piPow (-k) * piPow j : Laur D)
      rw [piPow_mul]
      exact isIntL_piPow (by omega)
  exact hint t ht

variable (T : Fin 1 → Matrix (Fin n) (Fin n) K) (e : Fin n) (j : ℤ)

/-- **Example 8.26**: `A_ε(S)⁻¹_{1,2} = π^{-1} S_1⁻¹`, so the scaled block of (8.25) is
`π^4 A_ε(S)⁻¹_{1,2} = π^3 S_1⁻¹`. -/
theorem probeExS_output (hT : IsUnit (T 0)) :
    tupOut (bitPencil probeExEps (probeExPencil (D := D) j)) (probeTuple T e) (Pi.single 0 1)
        (Pi.single 1 1) = piScale (-1) ((Ring.inverse (probeTuple T e 0)).map alg) ∧
    piScale (2 * ((2 : ℕ) : ℤ)) (tupOut (bitPencil probeExEps (probeExPencil (D := D) j))
        (probeTuple T e) (Pi.single 0 1) (Pi.single 1 1)) =
      piScale 3 ((Ring.inverse (probeTuple T e 0)).map alg) := by
  have h : tupOut (bitPencil probeExEps (probeExPencil (D := D) j)) (probeTuple T e)
      (Pi.single 0 1) (Pi.single 1 1) =
        piScale (-1) ((Ring.inverse (probeTuple T e 0)).map alg) := by
    refine Matrix.ext fun x y => ?_
    rw [tupOut, outMat_single_apply, probeExS_inverse j _ (probeEx_probe_isUnit T e hT)]
    simp [kronLaur, probeExB, piScale]
  refine ⟨h, ?_⟩
  rw [h, piScale_piScale_add]
  rfl

/-- **Example 8.26**: the updated block `A_ε(S)⁻¹_{1,2}` has minimum entry order `-1`. -/
theorem probeExS_minOrd (hT : IsUnit (T 0)) :
    minOrd (tupOut (bitPencil probeExEps (probeExPencil (D := D) j)) (probeTuple T e)
      (Pi.single 0 1) (Pi.single 1 1)) = -1 := by
  have hn : 0 < n := Fin.pos e
  have : Nonempty (Fin ((1 + 2) * n)) := ⟨⟨0, probe_size_pos hn⟩⟩
  have hV : Ring.inverse (probeTuple T e 0) ≠ 0 := by
    intro h
    have := Ring.mul_inverse_cancel _ (probeEx_probe_isUnit T e hT)
    rw [h, mul_zero] at this
    exact zero_ne_one this
  rw [(probeExS_output T e j hT).1]
  exact minOrd_piScale_map (-1) _ hV

/-- The matrix `V E_{ee} V ⊗ S_1` over `K`. -/
def probeExSysK : Matrix (Fin n × Fin ((1 + 2) * n)) (Fin n × Fin ((1 + 2) * n)) K :=
  Matrix.kroneckerMap (· * ·) (Ring.inverse (T 0) * Matrix.single e e 1 * Ring.inverse (T 0))
    (probeTuple T e 0)

/-- **Example 8.26**, the congruence (8.24): its coefficient matrix is `π V E_{ee} V ⊗ S_1`, its
right-hand side is `π^2 (V e ⊗ Id_p)` and the multiplier of (8.25) is `π^2 (e^T V ⊗ Id_p)`. -/
theorem probeExS_system (hT : IsUnit (T 0)) :
    bitSystem probeExEps (probeExPencil (D := D) j) T (probeTuple T e) (Pi.single 0 1)
        (Pi.single 1 1) e = piScale 1 ((probeExSysK T e).map alg) ∧
    (bitRhs 2 (probeExPencil (D := D) j) T (Pi.single 0 1) (Pi.single 1 1) e :
        Matrix (Fin n × Fin ((1 + 2) * n)) _ _) =
      piScale 2 (Matrix.of fun q d => if q.2 = d then alg (Ring.inverse (T 0) q.1 e) else 0) ∧
    (bitReadout 2 (probeExPencil (D := D) j) T (Pi.single 0 1) (Pi.single 1 1) e :
        Matrix (Fin ((1 + 2) * n)) _ _) =
      piScale 2 (Matrix.of fun c q => if c = q.2 then alg (Ring.inverse (T 0) e q.1) else 0) := by
  obtain ⟨hR, hC, h0, h1⟩ := probeEx_products (D := D) T e j hT
  refine ⟨?_, ?_, ?_⟩
  · rw [bitSystem, coefficient_eq]
    refine Matrix.ext fun ⟨l, c⟩ ⟨l', d⟩ => ?_
    simp only [rectTensor, Matrix.of_apply, Fintype.sum_option, Fin.sum_univ_one, h0, h1]
    simp [piScale, optLetter, probeExEps, probeExSysK, Matrix.kroneckerMap_apply, mul_assoc]
  · rw [bitRhs, copyDiag_mul_repeatCol, hC]
    rfl
  · rw [bitReadout, repeatRow_mul_copyDiag, hR]
    rfl

private theorem vet_mul (hT : IsUnit (T 0)) :
    Ring.inverse (T 0) * Matrix.single e e 1 * Ring.inverse (T 0) * T 0 =
      Ring.inverse (T 0) * Matrix.single e e 1 := by
  rw [Matrix.mul_assoc _ (Ring.inverse (T 0)), Ring.inverse_mul_cancel _ hT, Matrix.mul_one]

private theorem t_mul_vev (hT : IsUnit (T 0)) :
    T 0 * (Ring.inverse (T 0) * Matrix.single e e 1 * Ring.inverse (T 0)) =
      Matrix.single e e 1 * Ring.inverse (T 0) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Ring.mul_inverse_cancel _ hT, Matrix.one_mul]

private theorem mul_single_col (M : Matrix (Fin n) (Fin n) K) (l l' : Fin n) :
    (M * Matrix.single e e (1 : K) : Matrix (Fin n) (Fin n) K) l l' =
      if l' = e then M l e else 0 := by
  by_cases h : l' = e
  · subst h
    simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, h, Ne.symm h]

private theorem single_mul_row (M : Matrix (Fin n) (Fin n) K) (l l' : Fin n) :
    (Matrix.single e e (1 : K) * M : Matrix (Fin n) (Fin n) K) l l' =
      if l = e then M e l' else 0 := by
  by_cases h : l = e
  · subst h
    simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, h, Ne.symm h]

/-- Contracting a Kronecker product against a product column. -/
private theorem sum_kron_col {P : Type*} [Fintype P] (M : Matrix (Fin n) (Fin n) K)
    (N W : Matrix P P K) (u : Fin n → K) (l : Fin n) (c d : P) :
    ∑ q : Fin n × P, M l q.1 * N c q.2 * (u q.1 * W q.2 d) =
      (∑ l', M l l' * u l') * (N * W) c d := by
  rw [Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Contracting a product row against a Kronecker product. -/
private theorem sum_row_kron {P : Type*} [Fintype P] (M : Matrix (Fin n) (Fin n) K)
    (N W : Matrix P P K) (u : Fin n → K) (l : Fin n) (c d : P) :
    ∑ q : Fin n × P, u q.1 * W c q.2 * (M q.1 l * N q.2 d) =
      (∑ l', u l' * M l' l) * (W * N) c d := by
  rw [Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The solution `T_1 e ⊗ S_1⁻¹` over `K`. -/
def probeExSolK : Matrix (Fin n × Fin ((1 + 2) * n)) (Fin ((1 + 2) * n)) K :=
  Matrix.of fun q d => T 0 q.1 e * Ring.inverse (probeTuple T e 0) q.2 d

/-- **Example 8.26**: `x = π (T_1 e ⊗ S_1⁻¹)` is an integral solution of the congruence (8.24),
in fact of the equation, for every `k`. -/
theorem probeExS_solution (hT : IsUnit (T 0)) (k : ℤ) :
    IsIntMat (piScale 1 ((probeExSolK T e).map alg) : Matrix _ _ (Laur D)) ∧
    ModPi k (bitSystem probeExEps (probeExPencil (D := D) j) T (probeTuple T e) (Pi.single 0 1)
        (Pi.single 1 1) e * piScale 1 ((probeExSolK T e).map alg))
      (bitRhs 2 (probeExPencil (D := D) j) T (Pi.single 0 1) (Pi.single 1 1) e) := by
  obtain ⟨hS, hRhs, -⟩ := probeExS_system (D := D) T e j hT
  have hS1 := probeEx_probe_isUnit T e hT
  refine ⟨fun x y => isIntL_mul (isIntL_piPow zero_le_one) (isIntL_C _), ModPi.of_eq ?_⟩
  have hK : probeExSysK T e * probeExSolK T e =
      Matrix.of fun q d => if q.2 = d then Ring.inverse (T 0) q.1 e else 0 := by
    refine Matrix.ext fun ⟨l, c⟩ d => ?_
    have hsplit : ∑ x : Fin n × Fin ((1 + 2) * n), probeExSysK T e (l, c) x * probeExSolK T e x d =
        (Ring.inverse (T 0) * Matrix.single e e 1 * Ring.inverse (T 0) * T 0 :
          Matrix (Fin n) (Fin n) K) l e *
          (probeTuple T e 0 * Ring.inverse (probeTuple T e 0) : Matrix _ _ K) c d := by
      simp only [probeExSysK, probeExSolK, Matrix.kroneckerMap_apply, Matrix.of_apply]
      exact (sum_kron_col (Ring.inverse (T 0) * Matrix.single e e 1 * Ring.inverse (T 0))
        (probeTuple T e 0) (Ring.inverse (probeTuple T e 0)) (fun l' => T 0 l' e) l c d).trans
        (congrArg (· * _) Matrix.mul_apply.symm)
    rw [Matrix.mul_apply, hsplit, vet_mul T e hT, Ring.mul_inverse_cancel _ hS1,
      mul_single_col, Matrix.one_apply, Matrix.of_apply]
    simp
  rw [hS, hRhs, piScale_mulL, mul_piScaleR, piScale_piScale_add, ← Matrix.map_mul, hK]
  refine Matrix.ext fun q d => ?_
  simp only [piScale, Matrix.of_apply, Matrix.map_apply, apply_ite alg, map_zero]
  norm_num

/-- **Example 8.26**: every integral solution `x` of the congruence (8.24) gives
`π^2 (e^T V ⊗ Id_p) x ≡ π^3 S_1⁻¹ = π^4 A_ε(S)⁻¹_{1,2} (mod π^k)`, by multiplying on the left
by the integral matrix `π (e^T T_1 ⊗ S_1⁻¹)`. -/
theorem probeExS_every (hT : IsUnit (T 0)) (k : ℤ)
    (x : Matrix (Fin n × Fin ((1 + 2) * n)) (Fin ((1 + 2) * n)) (Laur D))
    (hx : ModPi k (bitSystem probeExEps (probeExPencil (D := D) j) T (probeTuple T e)
      (Pi.single 0 1) (Pi.single 1 1) e * x)
      (bitRhs 2 (probeExPencil (D := D) j) T (Pi.single 0 1) (Pi.single 1 1) e)) :
    ModPi k (bitReadout 2 (probeExPencil (D := D) j) T (Pi.single 0 1) (Pi.single 1 1) e * x)
      (piScale 3 ((Ring.inverse (probeTuple T e 0)).map alg)) := by
  obtain ⟨hS, hRhs, hOut⟩ := probeExS_system (D := D) T e j hT
  have hS1 := probeEx_probe_isUnit T e hT
  set W := Ring.inverse (probeTuple T e 0)
  set V := Ring.inverse (T 0)
  let ΘK : Matrix (Fin ((1 + 2) * n)) (Fin n × Fin ((1 + 2) * n)) K :=
    Matrix.of fun c q => T 0 e q.1 * W c q.2
  have hΘ : IsIntMat (piScale 1 (ΘK.map alg) : Matrix _ _ (Laur D)) :=
    fun _ _ => isIntL_mul (isIntL_piPow zero_le_one) (isIntL_C _)
  have hK1 : ΘK * probeExSysK T e = Matrix.of fun c q => if c = q.2 then V e q.1 else 0 := by
    refine Matrix.ext fun c ⟨l', d⟩ => ?_
    have hsplit : ∑ q : Fin n × Fin ((1 + 2) * n), ΘK c q * probeExSysK T e q (l', d) =
        (T 0 * (V * Matrix.single e e 1 * V) : Matrix (Fin n) (Fin n) K) e l' *
          (W * probeTuple T e 0 : Matrix _ _ K) c d := by
      simp only [ΘK, probeExSysK, Matrix.kroneckerMap_apply, Matrix.of_apply]
      exact (sum_row_kron (V * Matrix.single e e 1 * V) (probeTuple T e 0) W
        (fun l => T 0 e l) l' c d).trans (congrArg (· * _) Matrix.mul_apply.symm)
    rw [Matrix.mul_apply, hsplit, t_mul_vev T e hT, Ring.inverse_mul_cancel _ hS1,
      single_mul_row, Matrix.one_apply, Matrix.of_apply]
    by_cases h : c = d <;> simp [h, V]
  have hK2 : (ΘK * Matrix.of fun q d => if q.2 = d then V q.1 e else 0) = W := by
    refine Matrix.ext fun c d => ?_
    simp only [Matrix.mul_apply, ΘK, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h1 : ∑ l, T 0 e l * V l e = 1 := by
      rw [← Matrix.mul_apply, Ring.mul_inverse_cancel _ hT, Matrix.one_apply_eq]
    rw [show ∑ l, T 0 e l * W c d * V l e = W c d * ∑ l, T 0 e l * V l e by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring, h1, mul_one]
  have hL : piScale 1 (ΘK.map alg) * bitSystem probeExEps (probeExPencil (D := D) j) T
      (probeTuple T e) (Pi.single 0 1) (Pi.single 1 1) e =
      bitReadout 2 (probeExPencil (D := D) j) T (Pi.single 0 1) (Pi.single 1 1) e := by
    rw [hS, hOut, piScale_mulL, mul_piScaleR, piScale_piScale_add, ← Matrix.map_mul, hK1]
    refine Matrix.ext fun c q => ?_
    simp only [piScale, Matrix.map_apply, Matrix.of_apply, apply_ite alg, map_zero]
    norm_num
  have hRr : piScale 1 (ΘK.map alg) * bitRhs 2 (probeExPencil (D := D) j) T (Pi.single 0 1)
      (Pi.single 1 1) e = piScale 3 (W.map alg) := by
    rw [hRhs, piScale_mulL, mul_piScaleR, piScale_piScale_add]
    have h : (Matrix.of fun (q : Fin n × Fin ((1 + 2) * n)) d =>
        if q.2 = d then alg (V q.1 e) else 0) =
        (Matrix.of fun q d => if q.2 = d then V q.1 e else 0 : Matrix _ _ K).map alg := by
      refine Matrix.ext fun q d => ?_
      simp only [Matrix.map_apply, Matrix.of_apply, apply_ite alg, map_zero]
    rw [h, ← Matrix.map_mul, hK2]
    norm_num
  have h := ModPi.mul_left hΘ hx
  rwa [← Matrix.mul_assoc, hL, hRr] at h

/-- **Example 8.26**: for `n ≥ 2` the coefficient matrix `π V E_{ee} V ⊗ S_1` of (8.24) is
singular: it annihilates `T_1 e' ⊗ e_d` for `e' ≠ e`. -/
theorem probeExS_singular (hT : IsUnit (T 0)) {e' : Fin n} (he : e' ≠ e) :
    ¬ IsUnit (bitSystem probeExEps (probeExPencil (D := D) j) T (probeTuple T e) (Pi.single 0 1)
      (Pi.single 1 1) e) := by
  intro hU
  rw [(probeExS_system (D := D) T e j hT).1] at hU
  set V := Ring.inverse (T 0)
  let d₀ : Fin ((1 + 2) * n) := ⟨0, probe_size_pos (Fin.pos e)⟩
  let wK : Fin n × Fin ((1 + 2) * n) → K := fun q => T 0 q.1 e' * (1 : Matrix _ _ K) q.2 d₀
  let w : Fin n × Fin ((1 + 2) * n) → Laur D := fun q => alg (wK q)
  have hKw : probeExSysK T e *ᵥ wK = 0 := by
    funext ⟨l, c⟩
    have hsplit : (probeExSysK T e *ᵥ wK) (l, c) =
        (V * Matrix.single e e 1 * V * T 0 : Matrix (Fin n) (Fin n) K) l e' *
          (probeTuple T e 0 * 1 : Matrix _ _ K) c d₀ := by
      simp only [mulVec, dotProduct, probeExSysK, wK, Matrix.kroneckerMap_apply]
      exact (sum_kron_col (V * Matrix.single e e 1 * V) (probeTuple T e 0) 1
        (fun l' => T 0 l' e') l c d₀).trans (congrArg (· * _) Matrix.mul_apply.symm)
    rw [hsplit, vet_mul T e hT, mul_single_col, ite_eq_right he.elim, zero_mul]
    rfl
  have hw : piScale 1 ((probeExSysK T e).map alg) *ᵥ w = 0 := by
    funext q
    have h := congrArg alg (congrFun hKw q)
    simp only [mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at h
    simp only [mulVec, dotProduct, piScale, Matrix.of_apply, Matrix.map_apply, w, mul_assoc,
      ← Finset.mul_sum, h, mul_zero, Pi.zero_apply]
  obtain ⟨u, hu⟩ := hU
  have hw0 : w = 0 := by
    rw [← Matrix.one_mulVec w, ← u.inv_mul, ← Matrix.mulVec_mulVec, hu, hw, Matrix.mulVec_zero]
  have hcol : ∀ l, T 0 l e' = 0 := fun l => by
    have h := congrFun hw0 (l, d₀)
    have h' : alg (wK (l, d₀)) = alg 0 := by rw [map_zero]; exact h
    simpa [wK, Matrix.one_apply] using (algebraMap K (Laur D)).injective h'
  have h1 : (V * T 0 : Matrix (Fin n) (Fin n) K) e' e' = 1 := by
    rw [Ring.inverse_mul_cancel _ hT, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  simp [hcol] at h1

end

end Counting.BitStep
