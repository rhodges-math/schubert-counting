module

public import SchubertCounting.Paper.CountingProbePairSolvesSplit
public import SchubertCounting.Paper.CountingTwoListBorder

/-! # The auxiliary bordered system (8.32) and the residual (8.33)

In the proof of Lemma 8.31, `N(𝖸)` is invertible over `E(π)`, `R = P N(𝖸)⁻¹ Q` and the chosen
index maps `I`, `J` make `R_{I,J}` invertible. The auxiliary pencil of (8.32) is the bordered
pencil `OrderMin.borderPencil N Q_J P_I` of size `d + |J|`, in the same variables as `N`.

* `evalLetters_borderPencil`: its evaluation at `𝖸` is the border `[[N(𝖸), Q_J], [P_I, 0]]`.
* `isUnit_border_letters`: the coefficient matrix of (8.32) is invertible (block inversion with
  the invertible Schur complement `R_{I,J}`).
* `border_column_solution`: **(8.32)**, the solution `(z_N, x_J)` of the column system, and
  `border_column_residual`: **(8.33)**, `P z_N = 0`; `border_column_outputs` reads `x_J` and
  `P z_N` as products of the inverse with constant rows and the column `(η_c; 0)`.
* `border_row_solution`, `border_row_residual`, `border_row_outputs`: the same for the row system
  of item (ii).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve BitStep CentralMultivar GaussSeries

noncomputable section

variable {K : Type} [Field K] {E : Type} [DivisionRing E] [Algebra K E] {m d r : ℕ}

local notation "ι" => mapL (algebraMap K E)

/-- **(8.32) at `𝖸`.** The bordered pencil evaluates to the border of `N(𝖸)` by `κ` and `ρ`. -/
theorem evalLetters_borderPencil (Y : Fin m → E)
    (N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)) (κ : Matrix (Fin d) (Fin r) (Laur K))
    (ρ : Matrix (Fin r) (Fin d) (Laur K)) :
    evalLetters Y (OrderMin.borderPencil N κ ρ) =
      (fromBlocks (evalLetters Y N) (κ.map ι) (ρ.map ι) 0).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [evalLetters, OrderMin.borderPencil, Fintype.sum_option, optLetter]

private theorem isUnit_submatrix_equiv {R : Type*} [Ring R] {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (e : β ≃ α) {M : Matrix α α R} (hM : IsUnit M) :
    IsUnit (M.submatrix e e) := by
  obtain ⟨u, rfl⟩ := hM
  refine ⟨⟨u.val.submatrix e e, (u⁻¹).val.submatrix e e, ?_, ?_⟩, rfl⟩
  · rw [submatrix_mul_equiv, u.mul_inv, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, u.inv_mul, submatrix_one_equiv]

/-- **The coefficient matrix of (8.32) is invertible.** If `N(𝖸)` is invertible and the Schur
complement `ρ N(𝖸)⁻¹ κ` (here `R_{I,J}`) is invertible, the bordered pencil is invertible at
`𝖸`. -/
theorem isUnit_border_letters (Y : Fin m → E)
    {N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)} (hN : IsUnit (evalLetters Y N))
    (κ : Matrix (Fin d) (Fin r) (Laur K)) (ρ : Matrix (Fin r) (Fin d) (Laur K))
    (hS : IsUnit (ρ.map ι * Ring.inverse (evalLetters Y N) * κ.map ι)) :
    IsUnit (evalLetters Y (OrderMin.borderPencil N κ ρ)) := by
  have hS' : hS.unit.val = ρ.map ι * (hN.unit⁻¹).val * κ.map ι := by
    rw [IsUnit.unit_spec, ← Ring.inverse_unit, IsUnit.unit_spec]
  rw [evalLetters_borderPencil]
  have hB := (OrderMin.borderUnit hN.unit (κ.map ι) (ρ.map ι) hS.unit hS').isUnit
  have hval : (OrderMin.borderUnit hN.unit (κ.map ι) (ρ.map ι) hS.unit hS').val =
      fromBlocks (evalLetters Y N) (κ.map ι) (ρ.map ι) 0 :=
    congrArg (fun M => fromBlocks M (κ.map ι) (ρ.map ι) 0) hN.unit_spec
  rw [hval] at hB
  exact isUnit_submatrix_equiv _ hB

private theorem mulVec_append (Y : Fin m → E)
    (N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)) (κ : Matrix (Fin d) (Fin r) (Laur K))
    (ρ : Matrix (Fin r) (Fin d) (Laur K)) (u : Fin d → Laur E) (v : Fin r → Laur E) :
    evalLetters Y (OrderMin.borderPencil N κ ρ) *ᵥ Fin.append u v =
      Fin.append (evalLetters Y N *ᵥ u + κ.map ι *ᵥ v) (ρ.map ι *ᵥ u) := by
  rw [evalLetters_borderPencil, submatrix_mulVec_equiv]
  have hc : Fin.append u v ∘ (finSumFinEquiv.symm.symm : Fin d ⊕ Fin r ≃ Fin (d + r)) =
      Sum.elim u v := by
    funext i
    rcases i with i | i <;> simp [Fin.append_left, Fin.append_right]
  rw [hc, fromBlocks_mulVec]
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right]

private theorem vecMul_append (Y : Fin m → E)
    (N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)) (κ : Matrix (Fin d) (Fin r) (Laur K))
    (ρ : Matrix (Fin r) (Fin d) (Laur K)) (u : Fin d → Laur E) (v : Fin r → Laur E) :
    Fin.append u v ᵥ* evalLetters Y (OrderMin.borderPencil N κ ρ) =
      Fin.append (u ᵥ* evalLetters Y N + v ᵥ* ρ.map ι) (u ᵥ* κ.map ι) := by
  rw [evalLetters_borderPencil, submatrix_vecMul_equiv]
  have hc : Fin.append u v ∘ (finSumFinEquiv.symm.symm : Fin d ⊕ Fin r ≃ Fin (d + r)) =
      Sum.elim u v := by
    funext i
    rcases i with i | i <;> simp [Fin.append_left, Fin.append_right]
  rw [hc, vecMul_fromBlocks]
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right]

/-- Mapping a concatenation is the concatenation of the maps. -/
theorem mapL_fin_append {a b : ℕ} (u : Fin a → Laur K) (v : Fin b → Laur K) :
    (fun i => ι (Fin.append u v i)) = Fin.append (fun i => ι (u i)) (fun i => ι (v i)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right]

private theorem mulVec_supp {t n : ℕ} (R : Matrix (Fin t) (Fin n) (Laur E)) (J : Fin r → Fin n)
    (hJ : Function.Injective J) (x : Fin n → Laur E) (hx : ∀ j ∉ Set.range J, x j = 0) :
    R *ᵥ x = R.submatrix id J *ᵥ fun k => x (J k) := by
  funext i
  simp only [mulVec, dotProduct, submatrix_apply, id]
  exact (Fintype.sum_of_injective J hJ _ _ (fun j hj => by rw [hx j hj, mul_zero])
    (fun _ => rfl)).symm

private theorem vecMul_supp {t n : ℕ} (C : Matrix (Fin n) (Fin t) (Laur E)) (I : Fin r → Fin n)
    (hI : Function.Injective I) (y : Fin n → Laur E) (hy : ∀ i ∉ Set.range I, y i = 0) :
    y ᵥ* C = (fun k => y (I k)) ᵥ* C.submatrix I id := by
  funext j
  simp only [vecMul, dotProduct, submatrix_apply, id]
  exact (Fintype.sum_of_injective I hI _ _ (fun i hi => by rw [hy i hi, zero_mul])
    (fun _ => rfl)).symm

variable {t n : ℕ}

/-- **(8.32).** Let `x` solve `R x = z` with `R = P N(𝖸)⁻¹ Q`, `z = P N(𝖸)⁻¹ η_c` and `x_j = 0`
outside `J`. With `z_N = N(𝖸)⁻¹ (η_c - Q x)`, the vector `(z_N; x_J)` solves the bordered system
`[[N(𝖸), Q_J], [P_I, 0]] (z_N; x_J) = (η_c; 0)`. -/
theorem border_column_solution (Y : Fin m → E)
    {N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)} (hN : IsUnit (evalLetters Y N))
    (P : Matrix (Fin t) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin n) (Laur K))
    (ηc : Fin d → Laur K) (I : Fin r → Fin t) (J : Fin r → Fin n) (hJ : Function.Injective J)
    (x : Fin n → Laur E) (hx0 : ∀ j ∉ Set.range J, x j = 0)
    (hx : (P.map ι * Ring.inverse (evalLetters Y N) * Q.map ι) *ᵥ x =
      (P.map ι * Ring.inverse (evalLetters Y N)) *ᵥ fun i => ι (ηc i)) :
    evalLetters Y (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)) *ᵥ
        Fin.append (Ring.inverse (evalLetters Y N) *ᵥ ((fun i => ι (ηc i)) - Q.map ι *ᵥ x))
          (fun k => x (J k)) =
      fun i => ι (Fin.append ηc 0 i) := by
  rw [mulVec_append, mapL_fin_append]
  have hQ : Q.map ι *ᵥ x = (Q.submatrix id J).map ι *ᵥ fun k => x (J k) :=
    mulVec_supp _ J hJ x hx0
  have hres : P.map ι *ᵥ (Ring.inverse (evalLetters Y N) *ᵥ
      ((fun i => ι (ηc i)) - Q.map ι *ᵥ x)) = 0 := by
    rw [mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← hx, sub_self]
  congr 1
  · rw [mulVec_mulVec, Ring.mul_inverse_cancel _ hN, one_mulVec, ← hQ, sub_add_cancel]
  · funext k
    have h := congrFun hres (I k)
    simpa [mulVec, dotProduct] using h

/-- **(8.33)**: the residual `P z_N = P N(𝖸)⁻¹ (η_c - Q_J x_J) = z - R x` vanishes, also on the
rows outside `I`. -/
theorem border_column_residual (Y : Fin m → E)
    {N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)}
    (P : Matrix (Fin t) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin n) (Laur K))
    (ηc : Fin d → Laur K) (x : Fin n → Laur E)
    (hx : (P.map ι * Ring.inverse (evalLetters Y N) * Q.map ι) *ᵥ x =
      (P.map ι * Ring.inverse (evalLetters Y N)) *ᵥ fun i => ι (ηc i)) :
    P.map ι *ᵥ (Ring.inverse (evalLetters Y N) *ᵥ ((fun i => ι (ηc i)) - Q.map ι *ᵥ x)) = 0 := by
  rw [mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← hx, sub_self]

private theorem submatrix_triple {a b c : ℕ} (A : Matrix (Fin a) (Fin d) (Laur K))
    (W : Matrix (Fin d) (Fin d) (Laur E)) (B : Matrix (Fin d) (Fin b) (Laur K)) (I : Fin r → Fin a)
    (J : Fin c → Fin b) :
    (A.submatrix I id).map ι * W * (B.submatrix id J).map ι =
      (A.map ι * W * B.map ι).submatrix I J := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply]

private theorem map_single {a : ℕ} (j : Fin a) :
    (fun i => ι ((Pi.single j (1 : Laur K) : Fin a → Laur K) i)) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- **Lemma 8.31 (i) at `𝖸`: the entries of `x_J` and `P z_N` as outputs of (8.32).** Under the
hypotheses of `border_column_solution`, if `R_{I,J}` is invertible then the bordered pencil is
invertible at `𝖸`; the product of its inverse with the column `(η_c; 0)` and the row
`(0, e_k)` is `x_{J(k)}`, and with the row `(P_i, 0)` it is `(P z_N)_i = 0`. -/
theorem border_column_outputs (Y : Fin m → E)
    {N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)} (hN : IsUnit (evalLetters Y N))
    (P : Matrix (Fin t) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin n) (Laur K))
    (ηc : Fin d → Laur K) (I : Fin r → Fin t) (J : Fin r → Fin n) (hJ : Function.Injective J)
    (hR : IsUnit ((P.map ι * Ring.inverse (evalLetters Y N) * Q.map ι).submatrix I J))
    (x : Fin n → Laur E) (hx0 : ∀ j ∉ Set.range J, x j = 0)
    (hx : (P.map ι * Ring.inverse (evalLetters Y N) * Q.map ι) *ᵥ x =
      (P.map ι * Ring.inverse (evalLetters Y N)) *ᵥ fun i => ι (ηc i)) :
    IsUnit (evalLetters Y (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id))) ∧
    (∀ k, (fun l => ι ((Pi.single (Fin.natAdd d k) 1 : Fin (d + r) → Laur K) l)) ⬝ᵥ
      (Ring.inverse (evalLetters Y (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)))
        *ᵥ fun l => ι (Fin.append ηc 0 l)) = x (J k)) ∧
    ∀ i, (fun l => ι (Fin.append (P i) 0 l)) ⬝ᵥ
      (Ring.inverse (evalLetters Y (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)))
        *ᵥ fun l => ι (Fin.append ηc 0 l)) = 0 := by
  have hB := isUnit_border_letters Y hN (Q.submatrix id J) (P.submatrix I id)
    (by rw [submatrix_triple]; exact hR)
  have hw := border_column_solution Y hN P Q ηc I J hJ x hx0 hx
  have hsol := congrArg (fun v => Ring.inverse (evalLetters Y
    (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id))) *ᵥ v) hw
  simp only [mulVec_mulVec, Ring.inverse_mul_cancel _ hB, one_mulVec] at hsol
  rw [← hsol]
  have hres := border_column_residual Y P Q ηc x hx
  refine ⟨hB, fun k => ?_, fun i => ?_⟩
  · rw [map_single, single_dotProduct, one_mul, Fin.append_right]
  · rw [mapL_fin_append, dotProduct, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, map_zero, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    simpa [mulVec, dotProduct] using congrFun hres i

/-- **The row system of Lemma 8.31 (ii) at `𝖸`.** Let `y` solve `y C = z` with
`C = P N(𝖸)⁻¹ Q`, `z = η_r N(𝖸)⁻¹ Q` and `y_i = 0` outside `I`. With
`z_N = (η_r - y P) N(𝖸)⁻¹`, the row `(z_N, y_I)` solves
`(z_N, y_I) [[N(𝖸), Q_J], [P_I, 0]] = (η_r, 0)`. -/
theorem border_row_solution (Y : Fin m → E)
    {N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)} (hN : IsUnit (evalLetters Y N))
    (P : Matrix (Fin n) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin t) (Laur K))
    (ηr : Fin d → Laur K) (I : Fin r → Fin n) (J : Fin r → Fin t) (hI : Function.Injective I)
    (y : Fin n → Laur E) (hy0 : ∀ i ∉ Set.range I, y i = 0)
    (hy : y ᵥ* (P.map ι * Ring.inverse (evalLetters Y N) * Q.map ι) =
      ((fun i => ι (ηr i)) ᵥ* Ring.inverse (evalLetters Y N)) ᵥ* Q.map ι) :
    Fin.append (((fun i => ι (ηr i)) - y ᵥ* P.map ι) ᵥ* Ring.inverse (evalLetters Y N))
        (fun k => y (I k)) ᵥ*
      evalLetters Y (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)) =
      fun i => ι (Fin.append ηr 0 i) := by
  rw [vecMul_append, mapL_fin_append]
  have hP : y ᵥ* P.map ι = (fun k => y (I k)) ᵥ* (P.submatrix I id).map ι :=
    vecMul_supp _ I hI y hy0
  have hres : (((fun i => ι (ηr i)) - y ᵥ* P.map ι) ᵥ* Ring.inverse (evalLetters Y N)) ᵥ*
      Q.map ι = 0 := by
    rw [vecMul_vecMul, sub_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, hy, vecMul_vecMul, sub_self]
  congr 1
  · rw [vecMul_vecMul, Ring.inverse_mul_cancel _ hN, vecMul_one, ← hP, sub_add_cancel]
  · funext k
    have h := congrFun hres (J k)
    simpa [vecMul, dotProduct] using h

/-- **The residual of the row system**: `z_N Q = (η_r - y P) N(𝖸)⁻¹ Q = z - y C = 0`. -/
theorem border_row_residual (Y : Fin m → E)
    {N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)}
    (P : Matrix (Fin n) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin t) (Laur K))
    (ηr : Fin d → Laur K) (y : Fin n → Laur E)
    (hy : y ᵥ* (P.map ι * Ring.inverse (evalLetters Y N) * Q.map ι) =
      ((fun i => ι (ηr i)) ᵥ* Ring.inverse (evalLetters Y N)) ᵥ* Q.map ι) :
    (((fun i => ι (ηr i)) - y ᵥ* P.map ι) ᵥ* Ring.inverse (evalLetters Y N)) ᵥ* Q.map ι = 0 := by
  rw [vecMul_vecMul, sub_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, hy, vecMul_vecMul, sub_self]

/-- **Lemma 8.31 (ii) at `𝖸`: the entries of `y_I` and `z_N Q` as outputs.** Under the
hypotheses of `border_row_solution`, if `C_{I,J}` is invertible then the bordered pencil is
invertible at `𝖸`; the product of its inverse with the row `(η_r, 0)` and the column `(0; e_k)`
is `y_{I(k)}`, and with the column `(Q_j; 0)` it is `(z_N Q)_j = 0`. -/
theorem border_row_outputs (Y : Fin m → E)
    {N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)} (hN : IsUnit (evalLetters Y N))
    (P : Matrix (Fin n) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin t) (Laur K))
    (ηr : Fin d → Laur K) (I : Fin r → Fin n) (J : Fin r → Fin t) (hI : Function.Injective I)
    (hC : IsUnit ((P.map ι * Ring.inverse (evalLetters Y N) * Q.map ι).submatrix I J))
    (y : Fin n → Laur E) (hy0 : ∀ i ∉ Set.range I, y i = 0)
    (hy : y ᵥ* (P.map ι * Ring.inverse (evalLetters Y N) * Q.map ι) =
      ((fun i => ι (ηr i)) ᵥ* Ring.inverse (evalLetters Y N)) ᵥ* Q.map ι) :
    IsUnit (evalLetters Y (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id))) ∧
    (∀ k, (fun l => ι (Fin.append ηr 0 l)) ⬝ᵥ
      (Ring.inverse (evalLetters Y (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)))
        *ᵥ fun l => ι ((Pi.single (Fin.natAdd d k) 1 : Fin (d + r) → Laur K) l)) = y (I k)) ∧
    ∀ j, (fun l => ι (Fin.append ηr 0 l)) ⬝ᵥ
      (Ring.inverse (evalLetters Y (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)))
        *ᵥ fun l => ι (Fin.append (fun i => Q i j) 0 l)) = 0 := by
  have hB := isUnit_border_letters Y hN (Q.submatrix id J) (P.submatrix I id)
    (by rw [submatrix_triple]; exact hC)
  have hw := border_row_solution Y hN P Q ηr I J hI y hy0 hy
  have hsol := congrArg (fun v => v ᵥ* Ring.inverse (evalLetters Y
    (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)))) hw
  simp only [vecMul_vecMul, Ring.mul_inverse_cancel _ hB, vecMul_one] at hsol
  have hres := border_row_residual Y P Q ηr y hy
  refine ⟨hB, fun k => ?_, fun j => ?_⟩
  · rw [dotProduct_mulVec, ← hsol, map_single, dotProduct_single, mul_one, Fin.append_right]
  · rw [dotProduct_mulVec, ← hsol, mapL_fin_append, dotProduct, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, map_zero, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    simpa [vecMul, dotProduct] using congrFun hres j

end

end Counting.ProbePair
