module

public import SchubertCounting.Paper.CountingDifferentialFactor

/-!
# A cyclic change of the three flags: the rotated target and the rotated flags

Set `D_g = diag g` and use (4.3) to define `R(g) = P_{w₀} U⁻¹ P_{w₀} D_g = τ V g⁻¹ P_{w₀} D_g`.
This is lower triangular with diagonal `D_g`. Its left upper unitriangular factor in (4.3) is
`τ V τ⁻¹`, since the remaining factor after the reversal is `P_{w₀} τ g⁻¹ P_{w₀} D_g`, which is
upper triangular. The rotated flags: if `(g; F, G, H)` is a target with its three flags
(`F = g G`, `F = U H`), then `(R(g); P_{w₀} H, D_g⁻¹ P_{w₀} F, τ G)` is again one, and applying
the same step to the second row gives the third.

Everything is stated for representatives over any ring of blocks `Q`, with explicit inverses:
`g = U P τ V` (`hT`), `F b = g G` (the pair (2.7), `b ∈ B⁺`) and `F = U H c` (the third flag,
`c ∈ B⁺`).
* `rotTarget_eq`, `rotTarget_factor`: the two expressions for `R(g)` and the factorization of
  `R(g)` with left factor `τ V τ⁻¹`;
* `rotTarget_lower`, `isUpper_rotRight`: `R(g)` is lower triangular with diagonal `D_g`, and the
  right factor is upper triangular;
* `rot_pair`, `rot_third`: the second row of the rotated flags: the new pair
  `P H c = R(g) (D_g⁻¹ P F)`, and the new third flag `(τ V τ⁻¹)⁻¹ P H = τ G` up to `B⁺`. The third
  row is the same step applied to the second row, with the factorization `rotTarget_factor`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- **The cyclic change of target**: `R(g) = P_{w₀} U⁻¹ P_{w₀} D_g`. -/
def rotTarget (Ui D : Matrix (Fin n) (Fin n) Q) : Matrix (Fin n) (Fin n) Q :=
  permBlock Fin.revPerm * Ui * permBlock Fin.revPerm * D

/-- The right factor `P_{w₀} τ g⁻¹ P_{w₀} D_g` of `R(g)` after its left factor `τ V τ⁻¹`. -/
def rotRight (τ Ti D : Matrix (Fin n) (Fin n) Q) : Matrix (Fin n) (Fin n) Q :=
  permBlock Fin.revPerm * τ * Ti * permBlock Fin.revPerm * D

/-- From `g = U P τ V`: `τ V g⁻¹ = P U⁻¹`. -/
theorem tau_mul_V_mul_inv {T U τ V Ui Ti : Matrix (Fin n) (Fin n) Q}
    (hT : T = U * permBlock Fin.revPerm * τ * V) (hUi : Ui * U = 1) (hTi : T * Ti = 1) :
    τ * V * Ti = permBlock Fin.revPerm * Ui := by
  have hPP : (permBlock Fin.revPerm * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) Q) = 1 :=
    permBlock_rev_mul_self
  have h1 : permBlock Fin.revPerm * (τ * V * Ti) = Ui := by
    calc permBlock Fin.revPerm * (τ * V * Ti) =
        (Ui * U) * (permBlock Fin.revPerm * (τ * V * Ti)) := by rw [hUi, Matrix.one_mul]
      _ = Ui * (T * Ti) := by rw [hT]; simp only [Matrix.mul_assoc]
      _ = Ui := by rw [hTi, Matrix.mul_one]
  rw [← h1, ← Matrix.mul_assoc, hPP, Matrix.one_mul]

/-- **The second expression for the cyclic change of target**: `R(g) = τ V g⁻¹ P_{w₀} D_g`. -/
theorem rotTarget_eq {T U τ V Ui Ti D : Matrix (Fin n) (Fin n) Q}
    (hT : T = U * permBlock Fin.revPerm * τ * V) (hUi : Ui * U = 1) (hTi : T * Ti = 1) :
    rotTarget Ui D = τ * V * Ti * permBlock Fin.revPerm * D := by
  rw [tau_mul_V_mul_inv hT hUi hTi, rotTarget]

/-- **The factorization of `R(g)`**: left factor `τ V τ⁻¹`, then `P_{w₀}`, then the right
factor. -/
theorem rotTarget_factor {T U τ V Ui Ti τi D : Matrix (Fin n) (Fin n) Q}
    (hT : T = U * permBlock Fin.revPerm * τ * V) (hUi : Ui * U = 1) (hTi : T * Ti = 1)
    (hτ : τi * τ = 1) :
    rotTarget Ui D = τ * V * τi * permBlock Fin.revPerm * rotRight τ Ti D := by
  have hPP : (permBlock Fin.revPerm * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) Q) = 1 :=
    permBlock_rev_mul_self
  rw [rotTarget_eq hT hUi hTi, rotRight]
  calc τ * V * Ti * permBlock Fin.revPerm * D =
      τ * V * (τi * τ) * Ti * permBlock Fin.revPerm * D := by rw [hτ, Matrix.mul_one]
    _ = τ * V * τi * (permBlock Fin.revPerm * permBlock Fin.revPerm) * τ * Ti *
        permBlock Fin.revPerm * D := by rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The entries of `P_{w₀} M P_{w₀}`. -/
theorem rev_conj_apply (M : Matrix (Fin n) (Fin n) Q) (r c : Fin n) :
    (permBlock Fin.revPerm * M * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) Q) r c =
      M r.rev c.rev := by
  rw [permBlock_mul_mul_permBlock_apply]
  rfl

/-- Right multiplication by a diagonal matrix scales the columns. -/
theorem mul_diag_apply {A D : Matrix (Fin n) (Fin n) Q} (hD : ∀ r c : Fin n, r ≠ c → D r c = 0)
    (r c : Fin n) : (A * D) r c = A r c * D c c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c (fun k _ hk => by rw [hD k c hk, mul_zero])
    (by simp)]

/-- **`R(g)` is lower triangular with diagonal `D_g`.** -/
theorem rotTarget_lower {Ui D : Matrix (Fin n) (Fin n) Q} (hUi : IsUpperUni Ui)
    (hD : ∀ r c : Fin n, r ≠ c → D r c = 0) :
    IsLowerTri (rotTarget Ui D) ∧ ∀ k, rotTarget Ui D k k = D k k := by
  refine ⟨fun r c hrc => ?_, fun k => ?_⟩
  · rw [rotTarget, mul_diag_apply hD, rev_conj_apply, hUi.1 _ _ (Fin.rev_lt_rev.2 hrc),
      zero_mul]
  · rw [rotTarget, mul_diag_apply hD, rev_conj_apply, hUi.2, one_mul]

/-- **The right factor is upper triangular** (for `g⁻¹` lower triangular). -/
theorem isUpper_rotRight {τ Ti D : Matrix (Fin n) (Fin n) Q}
    (hτ : ∀ r c : Fin n, r ≠ c → τ r c = 0) (hTi : IsLowerTri Ti)
    (hD : ∀ r c : Fin n, r ≠ c → D r c = 0) : IsUpper (rotRight τ Ti D) := by
  have hPP : (permBlock Fin.revPerm * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) Q) = 1 :=
    permBlock_rev_mul_self
  have e : rotRight τ Ti D = (permBlock Fin.revPerm * τ * permBlock Fin.revPerm) *
      (permBlock Fin.revPerm * Ti * permBlock Fin.revPerm) * D := by
    rw [rotRight]
    calc permBlock Fin.revPerm * τ * Ti * permBlock Fin.revPerm * D =
        permBlock Fin.revPerm * τ * (permBlock Fin.revPerm * permBlock Fin.revPerm) * Ti *
          permBlock Fin.revPerm * D := by rw [hPP, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  refine ((isUpper_of_diag (permBlock_rev_conj_diag hτ)).mul ?_).mul (isUpper_of_diag hD)
  intro r c hcr
  rw [rev_conj_apply]
  exact hTi _ _ (Fin.rev_lt_rev.2 hcr)

/-- **The second row of the rotated flags, the pair**: `P_{w₀} H c = R(g) (D_g⁻¹ P_{w₀} F)`. -/
theorem rot_pair {U Ui Fm Hm c D Di : Matrix (Fin n) (Fin n) Q} (hUi : Ui * U = 1)
    (hthird : Fm = U * Hm * c) (hD : D * Di = 1) :
    permBlock Fin.revPerm * Hm * c = rotTarget Ui D * (Di * permBlock Fin.revPerm * Fm) := by
  have hPP : (permBlock Fin.revPerm * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) Q) = 1 :=
    permBlock_rev_mul_self
  have e : permBlock Fin.revPerm * Ui * permBlock Fin.revPerm * D *
      (Di * permBlock Fin.revPerm * Fm) = permBlock Fin.revPerm * Ui * Fm := by
    calc _ = permBlock Fin.revPerm * Ui * permBlock Fin.revPerm * (D * Di) *
          permBlock Fin.revPerm * Fm := by simp only [Matrix.mul_assoc]
      _ = permBlock Fin.revPerm * Ui * (permBlock Fin.revPerm * permBlock Fin.revPerm) * Fm := by
          rw [hD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPP, Matrix.mul_one]
  rw [rotTarget, e, hthird]
  calc permBlock Fin.revPerm * Hm * c = permBlock Fin.revPerm * ((Ui * U) * Hm * c) := by
        rw [hUi, Matrix.one_mul, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The second row of the rotated flags, the third flag**:
`P_{w₀} H = (τ V τ⁻¹) (τ G) (b⁻¹ c⁻¹)`, so the new third flag `(τ V τ⁻¹)⁻¹ P_{w₀} H` is `τ G`. -/
theorem rot_third {T U τ V Ui τi Fm Gm Hm b bi c ci : Matrix (Fin n) (Fin n) Q}
    (hT : T = U * permBlock Fin.revPerm * τ * V) (hUi : Ui * U = 1) (hτ : τi * τ = 1)
    (hpair : Fm * b = T * Gm) (hthird : Fm = U * Hm * c) (hb : b * bi = 1) (hc : c * ci = 1) :
    permBlock Fin.revPerm * Hm = τ * V * τi * (τ * Gm) * (bi * ci) := by
  have hPP : (permBlock Fin.revPerm * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) Q) = 1 :=
    permBlock_rev_mul_self
  have hH : Hm = Ui * Fm * ci := by
    rw [hthird]
    calc Hm = (Ui * U) * Hm * (c * ci) := by rw [hUi, hc, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hF : Fm = T * Gm * bi := by
    rw [← hpair, Matrix.mul_assoc, hb, Matrix.mul_one]
  calc permBlock Fin.revPerm * Hm = permBlock Fin.revPerm * (Ui * U) * permBlock Fin.revPerm *
      τ * V * Gm * (bi * ci) := by rw [hH, hF, hT]; simp only [Matrix.mul_assoc]
    _ = permBlock Fin.revPerm * permBlock Fin.revPerm * τ * V * Gm * (bi * ci) := by
        rw [hUi, Matrix.mul_one]
    _ = τ * V * (τi * τ) * Gm * (bi * ci) := by
        rw [hPP, hτ, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The inverse of the new left factor: `(τ V⁻¹ τ⁻¹) (τ V τ⁻¹) = 1`. -/
theorem rotLeft_inv {τ V τi Vi : Matrix (Fin n) (Fin n) Q} (hτ : τi * τ = 1) (hτ' : τ * τi = 1)
    (hV : Vi * V = 1) : τ * Vi * τi * (τ * V * τi) = 1 := by
  calc τ * Vi * τi * (τ * V * τi) = τ * (Vi * ((τi * τ) * V)) * τi := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hτ, Matrix.one_mul, hV, Matrix.mul_one, hτ']

end Counting
