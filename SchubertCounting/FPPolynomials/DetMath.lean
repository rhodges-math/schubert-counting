module

public import SchubertCounting.FPLinearAlgebra.GaussJordanRank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The determinant by Gauss–Jordan elimination

One elimination step `FPLinearAlgebra.gjStep M r i c` exchanges rows `r` and `i`, divides
row `r` by the pivot `p = M i c` and subtracts multiples of row `r` from the other rows, so it
multiplies the determinant by `± p⁻¹` (`FPPolynomials.det_gjStep`). `FPPolynomials.detRun` runs the
Gauss–Jordan elimination and multiplies the factors `± p`. If the run ends with `n` pivots, the
final matrix is the identity and the product is the determinant; otherwise the rank is below
`n` and the determinant is `0` (`FPPolynomials.det_eq_detRun`).

## Main results

* `FPPolynomials.det_gjStep`: the determinant after one step.
* `FPPolynomials.det_eq_detRun`: **the determinant from the Gauss–Jordan run.**
-/

@[expose] public section

namespace FPPolynomials

open FPLinearAlgebra LinearProgramming Matrix

variable {K : Type*} [Field K]

/-- The sign of exchanging rows `r` and `i`. -/
def swapSign (r i : ℕ) : K := if r = i then 1 else -1

/-- The sign of an exchange squares to `1`. -/
theorem swapSign_mul_self (r i : ℕ) : (swapSign r i : K) * swapSign r i = 1 := by
  unfold swapSign
  split_ifs <;> ring

/-- The exchange of two indices of `Fin n` is `swapIdx`. -/
theorem val_swap {n : ℕ} (r i a : Fin n) : ((Equiv.swap r i a : Fin n) : ℕ) = swapIdx r i a := by
  rw [Equiv.swap_apply_def, swapIdx]
  split_ifs <;> simp_all [Fin.ext_iff]

/-- Adding to every row `a` the multiple `u a` of row `r`. -/
theorem rankOne_mul_apply {n : ℕ} (u : Fin n → K) (r : Fin n) (X : Matrix (Fin n) (Fin n) K)
    (a b : Fin n) :
    (((1 : Matrix (Fin n) (Fin n) K) +
      replicateCol Unit u * replicateRow Unit (Pi.single r (1 : K))) * X) a b =
      X a b + u a * X r b := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  simp [Matrix.mul_apply, Pi.single_apply]

/-- **The determinant after one elimination step** at a nonzero pivot `M i c`. -/
theorem det_gjStep {M : ℕ → ℕ → K} {n r i c : ℕ} (hr : r < n) (hi : i < n) (hc : c < n)
    (hp : M i c ≠ 0) :
    (toMat (gjStep M r i c) n n).det = swapSign r i * (M i c)⁻¹ * (toMat M n n).det := by
  obtain ⟨r', rfl⟩ : ∃ r' : Fin n, (r' : ℕ) = r := ⟨⟨r, hr⟩, rfl⟩
  obtain ⟨i', rfl⟩ : ∃ i' : Fin n, (i' : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨c', rfl⟩ : ∃ c' : Fin n, (c' : ℕ) = c := ⟨⟨c, hc⟩, rfl⟩
  set B := (toMat M n n).submatrix (Equiv.swap r' i') id
  set X := B.updateRow r' ((M i' c')⁻¹ • B r')
  set u : Fin n → K := fun a => if a = r' then 0 else -B a c'
  have hB : ∀ a b, B a b = M (swapIdx r' i' a) b := fun a b => by
    simp only [B, submatrix_apply, id, toMat, of_apply, val_swap]
  have hBr : ∀ b, B r' b = M i' b := fun b => by
    rw [hB]; congr 1; simp [swapIdx]
  have hL : (1 + replicateCol Unit u * replicateRow Unit (Pi.single r' (1 : K))).det = 1 := by
    rw [det_one_add_replicateCol_mul_replicateRow, single_dotProduct, one_mul]
    simp [u]
  have hX : X.det = (M i' c')⁻¹ * (B.det) := by
    rw [det_updateRow_smul, updateRow_eq_self]
  have hBd : B.det = swapSign r' i' * (toMat M n n).det := by
    rw [det_permute]
    congr 1
    by_cases h : r' = i'
    · rw [h, Equiv.swap_self, Equiv.Perm.sign_refl, swapSign, ite_eq_left rfl]
      simp
    · rw [Equiv.Perm.sign_swap h, swapSign, ite_eq_right (fun e => h (Fin.ext e))]
      simp
  have hE : toMat (gjStep M r' i' c') n n =
      (1 + replicateCol Unit u * replicateRow Unit (Pi.single r' (1 : K))) * X := by
    ext a b
    rw [rankOne_mul_apply]
    by_cases ha : a = r'
    · subst ha
      simp only [X, u, updateRow_self, ite_true, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul,
        hBr, toMat, of_apply, gjStep]
      rw [div_eq_inv_mul]
    · have ha' : (a : ℕ) ≠ r' := fun e => ha (Fin.ext e)
      simp only [X, u, updateRow_ne ha, updateRow_self, ha, ite_false, Pi.smul_apply,
        smul_eq_mul, hBr, hB, toMat, of_apply, gjStep, ha']
      ring
  rw [hE, det_mul, hL, one_mul, hX, hBd]
  ring

variable [DecidableEq K]

/-- **One column of the elimination with its determinant factor `± p`.** -/
def detCol (n c : ℕ) (s : K × (ℕ → ℕ → K)) : K × (ℕ → ℕ → K) :=
  (if pivRow s.2 n c < n then
    s.1 * (swapSign (rowStart s.2 n c) (pivRow s.2 n c) * s.2 (pivRow s.2 n c) c) else s.1,
   gjCol n c s.2)

/-- **The Gauss–Jordan run with the product of the determinant factors.** -/
def detRun (n : ℕ) (M : ℕ → ℕ → K) : K × (ℕ → ℕ → K) :=
  loopN (fun c s => detCol n c s) n (1, M)

/-- The matrix part of the run is the Gauss–Jordan run. -/
theorem detRun_snd (n : ℕ) (M : ℕ → ℕ → K) (k : ℕ) :
    (loopN (fun c s => detCol n c s) k (1, M)).2 = loopN (gjCol n) k M :=
  (loopN_semiconj Prod.snd (gjCol n) (fun c s => detCol n c s) (1, M) k fun _ _ => rfl).symm

/-- The product of the factors times the determinant of the current matrix is constant. -/
theorem detRun_inv (n : ℕ) (M : ℕ → ℕ → K) :
    ∀ k ≤ n, (loopN (fun c s => detCol n c s) k (1, M)).1 *
      (toMat (loopN (fun c s => detCol n c s) k (1, M)).2 n n).det = (toMat M n n).det
  | 0, _ => one_mul _
  | k + 1, hk => by
    rw [loopN_succ]
    set s := loopN (fun c s => detCol n c s) k (1, M)
    have ih := detRun_inv n M k (by omega)
    unfold detCol
    dsimp only
    unfold gjCol
    split_ifs with hp
    · obtain ⟨h1, h2⟩ := pivRow_spec hp
      rw [det_gjStep (by omega) hp (by omega) h2, ← ih]
      set p := s.2 (pivRow s.2 n k) k
      set g : K := swapSign (rowStart s.2 n k) (pivRow s.2 n k)
      rw [show s.1 * (g * p) * (g * p⁻¹ * (toMat s.2 n n).det) =
        s.1 * (toMat s.2 n n).det * ((g * g) * (p * p⁻¹)) by ring, swapSign_mul_self,
        mul_inv_cancel₀ h2, mul_one, mul_one]
    · exact ih

/-- A strictly increasing sequence of `n` columns below `n` is the identity. -/
theorem pc_eq_self {n : ℕ} {pc : ℕ → ℕ} (hlt : ∀ k < n, pc k < n)
    (hmono : ∀ k l, k < l → l < n → pc k < pc l) {k : ℕ} (hk : k < n) : pc k = k := by
  have up : ∀ k < n, k ≤ pc k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih => intro h; have := hmono k (k + 1) (by omega) h; have := ih (by omega); omega
  have down : ∀ d j, j + d < n → pc j + d ≤ pc (j + d) := by
    intro d
    induction d with
    | zero => intro j _; rfl
    | succ d ih =>
      intro j h
      have := hmono (j + d) (j + d + 1) (by omega) h
      have := ih j (by omega)
      rw [show j + (d + 1) = j + d + 1 by omega]
      omega
  have h1 := down (n - 1 - k) k (by omega)
  have h2 := hlt (k + (n - 1 - k)) (by omega)
  have := up k hk
  omega

/-- **The determinant from the Gauss–Jordan run**: the product of the factors if the run finds
`n` pivots, and `0` otherwise. -/
theorem det_eq_detRun (n : ℕ) (M : ℕ → ℕ → K) :
    (toMat M n n).det = if rowStart (gjRun n n M) n n = n then (detRun n M).1 else 0 := by
  obtain ⟨r, pc, h⟩ := echInv_gjRun M n n
  split_ifs with hn
  · rw [rowStart_eq h] at hn
    subst hn
    have hid : toMat (gjRun r r M) r r = 1 := by
      ext a b
      have := h.unit b b.2 a a.2
      rw [pc_eq_self h.pc_lt h.pc_mono b.2] at this
      rw [toMat, of_apply, this, Matrix.one_apply]
      exact if_congr Fin.ext_iff.symm rfl rfl
    have := detRun_inv r M r le_rfl
    rw [detRun_snd, ← gjRun, hid, det_one, mul_one] at this
    exact this.symm
  · by_contra hd
    have hu : IsUnit (toMat M n n) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    have := rank_of_isUnit _ hu
    rw [Fintype.card_fin, rank_toMat_eq] at this
    exact hn this

end FPPolynomials
