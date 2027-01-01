module

public import SchubertCounting.Paper.CountingRankDigitWeight
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Group degrees of polynomials in generic matrices (for the weight-change bounds)

For `r` generic `ℓ × ℓ` matrices `X_i` with entries `X_{i,p,q}`, the *group degree*
`grpDeg i m` of a monomial `m` is its degree in the entries of `X_i` (rescaling each generic
first matrix `U_i` by an independent scalar indeterminate `λ_i`, `grpDeg i m` is the exponent of
`λ_i`). `NearDeg d R P` says that every monomial of `P` has group degrees within total distance
`R` of `d`; it is stable under sums and products and passes to determinants.

* `monoWt_costWt`: at costs `a` (the variable `X_{i,p,q}` of weight `a_i`) the weight of a
  monomial is `∑_i a_i grpDeg i m`;
* `NearDeg.det`: if the entries of row `i` of a square are near `dr i` within `R i`, its
  determinant is near `∑ dr i` within `∑ R i`;
* `nearDeg_det_genPoly`, `nearDeg_adj_genPoly`, `nearDeg_genDelta`: the determinant and the
  adjugate of a generic matrix and `Δ = ∏_i det X_i` are homogeneous of the expected degrees.
-/

@[expose] public section

namespace Counting

namespace CostChange

open MvPolynomial Finset Matrix
open scoped Pointwise

variable {k : Type*} [Field k] {r ℓ : ℕ}

/-- The variables of `r` generic `ℓ × ℓ` matrices. -/
abbrev GVar (r ℓ : ℕ) : Type := Fin r × Fin ℓ × Fin ℓ

/-- The degree of a monomial in the entries of the `i`-th generic matrix. -/
def grpDeg (i : Fin r) (m : GVar r ℓ →₀ ℕ) : ℤ := ∑ pq : Fin ℓ × Fin ℓ, (m (i, pq) : ℤ)

/-- The degree in the entries of one generic matrix is additive on monomials. -/
theorem grpDeg_add (i : Fin r) (m m' : GVar r ℓ →₀ ℕ) :
    grpDeg i (m + m') = grpDeg i m + grpDeg i m' := by
  simp [grpDeg, sum_add_distrib]

/-- The weights of the costs `a`: the entries of `X_i` have weight `a_i`. -/
def costWt (a : Fin r → ℤ) : GVar r ℓ → ℤ := fun s => a s.1

/-- At costs `a`, the weight of a monomial is `∑_i a_i grpDeg i m`. -/
theorem monoWt_costWt (a : Fin r → ℤ) (m : GVar r ℓ →₀ ℕ) :
    monoWt (costWt a) m = ∑ i, a i * grpDeg i m := by
  rw [monoWt, Finsupp.sum_fintype _ _ (by simp)]
  simp only [costWt, grpDeg, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => mul_comm _ _

/-- Every monomial of `P` has group degrees within total distance `R` of `d`. -/
def NearDeg (d : Fin r → ℤ) (R : ℤ) (P : MvPolynomial (GVar r ℓ) k) : Prop :=
  ∀ m ∈ P.support, ∑ i, |grpDeg i m - d i| ≤ R

/-- A near-degree bound is preserved under sums. -/
theorem NearDeg.add {d : Fin r → ℤ} {R : ℤ} {P Q : MvPolynomial (GVar r ℓ) k}
    (hP : NearDeg d R P) (hQ : NearDeg d R Q) : NearDeg d R (P + Q) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h | h
  exacts [hP m h, hQ m h]

/-- Near-degree bounds add under products. -/
theorem NearDeg.mul {d d' : Fin r → ℤ} {R R' : ℤ} {P Q : MvPolynomial (GVar r ℓ) k}
    (hP : NearDeg d R P) (hQ : NearDeg d' R' Q) : NearDeg (d + d') (R + R') (P * Q) := by
  classical
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul P Q hm)
  calc ∑ i, |grpDeg i (m₁ + m₂) - (d + d') i|
      ≤ ∑ i, (|grpDeg i m₁ - d i| + |grpDeg i m₂ - d' i|) := sum_le_sum fun i _ => by
        rw [grpDeg_add, Pi.add_apply, add_sub_add_comm]; exact abs_add_le _ _
    _ ≤ R + R' := by rw [sum_add_distrib]; exact add_le_add (hP m₁ hm₁) (hQ m₂ hm₂)

/-- The zero polynomial satisfies every near-degree bound. -/
theorem NearDeg.zero (d : Fin r → ℤ) (R : ℤ) : NearDeg d R (0 : MvPolynomial (GVar r ℓ) k) :=
  fun m hm => by simp at hm

/-- Constants have near-degree `0`. -/
theorem nearDeg_C (c : k) : NearDeg (0 : Fin r → ℤ) 0 (C c : MvPolynomial (GVar r ℓ) k) := by
  classical
  intro m hm
  have := Finset.mem_singleton.mp (support_monomial_subset hm)
  subst this
  simp [grpDeg]

/-- Variables of the group have near-degree `1`. -/
theorem nearDeg_X (s : GVar r ℓ) :
    NearDeg (Pi.single s.1 1) 0 (X s : MvPolynomial (GVar r ℓ) k) := by
  classical
  intro m hm
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
  rw [abs_eq_zero, sub_eq_zero, grpDeg]
  obtain ⟨i₀, pq₀⟩ := s
  by_cases hi : i = i₀
  · subst hi
    rw [Pi.single_eq_same, Finset.sum_eq_single pq₀ (fun b _ hb => by
      simp [hb.symm]) (by simp)]
    simp
  · rw [Pi.single_eq_of_ne hi]
    exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hi]

/-- Near-degree bounds can be enlarged. -/
theorem NearDeg.mono {d : Fin r → ℤ} {R R' : ℤ} {P : MvPolynomial (GVar r ℓ) k}
    (h : NearDeg d R P) (hR : R ≤ R') : NearDeg d R' P := fun m hm => (h m hm).trans hR

/-- Near-degree bounds transfer along equal polynomials. -/
theorem NearDeg.congr {d d' : Fin r → ℤ} {R : ℤ} {P : MvPolynomial (GVar r ℓ) k}
    (h : NearDeg d R P) (hd : d = d') : NearDeg d' R P := hd ▸ h

/-- Moving the center from `d` to `d'` costs `∑ |d i - d' i|`. -/
theorem NearDeg.weaken {d : Fin r → ℤ} {R : ℤ} {P : MvPolynomial (GVar r ℓ) k}
    (h : NearDeg d R P) (d' : Fin r → ℤ) : NearDeg d' (R + ∑ i, |d i - d' i|) P := by
  intro m hm
  calc ∑ i, |grpDeg i m - d' i| ≤ ∑ i, (|grpDeg i m - d i| + |d i - d' i|) :=
        sum_le_sum fun i _ => by
          rw [show grpDeg i m - d' i = (grpDeg i m - d i) + (d i - d' i) by ring]
          exact abs_add_le _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add_left (h m hm) _

/-- Multiplying by a constant keeps a near-degree bound. -/
theorem NearDeg.C_mul {d : Fin r → ℤ} {R : ℤ} {P : MvPolynomial (GVar r ℓ) k}
    (h : NearDeg d R P) (c : k) : NearDeg d R (C c * P) := by
  have := (nearDeg_C c).mul h
  rwa [zero_add, zero_add] at this

/-- Near-degree bounds of the terms bound the sum. -/
theorem NearDeg.sum {α : Type*} {s : Finset α} {d : Fin r → ℤ} {R : ℤ}
    {f : α → MvPolynomial (GVar r ℓ) k} (h : ∀ a ∈ s, NearDeg d R (f a)) :
    NearDeg d R (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact NearDeg.zero d R
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

/-- Near-degree bounds, centers and radii add over finite products. -/
theorem NearDeg.prod {α : Type*} {s : Finset α} {d : α → Fin r → ℤ} {R : α → ℤ}
    {f : α → MvPolynomial (GVar r ℓ) k} (h : ∀ a ∈ s, NearDeg (d a) (R a) (f a)) :
    NearDeg (∑ a ∈ s, d a) (∑ a ∈ s, R a) (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    simpa using nearDeg_C (r := r) (ℓ := ℓ) (1 : k)
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun b hb => h b (mem_insert_of_mem hb))

/-- **Determinants.** If the entries of row `i` are near `dr i` within `R i`, the determinant is
near `∑ dr i` within `∑ R i`. -/
theorem NearDeg.det {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (GVar r ℓ) k)) (dr : n → Fin r → ℤ) (R : n → ℤ)
    (h : ∀ i j, NearDeg (dr i) (R i) (M i j)) : NearDeg (∑ i, dr i) (∑ i, R i) M.det := by
  rw [det_apply]
  refine NearDeg.sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : k →+* MvPolynomial (GVar r ℓ) k)]
  refine NearDeg.C_mul ?_ _
  have := NearDeg.prod (s := univ) (d := fun i => dr (σ i)) (R := fun i => R (σ i))
    (f := fun i => M (σ i) i) fun i _ => h (σ i) i
  rwa [Equiv.sum_comp σ dr, Equiv.sum_comp σ R] at this

/-- The polynomial generic matrix `X_i`. -/
noncomputable def genPoly (i : Fin r) : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (GVar r ℓ) k) :=
  fun p q => X (i, p, q)

/-- `Δ = ∏_i det X_i`. -/
noncomputable def genDelta : MvPolynomial (GVar r ℓ) k := ∏ i, (genPoly (k := k) (ℓ := ℓ) i).det

/-- `det X_i` is homogeneous of degree `ℓ` in the entries of `X_i`. -/
theorem nearDeg_det_genPoly (i : Fin r) :
    NearDeg (ℓ • Pi.single i 1) 0 (genPoly (k := k) (ℓ := ℓ) i).det := by
  have := NearDeg.det (genPoly (k := k) (ℓ := ℓ) i) (fun _ => Pi.single i 1) (fun _ => 0)
    fun p q => nearDeg_X (i, p, q)
  simpa using this

/-- The adjugate entries of `X_i` are homogeneous of degree `ℓ - 1` in the entries of `X_i`. -/
theorem nearDeg_adj_genPoly (i : Fin r) (p q : Fin ℓ) :
    NearDeg (∑ row : Fin ℓ, if row = q then 0 else Pi.single i 1) 0
      ((genPoly (k := k) (ℓ := ℓ) i).adjugate p q) := by
  classical
  rw [adjugate_apply]
  have := NearDeg.det ((genPoly (k := k) (ℓ := ℓ) i).updateRow q (Pi.single p 1))
    (fun row => if row = q then 0 else Pi.single i 1) (fun _ => 0) fun row col => by
      by_cases hrow : row = q
      · subst hrow
        rw [updateRow_self, ite_eq_left rfl]
        by_cases hc : col = p
        · subst hc; rw [Pi.single_eq_same]; simpa using nearDeg_C (r := r) (ℓ := ℓ) (1 : k)
        · rw [Pi.single_eq_of_ne hc]; exact NearDeg.zero _ _
      · rw [updateRow_ne hrow, ite_eq_right hrow]
        exact nearDeg_X (i, row, col)
  simpa using this

/-- `Δ` is homogeneous of degree `ℓ` in the entries of every `X_i`. -/
theorem nearDeg_genDelta :
    NearDeg (fun _ => (ℓ : ℤ)) 0 (genDelta (k := k) (r := r) (ℓ := ℓ)) := by
  have := NearDeg.prod (s := (univ : Finset (Fin r)))
    (f := fun i => (genPoly (k := k) (ℓ := ℓ) i).det)
    (d := fun i => ℓ • Pi.single i 1) (R := fun _ => 0)
    fun i _ => nearDeg_det_genPoly (k := k) (ℓ := ℓ) i
  refine (this.mono (by simp)).congr (funext fun t => ?_)
  simp [Finset.sum_apply, Pi.single_apply]

/-- The generic matrices have nonzero determinant. -/
theorem det_genPoly_ne_zero (i : Fin r) : (genPoly (k := k) (ℓ := ℓ) i).det ≠ 0 := by
  have h := det_mvPolynomialX_ne_zero (Fin ℓ) k
  have he : genPoly (k := k) (ℓ := ℓ) i =
      (mvPolynomialX (Fin ℓ) (Fin ℓ) k).map (rename fun pq => (i, pq)) := by
    ext p q
    simp [genPoly, mvPolynomialX]
  intro h0
  rw [he] at h0
  refine h (rename_injective (fun pq : Fin ℓ × Fin ℓ => (i, pq))
    (fun a b hab => by simpa using hab) ?_)
  rw [map_zero, ← h0]
  exact AlgHom.map_det _ _

/-- `Δ ≠ 0`. -/
theorem genDelta_ne_zero : genDelta (k := k) (r := r) (ℓ := ℓ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => det_genPoly_ne_zero i

end CostChange

end Counting
