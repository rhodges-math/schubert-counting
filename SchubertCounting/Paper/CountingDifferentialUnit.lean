module

public import Mathlib.LinearAlgebra.Determinant
public import SchubertCounting.Paper.CountingDifferentialInvert
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# `R_g` is a unit

Relative target coordinates divide `δg_{ij}` by a central scale `s_{ij}` and multiply the dual
covector entry by `s_{ij}`. In these coordinates the term `g_{il} η_{lk} g_{kj}` of
`R_g η = (P_L)_≥ g - g (P_R)_>`, with coefficient `[i ≤ k] - [l < j]`, is divided by `s_{ij} s_{kl}`
(`targetForm_apply_eq_sum`); with `g_{ij} = s_{ij} ĝ_{ij}` this is `relForm`. Over a ring `O` with a
reduction `π : O →+* k` such that elements with invertible reduction are invertible, if `ĝ` reduces
to `I_h` at the lower positions and the relative coefficients reduce to zero where the strict Monge
inequalities (2.46) make them positive in value, then the reduction of `R_g` is upper unitriangular
in row-major order (`relEnd_sub_one_pow`), and `R_g` is a unit (`isUnit_relEnd`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {n h : ℕ}

section Rel

variable {A : Type*} [CommRing A]

/-- `R_g` in relative coordinates: the `(i, j)` entry is the sum over `k, l` of
`([i ≤ k] - [l < j]) ρ_{ijkl} ĝ_{il} η_{lk} ĝ_{kj}`, with relative coefficient `ρ_{ijkl}`. -/
def relForm (G : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) A))
    (ρ : Fin n → Fin n → Fin n → Fin n → A)
    (η : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) A)) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) A) :=
  Matrix.of fun i j => ∑ k, ∑ l,
    (((if i ≤ k then 1 else 0) - if l < j then 1 else 0) * ρ i j k l) • (G i l * η l k * G k j)

/-- `R_g` in relative coordinates on the lower positions, with covectors on the upper ones. -/
def relEnd (G : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) A))
    (ρ : Fin n → Fin n → Fin n → Fin n → A) :
    (LowerIdx n → Matrix (Fin h) (Fin h) A) →ₗ[A] (LowerIdx n → Matrix (Fin h) (Fin h) A) where
  toFun f := lowerRes (relForm G ρ (upperEmb n h A f))
  map_add' f g := funext fun q => by
    simp only [lowerRes, relForm, map_add, Matrix.of_apply, Matrix.add_apply, Matrix.mul_add,
      Matrix.add_mul, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' t f := funext fun q => by
    simp only [lowerRes, relForm, map_smul, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, smul_comm _ t, Finset.smul_sum, Pi.smul_apply, RingHom.id_apply]

/-- The row-major height of a lower position: later positions have smaller height. -/
def lexHeight (q : LowerIdx n) : ℕ := (n - 1 - q.1.1.val) * n + (n - 1 - q.1.2.val)

/-- A position in a later row has smaller height. -/
theorem lexHeight_lt_of_row {q p : LowerIdx n} (h : p.1.1 < q.1.1) :
    lexHeight q < lexHeight p := by
  have hq := q.1.2.isLt
  have e : (n - 1 - q.1.1.val + 1) * n ≤ (n - 1 - p.1.1.val) * n :=
    Nat.mul_le_mul_right _ (by have := q.1.1.isLt; omega)
  rw [Nat.succ_mul] at e
  unfold lexHeight; omega

/-- A position later in the same row has smaller height. -/
theorem lexHeight_lt_of_col {q p : LowerIdx n} (h1 : p.1.1 = q.1.1) (h : p.1.2 < q.1.2) :
    lexHeight q < lexHeight p := by
  unfold lexHeight; rw [h1]; have := q.1.2.isLt; omega

/-- Heights are below `n²`. -/
theorem lexHeight_lt (q : LowerIdx n) : lexHeight q < n * n := by
  have e : (n - 1 - q.1.1.val) * n ≤ (n - 1) * n := Nat.mul_le_mul_right _ (by omega)
  have e2 : (n - 1) * n + n = n * n := by
    rcases n with _ | n
    · exact absurd q.1.1.isLt (Nat.not_lt_zero _)
    · rw [Nat.add_sub_cancel, ← Nat.succ_mul]
  unfold lexHeight; omega

/-- **Unitriangularity**: if `ĝ` is `I_h` on and `0` above the diagonal, `ρ_{ijij} = 1`, and
`ρ_{ijkl} = 0` for `l < j ≤ k < i`, then `R_g - 1` at a position only sees later positions in
row-major order. -/
theorem relEnd_apply_of_later {G : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) A)}
    {ρ : Fin n → Fin n → Fin n → Fin n → A} (hG1 : ∀ i l, l ≤ i → G i l = 1)
    (hG0 : ∀ i l, i < l → G i l = 0) (hρ1 : ∀ i j, ρ i j i j = 1)
    (hρ0 : ∀ i j k l, l < j → j ≤ k → k < i → ρ i j k l = 0)
    {f : LowerIdx n → Matrix (Fin h) (Fin h) A} {p : LowerIdx n}
    (hf : ∀ q, lexHeight q < lexHeight p → f q = 0) : relEnd G ρ f p = f p := by
  obtain ⟨⟨i, j⟩, hji⟩ := p
  change (∑ k : Fin n, ∑ l : Fin n,
    (((if i ≤ k then (1 : A) else 0) - if l < j then 1 else 0) * ρ i j k l) •
      (G i l * upperEmb n h A f l k * G k j)) = f ⟨(i, j), hji⟩
  have hz : ∀ k l, (k, l) ≠ (i, j) →
      (((if i ≤ k then (1 : A) else 0) - if l < j then 1 else 0) * ρ i j k l) •
        (G i l * upperEmb n h A f l k * G k j) = 0 := fun k l hne => by
    by_cases hlk : l ≤ k
    swap; · simp [upperEmb, hlk]
    by_cases hli : l ≤ i
    swap; · rw [hG0 i l (not_le.mp hli)]; simp
    by_cases hjk : j ≤ k
    swap; · rw [hG0 k j (not_le.mp hjk)]; simp
    have hlater : ∀ q : LowerIdx n, q = ⟨(k, l), hlk⟩ → lexHeight q < lexHeight ⟨(i, j), hji⟩ →
        upperEmb n h A f l k = 0 := fun q hq hlt => by
      simp only [upperEmb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hlk, dite_true]
      exact hq ▸ hf q hlt
    rcases lt_trichotomy k i with hki | rfl | hki
    · rcases lt_trichotomy l j with hlj | rfl | hlj
      · rw [hρ0 i j k l hlj hjk hki]; simp
      · simp [not_le.mpr hki]
      · simp [not_le.mpr hki, not_lt.mpr hlj.le]
    · rcases lt_trichotomy l j with hlj | rfl | hlj
      · simp [hlj]
      · exact absurd rfl hne
      · rw [hlater _ rfl (lexHeight_lt_of_col rfl hlj)]; simp
    · rw [hlater _ rfl (lexHeight_lt_of_row hki)]; simp
  rw [Finset.sum_eq_single i (fun k _ hk => Finset.sum_eq_zero fun l _ =>
      hz k l fun e => hk (Prod.mk.inj e).1) (by simp),
    Finset.sum_eq_single j (fun l _ hl => hz i l fun e => hl (Prod.mk.inj e).2) (by simp)]
  simp [hρ1, hG1 i j hji, upperEmb, hji]

/-- `R_g - 1` lowers the height: its `m`th power vanishes at positions of height below `m`. -/
theorem relEnd_sub_one_pow {G : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) A)}
    {ρ : Fin n → Fin n → Fin n → Fin n → A} (hG1 : ∀ i l, l ≤ i → G i l = 1)
    (hG0 : ∀ i l, i < l → G i l = 0) (hρ1 : ∀ i j, ρ i j i j = 1)
    (hρ0 : ∀ i j k l, l < j → j ≤ k → k < i → ρ i j k l = 0) (m : ℕ)
    (f : LowerIdx n → Matrix (Fin h) (Fin h) A) (p : LowerIdx n) (hp : lexHeight p < m) :
    ((relEnd G ρ - 1) ^ m) f p = 0 := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply,
      relEnd_apply_of_later hG1 hG0 hρ1 hρ0 fun q hq => ih q (by omega), sub_self]

/-- **`R_g` is unitriangular**, hence a unit, under the hypotheses of `relEnd_apply_of_later`. -/
theorem isUnit_relEnd {G : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) A)}
    {ρ : Fin n → Fin n → Fin n → Fin n → A} (hG1 : ∀ i l, l ≤ i → G i l = 1)
    (hG0 : ∀ i l, i < l → G i l = 0) (hρ1 : ∀ i j, ρ i j i j = 1)
    (hρ0 : ∀ i j k l, l < j → j ≤ k → k < i → ρ i j k l = 0) : IsUnit (relEnd G ρ) := by
  have hN : IsNilpotent (relEnd G ρ - 1) := ⟨n * n, by
    refine LinearMap.ext fun f => funext fun p => ?_
    exact relEnd_sub_one_pow hG1 hG0 hρ1 hρ0 _ f p (lexHeight_lt p)⟩
  simpa using hN.isUnit_one_add

/-- The `(i, j)` entry of `R_g η = (P_L)_≥ g - g (P_R)_>`: the sum over `k, l` of
`([i ≤ k] - [l < j]) g_{il} η_{lk} g_{kj}`. -/
theorem targetForm_apply_eq_sum {A : Type*} [CommRing A]
    (T η : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) A)) (i j : Fin n) :
    targetForm T η i j = ∑ k, ∑ l,
      ((if i ≤ k then (1 : A) else 0) - if l < j then 1 else 0) • (T i l * η l k * T k j) := by
  simp only [sub_smul, Finset.sum_sub_distrib, targetForm, Matrix.sub_apply, Matrix.mul_apply,
    projGe_apply, projGt_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp [Finset.mul_sum, Matrix.mul_assoc]

end Rel

section Reduce

variable {O k : Type*} [CommRing O] [CommRing k] (π : O →+* k)

omit [CommRing k] in
/-- Coordinates of a matrix in the standard basis. -/
theorem stdBasis_repr_apply' {R : Type*} [CommRing R] (M : Matrix (Fin h) (Fin h) R)
    (r c : Fin h) : (Matrix.stdBasis R (Fin h) (Fin h)).repr M (r, c) = M r c := by
  simp [Matrix.stdBasis]

/-- `R_g` in relative coordinates commutes with ring homomorphisms. -/
theorem mapMatrix_relEnd (G : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) O))
    (ρ : Fin n → Fin n → Fin n → Fin n → O) (f : LowerIdx n → Matrix (Fin h) (Fin h) O)
    (p : LowerIdx n) :
    π.mapMatrix (relEnd G ρ f p) = relEnd (G.map π.mapMatrix) (fun i j k l => π (ρ i j k l))
      (fun q => π.mapMatrix (f q)) p := by
  have hs : ∀ (c : O) (M : Matrix (Fin h) (Fin h) O), π.mapMatrix (c • M) = π c • π.mapMatrix M :=
    fun c M => by ext; simp
  have hu : ∀ l k', π.mapMatrix (upperEmb n h O f l k') =
      upperEmb n h k (fun q => π.mapMatrix (f q)) l k' := fun l k' => by
    simp only [upperEmb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    split_ifs <;> simp
  simp only [relEnd, LinearMap.coe_mk, AddHom.coe_mk, lowerRes, relForm, Matrix.of_apply, map_sum,
    hs, map_mul, map_sub, apply_ite π, map_one, map_zero, hu, Matrix.map_apply]

end Reduce

end Counting
