module

public import SchubertCounting.Paper.CountingPerturbConjLemma

/-! # The common flags of consecutive rows of the rotated flags

A common flag of consecutive rows of the table of rotated flags is `D P_π F` with `F` on the chart
of the old row and `D` diagonal: a reversal (`π = w₀`) or a diagonal (`π = 1`). `FlagRel` records
the situation of such a flag: the parameters `q` of the old chart and `q'` of the new chart,
independent values on both charts, the scalar centers on both charts
(`D P_π X(q) P_{z₁} = X(q') P_{z₂} b₀` and its inverse), and `D' P_{π'} = (D P_π)⁻¹`.
`FlagChange` is the conclusion for the change of chart of such a flag.

The algebra of the rows: `rev_mul_diag` (`P_{w₀} diag(d) = diag(d ∘ w₀) P_{w₀}`),
`upperUni_eq_of_factor` (the upper unitriangular factor of `U P_{w₀} B` is
unique for `B ∈ B⁺`), `isUpperUni_diag_conj` (`τ V τ⁻¹` is upper unitriangular), and
`joinPar` (the list `q = (x, y)` of two parameter lists).
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA SeriesFields

section Rel

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedAddCommGroupWithTop Γ₀] {n : ℕ}

/-- **A common flag of consecutive rows of the rotated flags**: `D P_π F` with `F = X(q) P_{z₁}`
on the old chart and `D = diag(d)`, a reversal or a diagonal, together with independent parameter
values on both charts, the scalar centers on both charts and `D' P_{π'} = (D P_π)⁻¹`. -/
structure FlagRel (v : AddValuation K Γ₀) (a₁ z₁ a₂ z₂ π π' : Equiv.Perm (Fin n))
    (d d' : Fin n → K) (q q' : ℕ → K) : Prop where
  case : (π = Fin.revPerm ∧ π' = Fin.revPerm ∧ a₂ = Fin.revPerm * z₁ ∧
      z₂ = Fin.revPerm * a₁) ∨ (π = 1 ∧ π' = 1 ∧ a₂ = a₁ ∧ z₂ = z₁)
  d_ne : ∀ r, d r ≠ 0
  d'_ne : ∀ r, d' r ≠ 0
  indep : IndepVals fun j : Fin (paramCount a₁ z₁) => v (q j)
  indep' : IndepVals fun j : Fin (paramCount a₂ z₂) => v (q' j)
  q_ne : ∀ i, q i ≠ 0
  q'_ne : ∀ i, q' i ≠ 0
  center : ∃ b₀, InUpperBorel b₀ ∧
    diagonal d * permBlock π * chartMatrix a₁ z₁ q = chartMatrix a₂ z₂ q' * b₀
  center' : ∃ b₀', InUpperBorel b₀' ∧
    diagonal d' * permBlock π' * chartMatrix a₂ z₂ q' = chartMatrix a₁ z₁ q * b₀'
  inv : diagonal d' * permBlock π' * (diagonal d * permBlock π) = 1
  inv' : diagonal d * permBlock π * (diagonal d' * permBlock π') = 1

variable (v : AddValuation K Γ₀) in
/-- **The change of chart of a common flag**: the change of chart `S` and its inverse are
integral without constant terms and mutually inverse, their derivatives are integral and inverse,
the derivative carries the diagonal subspace onto the diagonal subspace, and with the multipliers
varying `S` commutes with the relative diagonal actions. -/
def FlagChange {a₁ z₁ a₂ z₂ : Equiv.Perm (Fin n)}
    (hz₁ : (permutationCoxeterSystem n).BruhatLE z₁ a₁)
    (hz₂ : (permutationCoxeterSystem n).BruhatLE z₂ a₂) (π π' : Equiv.Perm (Fin n))
    (d d' : Fin n → K) (q q' : ℕ → K) (h : ℕ) : Prop :=
    ((∀ p, flagChange hz₂ d π a₁ z₁ q q' h p ∈ intSeries v _ ∧
      constantCoeff (flagChange hz₂ d π a₁ z₁ q q' h p) = 0) ∧
    (∀ p, flagChange hz₁ d' π' a₂ z₂ q' q h p ∈ intSeries v _ ∧
      constantCoeff (flagChange hz₁ d' π' a₂ z₂ q' q h p) = 0) ∧
    (∀ p, MvPowerSeries.subst (flagChange hz₂ d π a₁ z₁ q q' h)
      (flagChange hz₁ d' π' a₂ z₂ q' q h p) = X p) ∧
    (∀ p, MvPowerSeries.subst (flagChange hz₁ d' π' a₂ z₂ q' q h)
      (flagChange hz₂ d π a₁ z₁ q q' h p) = X p) ∧
    derivMat (flagChange hz₁ d' π' a₂ z₂ q' q h) * derivMat (flagChange hz₂ d π a₁ z₁ q q' h) = 1 ∧
    derivMat (flagChange hz₂ d π a₁ z₁ q q' h) * derivMat (flagChange hz₁ d' π' a₂ z₂ q' q h) = 1 ∧
    (∀ p p', 0 ≤ v (derivMat (flagChange hz₂ d π a₁ z₁ q q' h) p p')) ∧
    ∀ p p', 0 ≤ v (derivMat (flagChange hz₁ d' π' a₂ z₂ q' q h) p p')) ∧
    (∀ (l : Fin n × Fin h × Fin h → K) p,
      ∑ k, derivMat (flagChange hz₂ d π a₁ z₁ q q' h) p k * diagVec a₁ z₁ h l k =
        diagVec a₂ z₂ h (fun t => l (π.symm t.1, t.2)) p) ∧
    (∀ m : Fin n × Fin h × Fin h → K, ∃ l : Fin n × Fin h × Fin h → K, ∀ p,
      ∑ k, derivMat (flagChange hz₂ d π a₁ z₁ q q' h) p k * diagVec a₁ z₁ h l k =
        diagVec a₂ z₂ h m p) ∧
    ∀ p, MvPowerSeries.subst (diagRel a₁ z₁ h) (flagChange hz₂ d π a₁ z₁ q q' h p) =
      MvPowerSeries.subst (diagChange hz₂ d π a₁ z₁ q q' h) (diagRel (K := K) a₂ z₂ h p)

end Rel

section Matrices

variable {K : Type*} [Ring K] {n : ℕ}

/-- `P_{w₀} diag(d) = diag(d ∘ w₀) P_{w₀}`. -/
theorem rev_mul_diag (d : Fin n → K) :
    (permBlock Fin.revPerm : Matrix (Fin n) (Fin n) K) * diagonal d =
      diagonal (fun r => d r.rev) * permBlock Fin.revPerm := by
  ext r c
  rw [permBlock_mul_apply, mul_permBlock_apply, diagonal_apply, diagonal_apply]
  simp only [Fin.revPerm_symm, Fin.revPerm_apply]
  by_cases h : r.rev = c
  · subst h
    simp
  · have h' : ¬ r = c.rev := fun h' => h (by rw [h', Fin.rev_rev])
    simp [h, h']

/-- **The upper unitriangular factor of `U P_{w₀} B` is unique** for `B ∈ B⁺` against any upper
triangular `B'`. -/
theorem upperUni_eq_of_factor {U U' B B' : Matrix (Fin n) (Fin n) K} (hU : IsUpperUni U)
    (hU' : IsUpperUni U') (hB : InUpperBorel B) (hB' : IsUpper B')
    (h : U * permBlock Fin.revPerm * B = U' * permBlock Fin.revPerm * B') : U = U' := by
  set P : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
  have hPP : P * P = 1 := permBlock_rev_mul_self
  obtain ⟨Bi, hBi, -, hBr⟩ := hB.exists_inv
  obtain ⟨Ui, hUi, hl, hr⟩ := hU'.exists_inv_uni
  have hM : Ui * U = P * (B' * Bi) * P := by
    calc Ui * U = Ui * U * (P * (B * Bi) * P) := by
          rw [hBr, Matrix.mul_one, hPP, Matrix.mul_one]
      _ = Ui * (U * P * B) * Bi * P := by simp only [Matrix.mul_assoc]
      _ = Ui * U' * P * B' * Bi * P := by rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hl, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hup : IsUpper (B' * Bi) := hB'.mul hBi.1
  have hM1 : Ui * U = 1 := by
    ext r c
    rcases lt_trichotomy r c with hrc | rfl | hrc
    · rw [hM, permBlock_mul_mul_permBlock_apply, Matrix.one_apply_ne hrc.ne]
      exact hup _ _ (by simpa using hrc)
    · rw [IsUpper.mul_apply_self hUi.1 hU.1, hUi.2, hU.2, mul_one, Matrix.one_apply_eq]
    · rw [(hUi.1.mul hU.1) r c hrc, Matrix.one_apply_ne hrc.ne']
  rw [← Matrix.one_mul U, ← hr, Matrix.mul_assoc, hM1, Matrix.mul_one]

/-- `τ V τ⁻¹` is upper unitriangular. -/
theorem isUpperUni_diag_conj {τ τi V : Matrix (Fin n) (Fin n) K} (hτ : IsDiagUnit τ)
    (hτi : ∀ r c : Fin n, r ≠ c → τi r c = 0) (hτr : τ * τi = 1) (hV : IsUpperUni V) :
    IsUpperUni (τ * V * τi) := by
  have h1 : IsUpper τ := isUpper_of_diag hτ.1
  have h2 : IsUpper τi := isUpper_of_diag hτi
  refine ⟨(h1.mul hV.1).mul h2, fun k => ?_⟩
  have hk := congrFun (congrFun hτr k) k
  rw [IsUpper.mul_apply_self h1 h2, Matrix.one_apply_eq] at hk
  rw [IsUpper.mul_apply_self (h1.mul hV.1) h2, IsUpper.mul_apply_self h1 hV.1, hV.2, mul_one, hk]

/-- A diagonal matrix is the diagonal matrix of its diagonal entries. -/
theorem eq_diagonal_of {τ : Matrix (Fin n) (Fin n) K} (hτ : ∀ r c : Fin n, r ≠ c → τ r c = 0) :
    τ = diagonal fun r => τ r r := by
  ext r c
  by_cases h : r = c
  · subst h
    rw [diagonal_apply_eq]
  · rw [hτ r c h, diagonal_apply_ne _ h]

end Matrices

/-- **The list `q = (x, y)`** of two parameter lists, `x` in the first `dx` places. -/
def joinPar {Q : Type*} (dx d : ℕ) (x y : ℕ → Q) : Fin d → Q :=
  fun i => if i.val < dx then x i.val else y (i.val - dx)

end Counting
