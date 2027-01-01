module

public import SchubertCounting.Paper.CountingFullDifferentialPivotValues

/-! # The exact tail identities along logarithmic traces -/

@[expose] public section

namespace Counting.LowerBruhatForm

open Matrix FullDifferential

variable {m : ℕ} {k K V : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V]
local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

private theorem upper_eq_of_lower_perm {A : U} (F G : LowerBruhatForm A)
    (hL : F.lower.val = G.lower.val) (hP : F.perm = G.perm) : F.upper = G.upper := by
  have h := F.factor_eq.symm.trans G.factor_eq
  rw [Units.ext hL, hP] at h
  exact mul_left_cancel h

/-- The selected log-pivot form retains the tail equation for its column step. -/
theorem log_column_select_factors {A : U} (F : LowerBruhatForm A)
    (D : Derivation k K V) (i : Fin m)
    (_h : F.perm (letterRight (n := m + 1) i) < F.perm (letterLeft (n := m + 1) i) ∨
      upperColumnRatio F.upper i = 0) :
    let s := adjSwap (n := m + 1) i
    let P := permMatrixUnit K (m + 1) s
    ∃ G : LowerBruhatForm (A * P), G.perm = F.perm * s ∧
      F.upper * P = simpleUpperUnit (n := m + 1) i (upperColumnRatio F.upper i) * P * G.upper ∧
      G.logPivots D = F.logPivots D := by
  intro s P
  obtain ⟨G, hp, hl, logEq⟩ := F.log_column_select D i _h
  obtain ⟨G₀, hp₀, hl₀, hEq, _⟩ := F.column_select_data i _h
  have hu := G.upper_eq_of_lower_perm G₀ (hl.trans hl₀.symm) (hp.trans hp₀.symm)
  exact ⟨G, hp, by rwa [hu], logEq⟩

/-- The omitted log-pivot form retains the tail equation and the reflection increment. -/
theorem log_column_omit_factors {A : U} (F : LowerBruhatForm A)
    (D : Derivation k K V) (i : Fin m)
    (_h : F.perm (letterLeft (n := m + 1) i) < F.perm (letterRight (n := m + 1) i))
    (_ht : upperColumnRatio F.upper i ≠ 0) :
    let q := (upperColumnRatio F.upper i)⁻¹
    let s := adjSwap (n := m + 1) i
    let P := permMatrixUnit K (m + 1) s
    ∃ G : LowerBruhatForm (A * P), G.perm = F.perm ∧
      F.upper * P = simpleLowerUnit (n := m + 1) i q * G.upper ∧
      ∃ η : V, Nonempty (PivotExchange (F.logPivots D) (G.logPivots D) (logDerivative D q) η) := by
  intro q s P
  obtain ⟨G, hp, hl, η, e, _, _⟩ := F.log_column_omit D i _h _ht
  obtain ⟨G₀, hp₀, hl₀, hEq, _⟩ := F.column_omit_data i _h _ht
  have hu := G.upper_eq_of_lower_perm G₀ (hl.trans hl₀.symm) (hp.trans hp₀.symm)
  exact ⟨G, hp, by rwa [hu], η, ⟨e⟩⟩

end Counting.LowerBruhatForm
