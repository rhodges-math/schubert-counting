module

public import SchubertCounting.Paper.CountingProbePairCodeAgreeXStep
public import SchubertCounting.Paper.CountingProbePairRunIter

/-!
# One iteration on windows is the iteration step `IterStep` of the run

For a table `T : PTable K (PX × PY)` with `6b` coefficients, `PX = [(m_F + 2) n_X]`,
`PY = [(m_G + 2) n_Y]`, basis indices `e_X = e_Y = 0`: if the coefficient systems of the
iteration are consistent, then `tblIter` on the window of `T` returns the order and the window of
a table `T'` with `IterStep … T T'` (for the Gauss–Jordan solutions `ySol`, `xSol`).

* `tblFlag_zero`: the normalization bit of the run is the bit `ε_0` of both lists.
* `tblIter_iterStep`: **one iteration on windows is `IterStep`**.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix FixedJoin BitStep

variable {K : Type} [Field K] [DecidableEq K] {mF mG nX nY : ℕ}

local notation "PX" => (mF + 2) * nX
local notation "PY" => (mG + 2) * nY

/-- The bit `ε_0` of the run is `[t = 0]`, the normalization bit. -/
theorem tblFlag_zero (m j t : ℕ) (a : ℕ → ℤ) : tblFlag m j t a 0 = decide (t = 0) := by
  simp [tblFlag]

/-- The length of the list of `finishTable`. -/
theorem length_finishTable {ι : Type*} [Fintype ι] (G : ℕ → Matrix ι ι K) (k b : ℕ) (c : ℤ) :
    (finishTable G k b c).coeffs.length = k - 3 * b := by
  simp [finishTable]

/-- **One iteration on windows is `IterStep`**: if the coefficient systems of the update of `Y`
for `T.double` are consistent, and for every solution of them the system of the update of `X`
is consistent, then `tblIter` maps the order and window of `T` to those of a table `T'` with
`6b` coefficients obtained from `T` by one iteration (`IterStep`). -/
theorem tblIter_iterStep (b : ℕ) (c : Bool) (SX : Fin mF → Matrix (Fin PX) (Fin PX) K)
    (SY : Fin mG → Matrix (Fin PY) (Fin PY) K) (hX : 0 < nX) (hY : 0 < nY) (εX εY : ℕ → Bool)
    (hcX : εX 0 = c) (hcY : εY 0 = c) (T : PTable K (Fin PX × Fin PY))
    (hT : T.coeffs.length = 6 * b)
    (hYc : ∃ solY, YSolves SY ⟨0, hY⟩ b (optBits εY) T.double solY)
    (hXc : ∀ solY, YSolves SY ⟨0, hY⟩ b (optBits εY) T.double solY →
      ∃ solX, XSolves SX ⟨0, hX⟩ b (optBits εX)
        (yStepWith b ⟨0, hY⟩ (optBits εY) T.double solY) solX) :
    ∃ T', IterStep SX SY ⟨0, hX⟩ ⟨0, hY⟩ b (optBits εX) (optBits εY) T T' ∧
      T'.coeffs.length = 6 * b ∧
      tblIter b c (tblStepY nY b PX PY SY εY) (tblStepX nX b PY SX εX) (T.ord, tblWin T (6 * b)) =
        (T'.ord, tblWin T' (6 * b)) := by
  have hD : T.double.coeffs.length = 2 * (6 * b) := by simp [PTable.double, hT]
  set solY := ySol b (2 * (6 * b)) SY εY T.double
  have hsY : YSolves SY ⟨0, hY⟩ b (optBits εY) T.double solY := by
    obtain ⟨sol0, h0⟩ := hYc
    intro i j
    rw [hD]
    refine ySol_solves SY εY T.double hD hY i j ⟨sol0 i j, ?_⟩
    have := h0 i j
    rwa [hD] at this
  set T₁ := yStepWith b ⟨0, hY⟩ (optBits εY) T.double solY
  have h₁ : T₁.coeffs.length = 9 * b := by
    simp only [T₁, yStepWith, length_finishTable, hD]
    omega
  set solX := xSol b (9 * b) SX εX T₁
  have hsX : XSolves SX ⟨0, hX⟩ b (optBits εX) T₁ solX := by
    obtain ⟨sol0, h0⟩ := hXc solY hsY
    unfold XSolves at h0 ⊢
    rw [h₁] at h0 ⊢
    exact xSol_solves SX εX T₁ h₁ hX ⟨sol0, h0⟩
  refine ⟨xStepWith b ⟨0, hX⟩ (optBits εX) T₁ solX, ⟨solY, solX, hsY, hsX, rfl⟩, ?_, ?_⟩
  · simp only [xStepWith, length_finishTable, h₁]
    omega
  · simp only [tblIter]
    rw [tblNorm_stepY b c SY εY hcY T hT hY]
    exact tblNorm_stepX b c SX εX hcX T₁ h₁ hX

end Counting.ProbePair
