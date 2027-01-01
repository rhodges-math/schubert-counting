module

public import SchubertCounting.Paper.CountingGaussTransferCyclicPathPolynomials
public import SchubertCounting.Paper.CountingGaussTransferIndependentAnchors

/-!
# Separate coordinates of the cyclic anchors

The split anchor matrices use independent coordinates disjoint from the
chart parameters. Their variables are retained at the zero-increment
endpoint.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix MvPolynomial Incidence Set

variable {n : ℕ} {u v w₀ : Equiv.Perm (Fin n)}
variable {D F c : Type*} [DivisionRing D] [Field F] [Fintype c] [DecidableEq c]

local notation "z" => Fin.revPerm * w₀
local notation "Idx" => ChartAnchorVar u v w₀
local notation "BIdx" => (c × c)
local notation "Vars" => CyclicPathVar u v w₀ c
local notation "Fix" => CyclicFixedVar u v w₀ c
local notation "P" => MvPolynomial Vars F
local notation "P₀" => MvPolynomial Fix F
local notation "RF" => FractionRing (MvPolynomial Vars F)
local notation "RF₀" => FractionRing (MvPolynomial Fix F)
local notation "Cols" => (AllowedPos z × BIdx)
local notation "e" => (cyclicFixedInclusion : Fix → Vars)
local notation "he" => (cyclicFixedInclusion_injective : Function.Injective e)

/-- The independent scalar indices of the generic anchor matrices. -/
def cyclicAnchorCoord : Cols → Vars :=
  fun j => Sum.inr (Sum.inr (Sum.inr j.1), j.2)

omit [Fintype c] [DecidableEq c] in
/-- The anchor coordinates are distinct variables. -/
theorem cyclicAnchorCoord_injective : Function.Injective (cyclicAnchorCoord : Cols → Vars) := by
  intro p q h
  have h' := Sum.inr.inj h
  exact Prod.ext (Sum.inr.inj (Sum.inr.inj (congrArg (fun k : Idx × BIdx => k.1) h')))
    (congrArg (fun k : Idx × BIdx => k.2) h')

/-- The variables in the incidence coefficients, before introducing the
independent coordinates of the anchor matrices. -/
abbrev CyclicIncidenceVar (u v w₀ : Equiv.Perm (Fin n)) (c : Type*) :=
  {i : CyclicPathVar u v w₀ c // i ∉
      range (cyclicAnchorCoord (u := u) (v := v) (w₀ := w₀) (c := c))}

local notation "Ivar" => CyclicIncidenceVar u v w₀ c

omit [Fintype c] [DecidableEq c] in
private theorem keeps_fixed_X (x : Fix) :
    rename e (killCompl (R := F) he (X (e x))) = X (e x) := by
  calc
    _ = rename e (killCompl he (rename e (X x))) := by rw [rename_X]
    _ = _ := by rw [killCompl_rename_app, rename_X]

/-- In split coordinates, the anchor polynomial is its central monomial
times the corresponding linear form in the independent coordinates. -/
theorem cyclicPathAnchorsPoly_formula (φ : D →+* Matrix c c F) (b : BIdx → D) (j : Cols) :
    cyclicPathAnchorsPoly φ b j = X (Sum.inl (Sum.inr (Sum.inr j.1) : Idx)) *
      ∑ k : BIdx, C (φ (b k) j.2.1 j.2.2) * X (cyclicAnchorCoord (u := u) (v := v) (j.1, k)) := by
  let i : Idx := Sum.inr (Sum.inr j.1)
  change ((Matrix.scalar c (X (Sum.inl i : Vars)) *
    coordinateBlockPolynomial φ (fun k : BIdx => (Sum.inr (i, k) : Vars)) b 0 :
      Matrix c c P) j.2.1 j.2.2) = _
  rw [Matrix.scalar_apply, Matrix.diagonal_mul]
  simp [coordinateBlockPolynomial, i, cyclicAnchorCoord]

end Counting.GaussSeries
