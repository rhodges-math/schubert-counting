module

public import SchubertCounting.Paper.CountingGaussTransferCyclicPathRigidity
public import SchubertCounting.Paper.CountingGaussTransferTensorSupport
public import SchubertCounting.Paper.CountingGaussTransferMarkedEndpoint

/-!
# Polynomial models for the cyclic incidence path

The symbolic split incidence and anchors are polynomial. Their retained
coordinate field keeps the scalar chart parameters and the independent
anchor coordinates while setting all increments to zero.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix MvPolynomial Incidence Set BruhatIntervals.TypeA
open scoped Kronecker

variable {n : ℕ} {u v w₀ : Equiv.Perm (Fin n)}
variable {D F c : Type*} [DivisionRing D] [Field F] [Fintype c] [DecidableEq c]

local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w₀
local notation "Idx" => ChartAnchorVar u v w₀
local notation "BIdx" => (c × c)
local notation "Vars" => CyclicPathVar u v w₀ c
local notation "P" => MvPolynomial Vars F
local notation "RF" => FractionRing (MvPolynomial Vars F)
local notation "Rows" => (LowerPos n × BIdx)
local notation "Cols" => (AllowedPos z × BIdx)

/-- The symbolic split block for a parameter or anchor, with polynomial entries. -/
noncomputable def cyclicPathBlockPoly (φ : D →+* Matrix c c F) (b : BIdx → D)
    (a₀ : D) (i : Idx) : Matrix c c P :=
  Matrix.scalar c (MvPolynomial.X (Sum.inl i)) *
    coordinateBlockPolynomial φ (fun k => Sum.inr (i, k)) b a₀

/-- The first chart factor `shearX a z` at the symbolic split blocks of the first
parameters, with polynomial entries. -/
noncomputable def cyclicPathXPoly (φ : D →+* Matrix c c F) (b : BIdx → D) :
    Matrix (Fin n) (Fin n) (Matrix c c P) :=
  shearX a z (extendParams fun i => cyclicPathBlockPoly φ b 1 (Sum.inl i : Idx))

/-- The second chart factor `shearXInv a′ z` at the symbolic split blocks of the second
parameters, with polynomial entries. -/
noncomputable def cyclicPathYPoly (φ : D →+* Matrix c c F) (b : BIdx → D) :
    Matrix (Fin n) (Fin n) (Matrix c c P) :=
  shearXInv a′ z (extendParams fun i => cyclicPathBlockPoly φ b 1 (Sum.inr (Sum.inl i) : Idx))

/-- The split path incidence, with polynomial entries. -/
noncomputable def cyclicPathIncidencePoly (φ : D →+* Matrix c c F) (b : BIdx → D) :
    Matrix Rows Cols P :=
  tensorIncidence z (cyclicPathXPoly φ b) (cyclicPathYPoly φ b)

/-- Polynomial left inverse on the allowed support. -/
noncomputable def cyclicPathSupportInversePoly (φ : D →+* Matrix c c F) (b : BIdx → D) :
    Matrix Cols Cols P :=
  tensorSupportInverse z (cyclicPathXPoly φ b) (cyclicPathYPoly φ b)

/-- The polynomial vector of independent anchor blocks. -/
noncomputable def cyclicPathAnchorsPoly (φ : D →+* Matrix c c F) (b : BIdx → D) : Cols → P :=
  fun j => (cyclicPathBlockPoly φ b 0 (Sum.inr (Sum.inr j.1) : Idx)) j.2.1 j.2.2

private theorem cyclicPathBlockPoly_algebraMap (φ : D →+* Matrix c c F) (b : BIdx → D)
    (a₀ : D) (i : Idx) :
    (cyclicPathBlockPoly φ b a₀ i).map (algebraMap P RF) = cyclicPathBlock φ b a₀ i := by
  simp only [cyclicPathBlockPoly, cyclicPathBlock, Matrix.map_mul, coordinateBlockFraction]
  congr 1
  rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_map (map_zero _)]

private theorem map_extendParams {L M : Type*} [Ring L] [Ring M] (f : L →+* M)
    {d : ℕ} (x : Fin d → L) : f ∘ extendParams x = extendParams (f ∘ x) := by
  funext j
  simp only [Function.comp_apply, extendParams]
  split_ifs <;> simp

/-- The symbolic rational incidence is the image of its polynomial form. -/
theorem cyclicPathIncidencePoly_algebraMap (φ : D →+* Matrix c c F) (b : BIdx → D) :
    (cyclicPathIncidencePoly φ b).map (algebraMap P RF) = cyclicPathIncidence φ b := by
  let f : Matrix c c P →+* Matrix c c RF := (algebraMap P RF).mapMatrix
  have h₁ : (cyclicPathXPoly φ b).map f =
      shearX a z (extendParams fun i => cyclicPathBlock φ b 1 (Sum.inl i : Idx)) := by
    simp only [cyclicPathXPoly, shearX]
    rw [shearList_map, map_extendParams]
    refine congrArg (fun xs => shearList 1 (insertionWord a) (scanChoices a z) (extendParams xs)) ?_
    exact funext fun i => cyclicPathBlockPoly_algebraMap φ b 1 (Sum.inl i)
  have h₂ : (cyclicPathYPoly φ b).map f =
      shearXInv a′ z (extendParams fun i => cyclicPathBlock φ b 1 (Sum.inr (Sum.inl i) : Idx)) := by
    simp only [cyclicPathYPoly, shearXInv]
    rw [shearListInv_map, map_extendParams]
    refine congrArg
        (fun xs => shearListInv 1 (insertionWord a′) (scanChoices a′ z) (extendParams xs)) ?_
    exact funext fun i => cyclicPathBlockPoly_algebraMap φ b 1 (Sum.inr (Sum.inl i))
  apply Matrix.ext
  intro p q
  have hx := congrArg (fun M => M p.1.row q.1.1.row p.2.1 q.2.1) h₁
  have hy := congrArg (fun M => M q.1.1.col p.1.col q.2.2 p.2.2) h₂
  change (algebraMap P RF) ((cyclicPathXPoly φ b p.1.row q.1.1.row ⊗ₖ
    (cyclicPathYPoly φ b q.1.1.col p.1.col)ᵀ) p.2 q.2) =
      ((shearX a z (extendParams fun i => cyclicPathBlock φ b 1 (Sum.inl i : Idx))
          p.1.row q.1.1.row) ⊗ₖ
        (shearXInv a′ z (extendParams fun i => cyclicPathBlock φ b 1 (Sum.inr (Sum.inl i) : Idx))
          q.1.1.col p.1.col)ᵀ) p.2 q.2
  simpa only [Matrix.map_apply, RingHom.mapMatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, map_mul, f] using congrArg₂ (· * ·) hx hy

/-- The fixed variables are all central chart and anchor monomials, together
with the independent scalar coordinates of the anchor matrices. -/
abbrev CyclicFixedVar (u v w₀ : Equiv.Perm (Fin n)) (c : Type*) :=
  ChartAnchorVar u v w₀ ⊕ (AllowedPos (Fin.revPerm * w₀) × (c × c))

local notation "Fix" => CyclicFixedVar u v w₀ c

/-- Inclusion of the retained variables into the full cyclic path. -/
def cyclicFixedInclusion : Fix → Vars
  | Sum.inl i => Sum.inl i
  | Sum.inr (i, k) => Sum.inr (Sum.inr (Sum.inr i), k)

omit [Fintype c] [DecidableEq c] in
/-- The inclusion of the retained variables is injective. -/
theorem cyclicFixedInclusion_injective :
    Function.Injective (cyclicFixedInclusion : Fix → Vars) := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · have hp := Sum.inr.inj h
    exact congrArg Sum.inr (Prod.ext
      (Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst hp))) (congrArg (fun p : Idx × BIdx => p.2) hp))

omit [Fintype c] [DecidableEq c] in
/-- The coordinate slopes are the degree costs of the deleted variables. -/
theorem cyclicCoordinateSlope_eq_deletedDegree :
    gaussCosts (cyclicCoordinateSlope : Vars → ℚ) =
        deletedDegree (cyclicFixedInclusion : Fix → Vars) := by
  classical
  unfold deletedDegree
  congr 1
  funext i
  rcases i with i | ⟨i, k⟩
  · rw [ite_eq_left ⟨Sum.inl i, rfl⟩]
    rfl
  rcases i with i | (i | i)
  · rw [ite_eq_right (show Sum.inr (Sum.inl i, k) ∉ range (cyclicFixedInclusion : Fix → Vars) by
      rintro ⟨t, ht⟩
      cases t <;> simp [cyclicFixedInclusion] at ht)]
    rfl
  · rw [ite_eq_right
      (show Sum.inr (Sum.inr (Sum.inl i), k) ∉ range (cyclicFixedInclusion : Fix → Vars) by
      rintro ⟨t, ht⟩
      cases t <;> simp [cyclicFixedInclusion] at ht)]
    rfl
  · rw [ite_eq_left ⟨Sum.inr (i, k), rfl⟩]
    rfl

end Counting.GaussSeries
