module

public import SchubertCounting.Paper.CountingGaussTransferCyclicPathEndpoint

/-!
# Scalar incidence at the cyclic endpoint

After all increments are set to zero, the two chart matrices have scalar
blocks. The split tensor incidence is the scalar incidence tensored with
the identity on the packed matrix coordinates.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix MvPolynomial Incidence Set
open scoped Kronecker

variable {n : ℕ} {u v w₀ : Equiv.Perm (Fin n)}
variable {D F c : Type*} [DivisionRing D] [Field F] [Fintype c] [DecidableEq c]

local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w₀
local notation "Idx" => ChartAnchorVar u v w₀
local notation "BIdx" => (c × c)
local notation "Vars" => CyclicPathVar u v w₀ c
local notation "Fix" => CyclicFixedVar u v w₀ c
local notation "P" => MvPolynomial Vars F
local notation "P₀" => MvPolynomial Fix F
local notation "RF₀" => FractionRing (MvPolynomial Fix F)
local notation "e" => (cyclicFixedInclusion : Fix → Vars)
local notation "he" => (cyclicFixedInclusion_injective : Function.Injective e)
local notation "Rows" => (LowerPos n × BIdx)
local notation "Cols" => (AllowedPos z × BIdx)

private noncomputable def endpointEvaluation : P →+* RF₀ :=
  (algebraMap P₀ RF₀).comp (killCompl he).toRingHom

/-- The variable of the parameter or anchor `i`, as a rational function in the retained
variables. -/
noncomputable def endpointMonomial (i : Idx) : RF₀ :=
  algebraMap P₀ RF₀ (X (Sum.inl i))

omit [Fintype c] [DecidableEq c] in
private theorem endpointEvaluation_fixed (i : Idx) :
    endpointEvaluation (F := F) (u := u) (v := v) (w₀ := w₀) (c := c) (X (Sum.inl i)) =
        endpointMonomial (F := F) (c := c) i := by
  change (algebraMap P₀ RF₀) (killCompl he (X (e (Sum.inl i)))) = _
  conv_lhs => rw [← rename_X e (Sum.inl i), killCompl_rename_app]
  rfl

omit [Fintype c] [DecidableEq c] in
private theorem endpointEvaluation_deleted (i : Vars) (hi : i ∉ range e) :
    endpointEvaluation (F := F) (u := u) (v := v) (w₀ := w₀) (c := c) (X i) = 0 := by
  simp [endpointEvaluation, killCompl, hi]

private theorem endpointEvaluation_block (φ : D →+* Matrix c c F) (b : BIdx → D) (i : Idx)
    (hi : ∀ k : BIdx, Sum.inr (i, k) ∉ range e) :
    ((Matrix.scalar c (X (Sum.inl i)) *
      coordinateBlockPolynomial φ (fun k => (Sum.inr (i, k) : Vars)) b 1) : Matrix c c P).map
        (endpointEvaluation (F := F) (u := u) (v := v) (w₀ := w₀) (c := c)) =
            Matrix.scalar c (endpointMonomial (F := F) (c := c) i) := by
  rw [Matrix.map_mul]
  have hx : (Matrix.scalar c (X (Sum.inl i))).map
      (endpointEvaluation (F := F) (u := u) (v := v) (w₀ := w₀) (c := c)) =
      Matrix.scalar c (endpointMonomial (F := F) (c := c) i) := by
    simp only [Matrix.scalar_apply, Matrix.diagonal_map (map_zero _), endpointEvaluation_fixed]
  have hy : (coordinateBlockPolynomial φ (fun k => (Sum.inr (i, k) : Vars)) b 1).map
      (endpointEvaluation (F := F) (u := u) (v := v) (w₀ := w₀) (c := c)) = 1 := by
    apply Matrix.ext
    intro j k
    have hdel (l : BIdx) : endpointEvaluation (F := F) (X (Sum.inr (i, l) : Vars)) = 0 :=
      endpointEvaluation_deleted _ (hi l)
    simp only [coordinateBlockPolynomial, Matrix.map_apply, map_add, map_sum, map_mul, hdel,
      mul_zero, Finset.sum_const_zero, add_zero, map_one, Matrix.one_apply]
    split_ifs <;> simp [endpointEvaluation]
  rw [hx, hy, mul_one]

private theorem map_extendParams {L M : Type*} [Ring L] [Ring M] (f : L →+* M)
    {d : ℕ} (x : Fin d → L) : f ∘ extendParams x = extendParams (f ∘ x) := by
  funext j
  simp only [Function.comp_apply, extendParams]
  split_ifs <;> simp

/-- The scalar incidence with chart parameters the fixed central monomials. -/
noncomputable def cyclicFixedScalarIncidence : Matrix (LowerPos n) (AllowedPos z) RF₀ :=
  Incidence.operator a a′ z
    (extendParams fun i => endpointMonomial (Sum.inl i))
    (extendParams fun i => endpointMonomial (Sum.inr (Sum.inl i)))

/-- The zero-increment split incidence is the scalar incidence tensored
with the identity on the matrix-coordinate space. -/
theorem cyclicFixedIncidence_eq_kronecker (φ : D →+* Matrix c c F) (b : BIdx → D) :
    cyclicFixedIncidence φ b = (cyclicFixedScalarIncidence (F := F) ⊗ₖ (1 : Matrix BIdx BIdx RF₀) :
      Matrix Rows Cols RF₀) := by
  let f : Matrix c c P →+* Matrix c c RF₀ :=
      (endpointEvaluation (F := F) (u := u) (v := v) (w₀ := w₀) (c := c)).mapMatrix
  let sc : RF₀ →+* Matrix c c RF₀ := Matrix.scalar c
  let x₁ (i : Fin (paramCount a z)) : Matrix c c P :=
    Matrix.scalar c (X (Sum.inl (Sum.inl i : Idx))) *
      coordinateBlockPolynomial φ (fun k => Sum.inr ((Sum.inl i : Idx), k)) b 1
  let y₁ (i : Fin (paramCount a′ z)) : Matrix c c P :=
    Matrix.scalar c (X (Sum.inl (Sum.inr (Sum.inl i) : Idx))) *
      coordinateBlockPolynomial φ (fun k => Sum.inr ((Sum.inr (Sum.inl i) : Idx), k)) b 1
  let x (i : Fin (paramCount a z)) : RF₀ := endpointMonomial (Sum.inl i)
  let y (i : Fin (paramCount a′ z)) : RF₀ := endpointMonomial (Sum.inr (Sum.inl i))
  have hx (i : Fin (paramCount a z)) : f (x₁ i) = sc (x i) := by
    apply endpointEvaluation_block
    intro k
    rintro ⟨j, hj⟩
    cases j <;> cases hj
  have hy (i : Fin (paramCount a′ z)) : f (y₁ i) = sc (y i) := by
    apply endpointEvaluation_block
    intro k
    rintro ⟨j, hj⟩
    cases j <;> cases hj
  have hX : (shearX a z (extendParams x₁)).map f = (shearX a z (extendParams x)).map sc := by
    simp only [shearX]
    rw [shearList_map, shearList_map, map_extendParams, map_extendParams]
    exact congrArg (fun p =>
        shearList 1 (insertionWord a) (scanChoices a z) (extendParams p)) (funext hx)
  have hY : (shearXInv a′ z (extendParams y₁)).map f =
      (shearXInv a′ z (extendParams y)).map sc := by
    simp only [shearXInv]
    rw [shearListInv_map, shearListInv_map, map_extendParams, map_extendParams]
    exact congrArg (fun p =>
        shearListInv 1 (insertionWord a′) (scanChoices a′ z) (extendParams p)) (funext hy)
  let X₁ := shearX a z (extendParams x₁)
  let Y₁ := shearXInv a′ z (extendParams y₁)
  apply Matrix.ext
  intro p q
  change endpointEvaluation (F := F) ((tensorIncidence z X₁ Y₁) p q) =
    ((Incidence.operator a a′ z (extendParams x) (extendParams y)) ⊗ₖ
        (1 : Matrix BIdx BIdx RF₀)) p q
  have hxp := congrArg (fun M => M p.1.row q.1.1.row p.2.1 q.2.1) hX
  have hyp := congrArg (fun M => M q.1.1.col p.1.col q.2.2 p.2.2) hY
  simp only [Matrix.map_apply, f, RingHom.mapMatrix_apply] at hxp hyp
  simp only [tensorIncidence, Matrix.kroneckerMap_apply, Matrix.transpose_apply, map_mul, X₁, Y₁]
  rw [hxp, hyp]
  change sc (shearX a z (extendParams x) p.1.row q.1.1.row) p.2.1 q.2.1 *
    sc (shearXInv a′ z (extendParams y) q.1.1.col p.1.col) q.2.2 p.2.2 =
      _ * (1 : Matrix BIdx BIdx RF₀) p.2 q.2
  simp only [sc, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Incidence.operator,
    Incidence.entries, Incidence.columnCoeffs_eq, Prod.ext_iff]
  have hrev : q.2.2 = p.2.2 ↔ p.2.2 = q.2.2 := eq_comm
  simp only [hrev]
  by_cases h₁ : p.2.1 = q.2.1 <;> by_cases h₂ : p.2.2 = q.2.2 <;> simp_all

end Counting.GaussSeries
