module

public import SchubertCounting.Paper.CountingAdmissible
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The anchor system in blocks and the response maps

Prescribe the anchor blocks `t_j B_j` and solve the anchor equations for the allowed blocks of
`S`; the target has the form `g_e = ∑_j t_j Φ_{ej}(ξ, η)[B_j]`, where `Φ_{ej}(ξ,η)[B]` is the
output at `e` for input `B` at `j` and zero at all other anchors. This linear system makes sense
even for singular inputs: for fixed chart parameters the anchor equations are linear in the
unknown source blocks, with coefficients independent of the anchors, and the same argument
applies to rectangular source blocks, with the first chart acting on the left and the second on
the right.

Over a commutative ring `R`, let `X` be an `n × n` matrix of `ℓ × ℓ` blocks and `Y⁻¹` one of
`h × h` blocks. The source is a list `S` of `ℓ × h` blocks on the allowed positions of (2.10), and
the target block at a lower position `e` is `(X S Y⁻¹)_e = ∑_f X_{e.row, f.row} S_f Y⁻¹_{f.col,
e.col}` (`blockOut`).
* `blockSpaceMap z X Yi`: the matrix of `S ↦ X S Y⁻¹` on the entries (`blockOut_eq_mulVec`);
* `anchorSq z L X Yi`: its rows at the anchors, a square matrix;
* `respMap z L X Yi = blockSpaceMap · anchorSq⁻¹`: the response map; `respBlock e f B` is
  `Φ_{ej}[B]` for the anchor `j` matched with `f`.
* `blockOut_respSource`: the
  source `anchorSq⁻¹ β` solves the anchor equations and its target is `respMap β`;
  `eq_respSource`: it is the only solution; `map_respMap`: `Φ` commutes with ring maps.
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {z : Equiv.Perm (Fin n)} {R : Type*} [CommRing R] {ℓ h : ℕ}

/-- The target block `(X S Y⁻¹)_e = ∑_f X_{e.row, f.row} S_f Y⁻¹_{f.col, e.col}` of a source `S`
of `ℓ × h` blocks on the allowed positions. -/
def blockOut (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R))
    (Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (S : AllowedPos z → Matrix (Fin ℓ) (Fin h) R) (e : LowerPos n) : Matrix (Fin ℓ) (Fin h) R :=
  ∑ f, X e.row f.1.row * S f * Yi f.1.col e.col

variable (z) in
/-- **The matrix of `S ↦ X S Y⁻¹` on the entries of the blocks**: the coefficient of the entry
`(a', c')` of `S_f` in the entry `(a, c)` of the target block at `e` is
`X_{e.row, f.row}(a, a') Y⁻¹_{f.col, e.col}(c', c)`. -/
def blockSpaceMap (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R))
    (Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    Matrix (LowerPos n × (Fin ℓ × Fin h)) (AllowedPos z × (Fin ℓ × Fin h)) R :=
  fun p r => X p.1.row r.1.1.row p.2.1 r.2.1 * Yi r.1.1.col p.1.col r.2.2 p.2.2

/-- The entries of a list of blocks as one vector. -/
def blockVec {ι : Type*} (S : ι → Matrix (Fin ℓ) (Fin h) R) : ι × (Fin ℓ × Fin h) → R :=
  fun r => S r.1 r.2.1 r.2.2

/-- The blocks of a vector of entries. -/
def vecBlock {ι : Type*} (v : ι × (Fin ℓ × Fin h) → R) : ι → Matrix (Fin ℓ) (Fin h) R :=
  fun i a c => v (i, (a, c))

omit [CommRing R] in
/-- Reading a block list as a vector and back gives the block list. -/
theorem vecBlock_blockVec {ι : Type*} (S : ι → Matrix (Fin ℓ) (Fin h) R) :
    vecBlock (blockVec S) = S := rfl

omit [CommRing R] in
/-- Reading a vector as a block list and back gives the vector. -/
theorem blockVec_vecBlock {ι : Type*} (v : ι × (Fin ℓ × Fin h) → R) :
    blockVec (vecBlock v) = v := rfl

/-- `(X S Y⁻¹)_e` in coordinates. -/
theorem blockOut_eq_mulVec (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R))
    (Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (S : AllowedPos z → Matrix (Fin ℓ) (Fin h) R) (e : LowerPos n) (a : Fin ℓ) (c : Fin h) :
    blockOut X Yi S e a c = (blockSpaceMap z X Yi *ᵥ blockVec S) (e, (a, c)) := by
  simp only [blockOut, Matrix.sum_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    blockSpaceMap, blockVec, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

variable {d : ℕ} (L : Label n d)

variable (z) in
/-- **The anchor square**: the rows of `S ↦ X S Y⁻¹` at the anchors (the anchor matched with
the allowed position `f` in the row `(f, ·)`). -/
noncomputable def anchorSq (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R))
    (Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    Matrix (AllowedPos z × (Fin ℓ × Fin h)) (AllowedPos z × (Fin ℓ × Fin h)) R :=
  (blockSpaceMap z X Yi).submatrix (fun p => (anchorRows z L p.1, p.2)) id

variable (z) in
/-- **The response map** `B ↦ (Φ_{ej}[B])`: solve the anchor equations, then evaluate. -/
noncomputable def respMap (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R))
    (Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    Matrix (LowerPos n × (Fin ℓ × Fin h)) (AllowedPos z × (Fin ℓ × Fin h)) R :=
  blockSpaceMap z X Yi * (anchorSq z L X Yi)⁻¹

variable (z) in
/-- **The response `Φ_{ej}[B]`**: the target block at `e` for the input `B` at the anchor matched
with `f` and zero at all other anchors. It is linear in `B` and defined for singular `B`. -/
noncomputable def respBlock (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R))
    (Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (e : LowerPos n)
    (f : AllowedPos z) (B : Matrix (Fin ℓ) (Fin h) R) : Matrix (Fin ℓ) (Fin h) R :=
  fun a c => ∑ a', ∑ c', respMap z L X Yi (e, (a, c)) (f, (a', c')) * B a' c'

variable (z) in
/-- The source solving the anchor equations with anchor blocks `β`. -/
noncomputable def respSource (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R))
    (Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (β : AllowedPos z → Matrix (Fin ℓ) (Fin h) R) : AllowedPos z → Matrix (Fin ℓ) (Fin h) R :=
  vecBlock ((anchorSq z L X Yi)⁻¹ *ᵥ blockVec β)

variable {X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R)}
  {Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}

/-- The anchor rows of the target are the anchor rows of the square. -/
theorem blockOut_anchorRows (S : AllowedPos z → Matrix (Fin ℓ) (Fin h) R) (f : AllowedPos z)
    (a : Fin ℓ) (c : Fin h) :
    blockOut X Yi S (anchorRows z L f) a c = (anchorSq z L X Yi *ᵥ blockVec S) (f, (a, c)) := by
  rw [blockOut_eq_mulVec]; rfl

variable (hU : IsUnit (anchorSq z L X Yi).det)
include hU

/-- **The source `anchorSq⁻¹ β` solves the anchor equations**: its anchor target blocks are
`β`, and its target is `respMap β`. -/
theorem blockOut_respSource (β : AllowedPos z → Matrix (Fin ℓ) (Fin h) R) :
    (∀ f, blockOut X Yi (respSource z L X Yi β) (anchorRows z L f) = β f) ∧
    ∀ e a c, blockOut X Yi (respSource z L X Yi β) e a c =
      ∑ f, respBlock z L X Yi e f (β f) a c := by
  refine ⟨fun f => ?_, fun e a c => ?_⟩
  · ext a c
    rw [blockOut_anchorRows, respSource, blockVec_vecBlock, mulVec_mulVec,
      mul_nonsing_inv _ hU, one_mulVec]
    rfl
  · rw [blockOut_eq_mulVec, respSource, blockVec_vecBlock, mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, respBlock, Fintype.sum_prod_type, blockVec, respMap]

/-- **Uniqueness**: a source whose anchor target blocks are `β` is `respSource β`. -/
theorem eq_respSource {S β : AllowedPos z → Matrix (Fin ℓ) (Fin h) R}
    (hS : ∀ f, blockOut X Yi S (anchorRows z L f) = β f) : S = respSource z L X Yi β := by
  have hv : anchorSq z L X Yi *ᵥ blockVec S = blockVec β := by
    funext ⟨f, a, c⟩
    rw [← blockOut_anchorRows, hS]
    rfl
  rw [respSource, ← hv, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec, vecBlock_blockVec]

omit hU in
/-- The inverse of a matrix with unit determinant commutes with ring maps. -/
theorem inv_map_of_isUnit {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : R →+* S) (A : Matrix ι ι R) (hA : IsUnit A.det) : (A.map φ)⁻¹ = A⁻¹.map φ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
    Matrix.nonsing_inv_mul _ hA, map_one]

/-- **The response map commutes with ring maps** of the coefficients: its Taylor coefficients are
computed from those of the chart matrices alone (they do not involve the anchors). -/
theorem map_respMap {S : Type*} [CommRing S] (φ : R →+* S) :
    (respMap z L X Yi).map φ =
      respMap z L (X.map (fun M => M.map φ)) (Yi.map fun M => M.map φ) := by
  have hB : (blockSpaceMap z X Yi).map φ =
      blockSpaceMap z (X.map (fun M => M.map φ)) (Yi.map fun M => M.map φ) := by
    ext p r; simp [blockSpaceMap]
  have hA : (anchorSq z L X Yi).map φ =
      anchorSq z L (X.map (fun M => M.map φ)) (Yi.map fun M => M.map φ) := by
    rw [anchorSq, anchorSq, ← hB]; rfl
  rw [respMap, respMap, Matrix.map_mul, ← inv_map_of_isUnit φ _ hU, hA, hB]

end Counting
