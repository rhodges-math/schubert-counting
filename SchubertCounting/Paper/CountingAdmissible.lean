module

public import SchubertCounting.Paper.CountingLabel
public import SchubertCounting.Paper.CountingLabelDegree
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Consistent labels: (2.39) and Definition 2.38

Fix permutations `a, a', z` and the formal shear parameters `q = (x, y)`, the `ℓ(w)` variables of
`ℂ[q] = MvPolynomial (Fin d) ℂ`. For a label `L` with anchors `J`:
* `formalMatrix a a' z`: `M(q)` over `ℂ[q]`.
* `anchorRows z L`: the anchors in order, matched with the allowed positions in their order;
  `anchorMat` is the square `M_J` on the anchor rows and `anchorDet` its determinant.
* `cramerNum`: `D = M · adj(M_J)`, so that `G = M M_J⁻¹ = D / det M_J` (2.39), and by Cramer's rule
  `D_{ej}` is the determinant of `M_J` with the row of `j` replaced by that of `e`
  (`cramerNum_eq_det`). The anchor rows of `D` are `det M_J` times the identity
  (`cramerNum_anchorRows`).
* `monoVal ω L e = ω_{j(e)} + α_e W`: the value `ν μ_e` of the monomial `μ_e = t_{j(e)} q^{α_e}`,
  with `ν t_j = ω_j` and `ν q = W` (2.37).
* `hatVal ω L e f`: the value of `Ĝ_{ej} = μ_e⁻¹ G_{ej} t_j` (2.39) at the anchor `j` of the
  column `f`, by the rules of §2.6: the value of a rational function is the difference of the
  values of its numerator and denominator (`⊤` for `0`).
* `IsConsistent`: **Definition 2.38**. `consistentLabels` and `formulaSum`: the right side of
  (1.6).
-/

@[expose] public section

namespace Counting

open MvPolynomial Matrix

variable {n : ℕ}

/-- **`M(q)` at the formal parameters** `q = (x, y)`, over `ℂ[q]`. -/
noncomputable def formalMatrix (a a' z : Equiv.Perm (Fin n)) :
    Matrix (LowerPos n) (AllowedPos z) (MvPolynomial (Fin (numParams a a' z)) ℂ) :=
  paramMatrix a a' z fun i => X i

variable {d : ℕ}

open Classical in
/-- The anchors of a label in order, matched with the allowed positions in their order (the
column order of `M`, reading report A6); the identity on positions if the numbers differ. -/
noncomputable def anchorRows (z : Equiv.Perm (Fin n)) (L : Label n d) :
    AllowedPos z → LowerPos n :=
  if h : Fintype.card L.Anchor = Fintype.card (AllowedPos z) then
    fun f => (Fintype.orderIsoFinOfCardEq L.Anchor h
      ((Fintype.orderIsoFinOfCardEq (AllowedPos z) rfl).symm f)).1
  else fun f => f.1

/-- The matched anchors are anchors. -/
theorem anchor_anchorRows {z : Equiv.Perm (Fin n)} {L : Label n d}
    (hc : Fintype.card L.Anchor = Fintype.card (AllowedPos z))
    (f : AllowedPos z) : L.anchor (anchorRows z L f) = anchorRows z L f := by
  simp only [anchorRows, hc, ↓reduceDIte]
  exact (Fintype.orderIsoFinOfCardEq L.Anchor hc _).2

/-- Distinct columns are matched with distinct anchors. -/
theorem anchorRows_injective {z : Equiv.Perm (Fin n)} {L : Label n d}
    (hc : Fintype.card L.Anchor = Fintype.card (AllowedPos z)) :
    Function.Injective (anchorRows z L) := by
  intro f g h
  simp only [anchorRows, hc, ↓reduceDIte] at h
  exact (Fintype.orderIsoFinOfCardEq (AllowedPos z) rfl).symm.injective
    ((Fintype.orderIsoFinOfCardEq L.Anchor hc).injective (Subtype.ext h))

/-- Every anchor is matched with a column. -/
theorem exists_anchorRows {z : Equiv.Perm (Fin n)} {L : Label n d}
    (hc : Fintype.card L.Anchor = Fintype.card (AllowedPos z))
    {j : LowerPos n} (hj : L.anchor j = j) : ∃ f, anchorRows z L f = j := by
  refine ⟨Fintype.orderIsoFinOfCardEq (AllowedPos z) rfl
    ((Fintype.orderIsoFinOfCardEq L.Anchor hc).symm (⟨j, hj⟩ : L.Anchor)), ?_⟩
  simp only [anchorRows, hc, ↓reduceDIte, OrderIso.symm_apply_apply]
  exact congrArg Subtype.val
    ((Fintype.orderIsoFinOfCardEq L.Anchor hc).apply_symm_apply (⟨j, hj⟩ : L.Anchor))

variable (a a' z : Equiv.Perm (Fin n))

/-- **The square `M_J`** on the anchor rows of `M`. -/
noncomputable def anchorMat (L : Label n (numParams a a' z)) :
    Matrix (AllowedPos z) (AllowedPos z) (MvPolynomial (Fin (numParams a a' z)) ℂ) :=
  (formalMatrix a a' z).submatrix (anchorRows z L) id

/-- `det M_J`. -/
noncomputable def anchorDet (L : Label n (numParams a a' z)) :
    MvPolynomial (Fin (numParams a a' z)) ℂ :=
  (anchorMat a a' z L).det

/-- **The numerators of `G`** (2.39): `D = M · adj(M_J)`, so that `G = M M_J⁻¹ = D / det M_J`; the
column `f` belongs to the anchor `anchorRows z L f`. -/
noncomputable def cramerNum (L : Label n (numParams a a' z)) :
    Matrix (LowerPos n) (AllowedPos z) (MvPolynomial (Fin (numParams a a' z)) ℂ) :=
  formalMatrix a a' z * adjugate (anchorMat a a' z L)

/-- `G M_J = M`: `D M_J = det(M_J) M`. -/
theorem cramerNum_mul_anchorMat (L : Label n (numParams a a' z)) :
    cramerNum a a' z L * anchorMat a a' z L = anchorDet a a' z L • formalMatrix a a' z := by
  rw [cramerNum, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, anchorDet]

/-- **The anchor rows of `G` form the identity**: `D_{j(f'), f} = det(M_J) δ_{f' f}`. -/
theorem cramerNum_anchorRows (L : Label n (numParams a a' z)) (f' f : AllowedPos z) :
    cramerNum a a' z L (anchorRows z L f') f =
      if f' = f then anchorDet a a' z L else 0 := by
  have h := congrFun (congrFun (mul_adjugate (anchorMat a a' z L)) f') f
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [anchorDet, ← h, cramerNum, Matrix.mul_apply, Matrix.mul_apply]
  rfl

/-- **Cramer's rule**: `D_{ef}` is the determinant of `M_J` with the row of the anchor of `f`
replaced by the row of `e`, a determinant of order `m` of rows of `M`. -/
theorem cramerNum_eq_det (L : Label n (numParams a a' z)) (e : LowerPos n)
    (f : AllowedPos z) :
    cramerNum a a' z L e f =
      ((formalMatrix a a' z).submatrix (Function.update (anchorRows z L) f e) id).det := by
  have h1 : ((formalMatrix a a' z).submatrix (Function.update (anchorRows z L) f e) id) =
      (anchorMat a a' z L).updateRow f (formalMatrix a a' z e) := by
    ext i j
    by_cases hi : i = f
    · subst hi; simp [Matrix.updateRow_self]
    · simp [Matrix.updateRow_ne hi, Function.update_of_ne hi, anchorMat]
  rw [h1, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    cramerNum, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_apply, mul_comm]

/-- The value `ν μ_e = ω_{j(e)} + α_e W` of the monomial `μ_e = t_{j(e)} q^{α_e}`, with `W` the
values (2.37) of the label. -/
noncomputable def monoVal {b : ℕ} (ω : LowerPos n → Fin b → ℚ) (L : Label n d)
    (e : LowerPos n) : Fin b → ℚ :=
  ω (L.anchor e) + rowVal (L.values ω) (L.row e)

/-- The monomial `μ_e` has value `ν μ_e = ω_e` at every position (at a nonanchor by (2.37), at an
anchor since `α = 0` there). -/
theorem monoVal_eq {b : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d} (hL : L.IsLabel z)
    (ω : LowerPos n → Fin b → ℚ) (e : LowerPos n) : monoVal ω L e = ω e := by
  by_cases he : L.anchor e = e
  · rw [monoVal, hL.row_anchor e he, he]
    simp [rowVal]
  · rw [monoVal, Label.rowVal_values hL ω he]
    abel

open Classical in
/-- The value of `Ĝ_{ej} = μ_e⁻¹ G_{ej} t_j` (2.39) at the anchor `j` matched with the column
`f`: `ν D_{ef} - ν det M_J + ω_j - ν μ_e`, and `⊤` where `G_{ej} = 0`. -/
noncomputable def hatVal {b : ℕ} (ω : LowerPos n → Fin b → ℚ) (L : Label n (numParams a a' z))
    (e : LowerPos n) (f : AllowedPos z) : WithTop (Lex (Fin b → ℚ)) :=
  if cramerNum a a' z L e f = 0 then ⊤ else
    ((toLex (polyVec (L.values ω) (cramerNum a a' z L e f) -
      polyVec (L.values ω) (anchorDet a a' z L) + ω (anchorRows z L f) - monoVal ω L e) :
        Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ)))

/-- **Definition 2.38 (consistent label).** `det M_J ≠ 0`, and in each row `e` of `Ĝ` the entry
in the column of `j(e)` has value zero and every other entry has strictly positive value. -/
def IsConsistent {b : ℕ} (ω : LowerPos n → Fin b → ℚ) (L : Label n (numParams a a' z)) :
    Prop :=
  anchorDet a a' z L ≠ 0 ∧ ∀ e f,
    (anchorRows z L f = L.anchor e → hatVal a a' z ω L e f = 0) ∧
    (anchorRows z L f ≠ L.anchor e → 0 < hatVal a a' z ω L e f)

open Classical in
/-- The consistent labels (Definitions 2.34 and 2.38); they are among the candidates, which are
finitely many. -/
noncomputable def consistentLabels {b : ℕ} (ω : LowerPos n → Fin b → ℚ) :
    Finset (Label n (numParams a a' z)) :=
  (labelCandidates n (numParams a a' z) (Fintype.card (AllowedPos z))).filter fun L =>
    L.IsLabel z ∧ IsConsistent a a' z ω L

/-- **The right side of (1.6)**: the sum of `|det 𝓔|` over the consistent labels. -/
noncomputable def formulaSum {b : ℕ} (ω : LowerPos n → Fin b → ℚ) : ℕ :=
  ∑ L ∈ consistentLabels a a' z ω, L.weight

/-- Membership in the consistent labels. -/
theorem mem_consistentLabels {b : ℕ} (ω : LowerPos n → Fin b → ℚ)
    {L : Label n (numParams a a' z)} :
    L ∈ consistentLabels a a' z ω ↔ L.IsLabel z ∧ IsConsistent a a' z ω L := by
  classical
  simp only [consistentLabels, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => mem_labelCandidates h.1.row_bound

end Counting
