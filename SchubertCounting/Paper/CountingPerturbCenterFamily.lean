module

public import SchubertCounting.Paper.CountingPerturbCenter
public import SchubertCounting.Paper.CountingPerturbCorner
public import SchubertCounting.Paper.CountingFormulaResidue

/-! # The family of anchor variations at the center

For `j ∈ J`, let `L_j` be the lower triangular matrix with entry `G_{ej}(q) t_j` at position `e`.
For `h ≥ 1`, take a list `b = (b_j)_{j ∈ J}` of `h × h` matrices of independent commuting
indeterminates and put `g(b) = ∑_{j ∈ J} L_j ⊗ (I_h + b_j)`. Each `L_j` belongs to the
linear space in (2.10), and the anchor blocks of `g(b)` are `t_j (I_h + b_j)`. Since the label is
consistent, dividing each lower block of `g(b)` by the corresponding scalar entry of `g` gives an
integral polynomial with constant term `I_h`.

The indeterminates are `X (f, r, c)`, the entry `(r, c)` of `b_j` for the anchor `j` matched with
the allowed position `f` (`bVar f`), in `MvPowerSeries (AllowedPos z × Fin h × Fin h) K`.
* `famBlock e = ∑_j G_{ej}(q) t_j (I_h + b_j)` and `famTarget`: the block matrix `g(b)`.
* `famRel`: the relative blocks `g_e⁻¹ g(b)_e`, with `famTarget_eq_pertTarget`
  (`g(b) = pertTarget g famRel`, the perturbation of `g` by its relative blocks),
  `famRel_mem_intSeries` (integral) and `famRel_const` (constant term `I_h`).
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux Matrix MvPowerSeries

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {h : ℕ}

section Defs

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The ring of power series in the entries of the `b_j`. -/
local notation "𝓢" => MvPowerSeries (AllowedPos z × Fin h × Fin h) K

variable (z h K) in
/-- The `h × h` matrix `b_j` of indeterminates of the anchor matched with `f`. -/
noncomputable def bVar (f : AllowedPos z) :
    Matrix (Fin h) (Fin h) (MvPowerSeries (AllowedPos z × Fin h × Fin h) K) :=
  fun r c => X (f, r, c)

variable (a a' z h) in
/-- The block `g(b)_e = ∑_j G_{ej}(q) t_j (I_h + b_j)` of the family `g(b)`. -/
noncomputable def famBlock (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) (e : LowerPos n) :
    Matrix (Fin h) (Fin h) (MvPowerSeries (AllowedPos z × Fin h × Fin h) K) :=
  ∑ f, (C (graphEntry a a' z L q e f * t f) : 𝓢) • (1 + bVar z h K f)

variable (a a' z h) in
/-- **The family** `g(b) = ∑_j L_j ⊗ (I_h + b_j)`, lower triangular in blocks. -/
noncomputable def famTarget (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) 𝓢) :=
  fun r c => if hrc : c ≤ r then famBlock a a' z h L q t (LowerPos.mk r c hrc) else 0

variable (a a' z h) in
/-- The relative blocks `g_e⁻¹ g(b)_e` of the family (and `I_h` above the diagonal). -/
noncomputable def famRel (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) (r c : Fin n) :
    Matrix (Fin h) (Fin h) (MvPowerSeries (AllowedPos z × Fin h × Fin h) K) :=
  if hrc : c ≤ r then
    ∑ f, (C ((centerTarget a a' z L q t r c)⁻¹ * (graphEntry a a' z L q (LowerPos.mk r c hrc) f *
      t f)) : 𝓢) • (1 + bVar z h K f)
  else 1

/-- **`g(b)` is the perturbation of `g` by its relative blocks** (`pertTarget`), at any point
where the lower entries of `g` are nonzero. -/
theorem famTarget_eq_pertTarget (L : Label n (numParams a a' z))
    {q : Fin (numParams a a' z) → K} {t : AllowedPos z → K}
    (hg : ∀ e : LowerPos n, centerEntry a a' z L q t e ≠ 0) :
    famTarget a a' z h L q t = pertTarget (centerTarget a a' z L q t) (famRel a a' z h L q t) := by
  ext r c : 2
  by_cases hrc : c ≤ r
  · have hne : centerTarget a a' z L q t r c ≠ 0 := by
      have := hg (LowerPos.mk r c hrc)
      rwa [← centerTarget_apply] at this
    simp only [famTarget, famRel, pertTarget, hrc, ↓reduceDIte, famBlock, Finset.smul_sum,
      smul_smul, ← map_mul, mul_inv_cancel_left₀ hne]
  · simp only [famTarget, pertTarget, hrc, ↓reduceDIte, centerTarget, map_zero, zero_smul]

end Defs

section Valued

variable {ω : LowerPos n → Fin b → ℚ} {L : Label n (numParams a a' z)}
variable {q : Fin (numParams a a' z) → IterPuiseux b} {t : AllowedPos z → IterPuiseux b}

/-- Every variable is an integral series. -/
theorem X_mem_intSeries {σ : Type*} (i : σ) : (X i : MvPowerSeries σ (IterPuiseux b)) ∈
    intSeries (val b) σ := fun μ => by
  classical
  rw [coeff_X]
  split_ifs <;> simp

/-- The entries of `I_h + b_f` are integral series. -/
theorem one_add_bVar_mem (f : AllowedPos z) (r c : Fin h) :
    (1 + bVar z h (IterPuiseux b) f) r c ∈ intSeries (val b) (AllowedPos z × Fin h × Fin h) := by
  rw [Matrix.add_apply, Matrix.one_apply]
  refine add_mem ?_ (X_mem_intSeries _)
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- `0 ≤ ν(y⁻¹ x)` when `ν y ≤ ν x`, for `y ≠ 0`. -/
theorem val_inv_mul_nonneg {x y : IterPuiseux b} (hy : y ≠ 0)
    (h : x ≠ 0 → toLex (valVec b y) ≤ toLex (valVec b x)) : 0 ≤ val b (y⁻¹ * x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [val_of_ne_zero b (mul_ne_zero (inv_ne_zero hy) hx), valVec_mul b (inv_ne_zero hy) hx,
    valVec_inv b hy, neg_add_eq_sub, withTop_zero_eq]
  exact WithTop.coe_le_coe.2 (lex_sub_nonneg (h hx))

/-- `0 < ν(y⁻¹ x)` when `ν y < ν x`, for `y ≠ 0`. -/
theorem val_inv_mul_pos {x y : IterPuiseux b} (hy : y ≠ 0)
    (h : x ≠ 0 → toLex (valVec b y) < toLex (valVec b x)) : 0 < val b (y⁻¹ * x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [val_of_ne_zero b (mul_ne_zero (inv_ne_zero hy) hx), valVec_mul b (inv_ne_zero hy) hx,
    valVec_inv b hy, neg_add_eq_sub, withTop_zero_eq]
  exact WithTop.coe_lt_coe.2 (lex_sub_pos (h hx))

variable (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω) (hC : IsConsistent a a' z ω L)
  (hc : IsCenter ω L q t)
include hL hω hC hc

/-- Every term `g_e⁻¹ G_{ef} t_f` is integral at a center. -/
theorem val_rel_nonneg (e : LowerPos n) (f : AllowedPos z) :
    0 ≤ val b ((centerEntry a a' z L q t e)⁻¹ * (graphEntry a a' z L q e f * t f)) := by
  obtain ⟨hg0, hgv⟩ := centerEntry_valued hL hω hC hc e
  refine val_inv_mul_nonneg hg0 fun hne => ?_
  rw [hgv]
  by_cases hf : anchorRows z L f = L.anchor e
  · rw [(val_graph_anchor hL hω hC hc hf).2]
  · exact (val_graph_other hL hω hC hc hf hne).le

/-- **The relative blocks of the family `g(b)` are integral.** -/
theorem famRel_mem_intSeries (r c : Fin n) (i j : Fin h) :
    famRel a a' z h L q t r c i j ∈ intSeries (val b) (AllowedPos z × Fin h × Fin h) := by
  unfold famRel
  split_ifs with hrc
  · rw [Matrix.sum_apply]
    refine sum_mem fun f _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    refine mul_mem (C_mem_intSeries ?_) (one_add_bVar_mem f i j)
    have := val_rel_nonneg hL hω hC hc (LowerPos.mk r c hrc) f
    rwa [← centerTarget_apply] at this
  · rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

/-- **The relative blocks of the family `g(b)` have constant term `I_h`.** -/
theorem famRel_const (r c : Fin n) :
    (famRel a a' z h L q t r c).map constantCoeff = 1 := by
  unfold famRel
  split_ifs with hrc
  · have hne : centerTarget a a' z L q t r c ≠ 0 := by
      have := (centerEntry_valued hL hω hC hc (LowerPos.mk r c hrc)).1
      rwa [← centerTarget_apply] at this
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul, constantCoeff_C, Matrix.add_apply, map_add, bVar, constantCoeff_X, add_zero]
    have h1 : constantCoeff ((1 : Matrix (Fin h) (Fin h)
        (MvPowerSeries (AllowedPos z × Fin h × Fin h) (IterPuiseux b))) i j) =
        (1 : Matrix (Fin h) (Fin h) (IterPuiseux b)) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    simp only [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [show (∑ f, graphEntry a a' z L q (LowerPos.mk r c hrc) f * t f) =
      centerTarget a a' z L q t r c from (centerTarget_apply L q t (LowerPos.mk r c hrc)).symm,
      inv_mul_cancel₀ hne, one_mul]
  · ext i j
    simp [Matrix.one_apply]

end Valued

end Counting
