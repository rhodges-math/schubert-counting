module

public import SchubertCounting.Paper.CountingFormulaEquations
public import SchubertCounting.Paper.CountingFormulaEval
public import SchubertCounting.Paper.CountingWeights
public import SchubertCounting.Paper.CountingPerturbMonge

/-! # The center of a consistent label

Fix a consistent label. Take the entries of `p = (q, t)` to be monomials of the prescribed
values and put `g = G(q) t`. By Definition 2.38, every `g_e` has value `ω_e`, so `g` is general
and the charts give a solution of (2.7). We call this solution the *center*. More generally we
allow any point `p = (q, t)` of `𝔽` with the prescribed values
(`IsCenter`); the monomials `s^W`, `s^{ω_J}` are one such point. Indices are
zero-based (`Fin n`), and the anchor `t_j` is indexed by the allowed position matched with `j`.

* `graphEntry q e f = G_{ef}(q) = D_{ef}(q) / det M_J(q)` (2.39), `centerTarget q t`: `g = G(q) t`.
* `val_graph_anchor`, `val_graph_other`: `ν(G_{e j(e)} t_{j(e)}) = ω_e`, and every other term
  `G_{ej} t_j` is zero or of strictly larger value (Definition 2.38 at the center).
* `centerTarget_valued`: `ν g_e = ω_e`; `isMongeTarget_center`: `g` is a strictly Monge target.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux Matrix

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}

section Defs

variable {K : Type*} [Field K] [Algebra ℂ K]

variable (a a' z) in
/-- The entry `G_{ef}(q) = D_{ef}(q) / det M_J(q)` of `G = M M_J⁻¹` (2.39), the column `f`
belonging to the anchor `anchorRows z L f`. -/
noncomputable def graphEntry (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (e : LowerPos n) (f : AllowedPos z) : K :=
  MvPolynomial.aeval q (cramerNum a a' z L e f) / MvPolynomial.aeval q (anchorDet a a' z L)

variable (a a' z) in
/-- The lower entry `g_e = ∑_j G_{ej}(q) t_j` of `g = G(q) t`. -/
noncomputable def centerEntry (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) (e : LowerPos n) : K :=
  ∑ f, graphEntry a a' z L q e f * t f

variable (a a' z) in
/-- **The target `g = G(q) t` of the center**, lower triangular. -/
noncomputable def centerTarget (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) : Matrix (Fin n) (Fin n) K :=
  fun r c => if h : c ≤ r then centerEntry a a' z L q t (LowerPos.mk r c h) else 0

/-- The entries of the center target at the lower positions. -/
theorem centerTarget_apply (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) (e : LowerPos n) :
    centerTarget a a' z L q t e.row e.col = centerEntry a a' z L q t e := by
  simp [centerTarget, e.col_le_row]; rfl

/-- The center target vanishes above the diagonal. -/
theorem centerTarget_upper (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) {r c : Fin n} (h : r < c) : centerTarget a a' z L q t r c = 0 := by
  simp [centerTarget, not_le.mpr h]

/-- **The anchor rows of `G` form the identity** at every point with `det M_J(q) ≠ 0`. -/
theorem graphEntry_anchorRows (L : Label n (numParams a a' z)) {q : Fin (numParams a a' z) → K}
    (hΔ : MvPolynomial.aeval q (anchorDet a a' z L) ≠ 0) (f' f : AllowedPos z) :
    graphEntry a a' z L q (anchorRows z L f') f = if f' = f then 1 else 0 := by
  rw [graphEntry, cramerNum_anchorRows]
  split_ifs
  · exact div_self hΔ
  · simp

/-- `g_e = (M(q) s)_e` for the coordinates `s = M_J(q)⁻¹ t` of `S`. -/
theorem centerEntry_eq_mulVec (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) (e : LowerPos n) :
    centerEntry a a' z L q t e = (paramMatrix a a' z q *ᵥ fun g => ∑ f,
      MvPolynomial.aeval q (adjugate (anchorMat a a' z L) g f) /
        MvPolynomial.aeval q (anchorDet a a' z L) * t f) e := by
  simp only [centerEntry, graphEntry, aeval_cramerNum, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => ?_
  ring

end Defs

variable (ω : LowerPos n → Fin b → ℚ) (L : Label n (numParams a a' z))

/-- **A center** of the label: a point `p = (q, t)` of `𝔽` with the prescribed values
`ν q = W` (2.37) and `ν t_j = ω_j` at the anchors. -/
structure IsCenter (q : Fin (numParams a a' z) → IterPuiseux b)
    (t : AllowedPos z → IterPuiseux b) : Prop where
  q_ne : ∀ i, q i ≠ 0
  q_val : ∀ i, valVec b (q i) = L.values ω i
  t_ne : ∀ f, t f ≠ 0
  t_val : ∀ f, valVec b (t f) = ω (anchorRows z L f)

variable {ω L}

/-- A positive difference `x - y` in the lexicographic order gives `y < x`. -/
theorem lex_lt_of_sub_pos {x y : Fin b → ℚ} (h : (0 : WithTop (Lex (Fin b → ℚ))) <
    ((toLex (x - y) : Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ)))) : toLex y < toLex x := by
  have h' : (0 : Lex (Fin b → ℚ)) < toLex (x - y) := WithTop.coe_lt_coe.mp h
  have e : toLex (x - y) = toLex x - toLex y := rfl
  rw [e, sub_pos] at h'
  exact h'

/-- A zero difference `x - y` gives `x = y`. -/
theorem eq_of_sub_zero {x y : Fin b → ℚ} (h : ((toLex (x - y) : Lex (Fin b → ℚ)) :
    WithTop (Lex (Fin b → ℚ))) = 0) : x = y := by
  have h' : toLex (x - y) = (0 : Lex (Fin b → ℚ)) := WithTop.coe_eq_zero.mp h
  exact sub_eq_zero.mp (toLex.injective h')

variable {q : Fin (numParams a a' z) → IterPuiseux b} {t : AllowedPos z → IterPuiseux b}

/-- The value of a term `G_{ef}(q) t_f` at a center, when `D_{ef} ≠ 0`. -/
theorem valVec_graph_term (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω)
    (hΔ : anchorDet a a' z L ≠ 0) (hc : IsCenter ω L q t) {e : LowerPos n} {f : AllowedPos z}
    (hD : cramerNum a a' z L e f ≠ 0) :
    graphEntry a a' z L q e f * t f ≠ 0 ∧ valVec b (graphEntry a a' z L q e f * t f) =
      polyVec (L.values ω) (cramerNum a a' z L e f) -
        polyVec (L.values ω) (anchorDet a a' z L) + ω (anchorRows z L f) := by
  have hW : LinearIndependent ℚ fun i => valVec b (q i) := by
    simpa [hc.q_val] using Label.linearIndependent_values hL hω
  have hv : (fun i => valVec b (q i)) = L.values ω := funext hc.q_val
  obtain ⟨hD1, hD2⟩ := aeval_valVec hc.q_ne hW hD
  obtain ⟨hΔ1, hΔ2⟩ := aeval_valVec hc.q_ne hW hΔ
  rw [hv] at hD2 hΔ2
  have hG : graphEntry a a' z L q e f ≠ 0 := div_ne_zero hD1 hΔ1
  refine ⟨mul_ne_zero hG (hc.t_ne f), ?_⟩
  rw [valVec_mul b hG (hc.t_ne f), graphEntry, div_eq_mul_inv, valVec_mul b hD1 (inv_ne_zero hΔ1),
    valVec_inv b hΔ1, hD2, hΔ2, hc.t_val]
  abel

/-- **Definition 2.38 at a center, anchor column**: `ν(G_{e j(e)} t_{j(e)}) = ω_e`. -/
theorem val_graph_anchor (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω)
    (hC : IsConsistent a a' z ω L) (hc : IsCenter ω L q t) {e : LowerPos n} {f : AllowedPos z}
    (hf : anchorRows z L f = L.anchor e) :
    graphEntry a a' z L q e f * t f ≠ 0 ∧
      valVec b (graphEntry a a' z L q e f * t f) = ω e := by
  have h0 := (hC.2 e f).1 hf
  have hD : cramerNum a a' z L e f ≠ 0 := by
    intro hD; simp [hatVal, hD] at h0
  obtain ⟨h1, h2⟩ := valVec_graph_term hL hω hC.1 hc hD
  refine ⟨h1, ?_⟩
  simp only [hatVal, hD, ↓reduceIte] at h0
  rw [h2, ← monoVal_eq hL ω e]
  exact eq_of_sub_zero h0

/-- **Definition 2.38 at a center, other columns**: every other term `G_{ef} t_f` is zero or has
value strictly above `ω_e`. -/
theorem val_graph_other (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω)
    (hC : IsConsistent a a' z ω L) (hc : IsCenter ω L q t) {e : LowerPos n} {f : AllowedPos z}
    (hf : anchorRows z L f ≠ L.anchor e) (hne : graphEntry a a' z L q e f * t f ≠ 0) :
    toLex (ω e) < toLex (valVec b (graphEntry a a' z L q e f * t f)) := by
  have h0 := (hC.2 e f).2 hf
  have hD : cramerNum a a' z L e f ≠ 0 := by
    intro hD; apply hne; simp [graphEntry, hD]
  obtain ⟨-, h2⟩ := valVec_graph_term hL hω hC.1 hc hD
  simp only [hatVal, hD, ↓reduceIte] at h0
  rw [h2, ← monoVal_eq hL ω e]
  exact lex_lt_of_sub_pos h0

/-- The anchor column of a position: `anchorRows z L f = j(e)`. -/
theorem exists_anchorCol (hL : L.IsLabel z) (e : LowerPos n) :
    ∃ f, anchorRows z L f = L.anchor e :=
  exists_anchorRows hL.card_anchor (hL.anchor_anchor e)

/-- **`ν g_e = ω_e`** at a center: `g_e` has the unique lowest term `G_{e j(e)} t_{j(e)}`. -/
theorem centerEntry_valued (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω)
    (hC : IsConsistent a a' z ω L) (hc : IsCenter ω L q t) (e : LowerPos n) :
    centerEntry a a' z L q t e ≠ 0 ∧ valVec b (centerEntry a a' z L q t e) = ω e := by
  obtain ⟨f₀, hf₀⟩ := exists_anchorCol hL e
  obtain ⟨h1, h2⟩ := val_graph_anchor hL hω hC hc hf₀
  have := valVec_sum_of_lt Finset.univ (fun f => graphEntry a a' z L q e f * t f)
    (Finset.mem_univ f₀) h1 fun f _ hf hne => by
      rw [h2]
      exact val_graph_other hL hω hC hc (fun h => hf (anchorRows_injective hL.card_anchor
        (h.trans hf₀.symm))) hne
  exact ⟨this.1, this.2.trans h2⟩

/-- **The center is a valued target**: `g` is lower triangular with `ν g_e = ω_e`. -/
theorem centerTarget_valued (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω)
    (hC : IsConsistent a a' z ω L) (hc : IsCenter ω L q t) :
    IsValuedTarget ω (centerTarget a a' z L q t) :=
  ⟨fun _ _ h => centerTarget_upper L q t h, fun e => by
    rw [centerTarget_apply]; exact centerEntry_valued hL hω hC hc e⟩

/-- **The center is a strictly Monge target** for the valuation of `𝔽` when the values `ω` are
strictly Monge (2.46). -/
theorem isMongeTarget_center (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω)
    (hM : IsStrictMonge ω) (hC : IsConsistent a a' z ω L) (hc : IsCenter ω L q t) :
    IsMongeTarget (val b) (centerTarget a a' z L q t) where
  zero _ _ h := centerTarget_upper L q t h
  ne_zero r c h := by
    have := (centerTarget_valued hL hω hC hc).2 (LowerPos.mk r c h)
    exact this.1
  monge i j k l hjl hli hik := by
    have hv := (centerTarget_valued hL hω hC hc).2
    have e1 : centerTarget a a' z L q t i j ≠ 0 ∧ valVec b (centerTarget a a' z L q t i j) =
        ω (LowerPos.mk i j (hjl.le.trans hli)) := hv (LowerPos.mk i j (hjl.le.trans hli))
    have e2 : centerTarget a a' z L q t k l ≠ 0 ∧ valVec b (centerTarget a a' z L q t k l) =
        ω (LowerPos.mk k l (hli.trans hik.le)) := hv (LowerPos.mk k l (hli.trans hik.le))
    have e3 : centerTarget a a' z L q t i l ≠ 0 ∧ valVec b (centerTarget a a' z L q t i l) =
        ω (LowerPos.mk i l hli) := hv (LowerPos.mk i l hli)
    have e4 : centerTarget a a' z L q t k j ≠ 0 ∧ valVec b (centerTarget a a' z L q t k j) =
        ω (LowerPos.mk k j ((hjl.le.trans hli).trans hik.le)) :=
      hv (LowerPos.mk k j ((hjl.le.trans hli).trans hik.le))
    rw [val_of_ne_zero b e1.1, val_of_ne_zero b e2.1, val_of_ne_zero b e3.1,
      val_of_ne_zero b e4.1, e1.2, e2.2, e3.2, e4.2, ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_lt_coe]
    exact hM i j k l hjl hli hik

end Counting
