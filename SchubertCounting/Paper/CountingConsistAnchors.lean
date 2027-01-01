module

public import SchubertCounting.Paper.CountingConsistTerms

/-! # Prescribed anchor entries for a consistent label (Corollary 2.44)

The setting of `CountingConsistDef`.

* `consistent_anchors`: **Corollary 2.44**, the unique `h ∈ im Inc(q)` with prescribed anchor
  entries and its valuations.
* `aeval_value_eq_of_valuations`: for two valuations, polynomials over `𝕜` at families with the
  same independent values have the same valuation.
* `isConsistentLabel_congr_valuation`, `consistentLabelsWrt_congr_valuation`: `Lab_ω(w)` does not
  depend on the extension of `ν_ω` to `K`.
-/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial Matrix

variable {n : ℕ} {k K : Type} {Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
variable {a a' z : Equiv.Perm (Fin n)}

local notation "σ" => Fin (numParams a a' z)

variable (ν : AddValuation K (WithTop Γ)) {L : Label n (numParams a a' z)}
  (T : Matrix (Fin n) (Fin n) K)

/-- The first part of **Corollary 2.44**: for a consistent label, `q ∈ Par_ω(L)` and nonzero
anchor entries `t` with `ν(t_a) = ω_a`, there is a unique `h ∈ im Inc(q)` with `h_a = t_a` for
every `a ∈ 𝒜`, and `ν(h_p) = ω_p` for every lower triangular position `p`. -/
theorem consistent_anchors_unique (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hcons : IsConsistentLabel a a' z ν L T) (q : σ → K) (hq : ∀ i, q i ≠ 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (t : AllowedPos z → K) (ht : ∀ j, t j ≠ 0)
    (htv : ∀ j, ν (t j) = ν (T (anchorRows z L j).row (anchorRows z L j).col)) :
    (∃! h : LowerPos n → K, h ∈ LinearMap.range (paramMatrix a a' z q).mulVecLin ∧
      ∀ j, h (anchorRows z L j) = t j) ∧
    ∀ h : LowerPos n → K, h ∈ LinearMap.range (paramMatrix a a' z q).mulVecLin →
      (∀ j, h (anchorRows z L j) = t j) → ∀ p : LowerPos n, ν (h p) = ν (T p.row p.col) := by
  obtain ⟨hU, hmin⟩ :=
    (isConsistentLabel_iff_graphbounds (k := k) ν T hL hTn hω hConst q hq hCarry).mp hcons
  let J := anchorRows z L
  let P := paramMatrix a a' z q
  let B := P.submatrix J id
  have hform (h : LowerPos n → K) (hh : h ∈ LinearMap.range P.mulVecLin)
      (hA : ∀ j, h (J j) = t j) : h = hatIncAt a a' z L q *ᵥ t := by
    obtain ⟨s, rfl⟩ := hh
    have h1 : t = B *ᵥ s := funext fun j => (hA j).symm
    rw [h1, hatIncAt, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU,
      Matrix.mul_one]
    rfl
  have hmem : hatIncAt a a' z L q *ᵥ t ∈ LinearMap.range P.mulVecLin :=
    ⟨B⁻¹ *ᵥ t, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]; rfl⟩
  have hanch (j : AllowedPos z) : (hatIncAt a a' z L q *ᵥ t) (J j) = t j := by
    change ((B * B⁻¹) *ᵥ t) j = t j
    rw [Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  refine ⟨⟨_, ⟨hmem, hanch⟩, fun h hh => hform h hh.1 hh.2⟩, fun h hh hA p => ?_⟩
  rw [hform h hh hA, hatIncAt_mulVec_value ν T hL hω hConst q hq hCarry t ht htv p, hmin p]

/-- For two valuations trivial on `𝕜` and families `r`, `s` of nonzero elements with
`ν'(s_i) = ν(r_i)` independent over `ℚ`, every polynomial over `𝕜` has
`ν(P(r)) = ν'(P(s))`. -/
theorem aeval_value_eq_of_valuations {τ : Type*} [Fintype τ] (ν' : AddValuation K (WithTop Γ))
    (r s : τ → K) (hr : ∀ i, r i ≠ 0) (hs : ∀ i, s i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hConst' : ∀ c : k, c ≠ 0 → ν' (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i)))
    (hValues : ∀ i, val0 ν' (s i) = val0 ν (r i)) (P : MvPolynomial τ k) :
    ν (aeval r P) = ν' (aeval s P) := by
  by_cases hp : P = 0
  · simp [hp]
  have hW' : LinearIndependent ℚ (fun i => val0 ν' (s i)) := (funext hValues).symm ▸ hW
  obtain ⟨m, hm, hrP, hvr, hmr⟩ := exists_aeval_monomial_value ν (AddMonoidHom.id Γ)
    hConst hr hW hp
  obtain ⟨m', hm', hsP, hvs, hms⟩ := exists_aeval_monomial_value ν' (AddMonoidHom.id Γ)
    hConst' hs hW' hp
  have he : m = m' := by
    by_contra hn
    have hl := hmr m' hm' (Ne.symm hn)
    have hg := hms m hm hn
    simp only [hValues] at hg
    exact lt_asymm hl hg
  rw [← coe_val0 ν hrP, ← coe_val0 ν' hsP, hvr, hvs, he]
  simp only [hValues]

/-- Consistency for `ν` gives consistency for any other valuation `ν'` trivial on `𝕜` with the
same values on the entries of `g`. -/
theorem isConsistentLabel_of_valuation [IsAlgClosed K] (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (ν' : AddValuation K (WithTop Γ)) (hConst' : ∀ c : k, c ≠ 0 → ν' (algebraMap k K c) = 0)
    (hTν : ∀ e : LowerPos n, ν' (T e.row e.col) = ν (T e.row e.col))
    (hcons : IsConsistentLabel a a' z ν L T) : IsConsistentLabel a a' z ν' L T := by
  obtain ⟨⟨q, hq, hCq⟩, -⟩ := id hcons
  obtain ⟨hU, hmin⟩ :=
    (isConsistentLabel_iff_graphbounds (k := k) ν T hL hTn hω hConst q hq hCq).mp hcons
  have hωe : (fun e : LowerPos n => val0 ν' (T e.row e.col)) =
      fun e => val0 ν (T e.row e.col) := funext fun e => by rw [val0, val0, hTν]
  have hω' : LinearIndependent ℚ (fun e : LowerPos n => val0 ν' (T e.row e.col)) := hωe ▸ hω
  obtain ⟨⟨q', hq', hCq'⟩⟩ := (prescribed_label_valuation_fiber ν' L hL _ hTn hω' hConst').1
  have hCq'' : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν' (q' i)) := hωe ▸ hCq'
  have hV : ∀ i, val0 ν' (q' i) = val0 ν (q i) :=
    congrFun (label_values_eq_of_carries hL _ _ _ hCq'' hCq)
  have hW : LinearIndependent ℚ (fun i => val0 ν (q i)) :=
    (anchorParam_values_independent ν T hL hω q hCq
      (fun j => T (anchorRows z L j).row (anchorRows z L j).col) fun _ => rfl).comp
      Sum.inr Sum.inr_injective
  have hP (P : MvPolynomial σ k) : ν (aeval q P) = ν' (aeval q' P) :=
    aeval_value_eq_of_valuations ν ν' q q' hq hq' hConst hConst' hW hV P
  refine (isConsistentLabel_iff_graphbounds (k := k) ν' T hL hTn hω' hConst' q' hq' hCq').mpr
    ⟨?_, fun p => ?_⟩
  · rw [isUnit_iff_ne_zero, ← aeval_anchorDetOver (k := k) L q']
    rw [isUnit_iff_ne_zero, ← aeval_anchorDetOver (k := k) L q] at hU
    intro h0
    apply hU
    apply ν.top_iff.mp
    rw [hP, h0, ν'.map_zero]
  · rw [hTν, ← hmin p]
    refine Finset.inf_congr rfl fun j _ => ?_
    rw [hatIncAt_eq_cramer (k := k), hatIncAt_eq_cramer (k := k), ν.map_div, ν'.map_div, hP, hP,
      hTν]

/-- `Lab_ω(w)` does not depend on the extension of `ν_ω`: two valuations trivial on `𝕜` with the
same values on the entries of `g` have the same consistent labels. -/
theorem isConsistentLabel_congr_valuation [IsAlgClosed K] (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (ν' : AddValuation K (WithTop Γ)) (hConst' : ∀ c : k, c ≠ 0 → ν' (algebraMap k K c) = 0)
    (hTν : ∀ e : LowerPos n, ν' (T e.row e.col) = ν (T e.row e.col)) :
    IsConsistentLabel a a' z ν L T ↔ IsConsistentLabel a a' z ν' L T := by
  have hωe : (fun e : LowerPos n => val0 ν' (T e.row e.col)) =
      fun e => val0 ν (T e.row e.col) := funext fun e => by rw [val0, val0, hTν]
  exact ⟨isConsistentLabel_of_valuation ν T hL hTn hω hConst ν' hConst' hTν,
    isConsistentLabel_of_valuation ν' T hL hTn (hωe ▸ hω) hConst' ν hConst
      fun e => (hTν e).symm⟩

/-- **Corollary 2.44.** Let `L` be consistent with anchor set `𝒜`. For `q ∈ Par_ω(L)` and nonzero
anchor entries `t` with `ν(t_a) = ω_a`, there is a unique `h ∈ im Inc(q)` with `h_a = t_a` for
every `a ∈ 𝒜`, and `ν(h_p) = ω_p` for every lower triangular position `p`. The set `Lab_ω(w)` is
independent of the choice of extension of `ν_ω`. -/
theorem consistent_anchors [IsAlgClosed K] (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hcons : IsConsistentLabel a a' z ν L T) (q : σ → K) (hq : ∀ i, q i ≠ 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (t : AllowedPos z → K) (ht : ∀ j, t j ≠ 0)
    (htv : ∀ j, ν (t j) = ν (T (anchorRows z L j).row (anchorRows z L j).col)) :
    ((∃! h : LowerPos n → K, h ∈ LinearMap.range (paramMatrix a a' z q).mulVecLin ∧
      ∀ j, h (anchorRows z L j) = t j) ∧
    ∀ h : LowerPos n → K, h ∈ LinearMap.range (paramMatrix a a' z q).mulVecLin →
      (∀ j, h (anchorRows z L j) = t j) → ∀ p : LowerPos n, ν (h p) = ν (T p.row p.col)) ∧
    ∀ ν' : AddValuation K (WithTop Γ), (∀ c : k, c ≠ 0 → ν' (algebraMap k K c) = 0) →
      (∀ e : LowerPos n, ν' (T e.row e.col) = ν (T e.row e.col)) →
      consistentLabelsWrt a a' z ν T = consistentLabelsWrt a a' z ν' T :=
  ⟨consistent_anchors_unique ν T hL hTn hω hConst hcons q hq hCarry t ht htv,
    fun ν' hConst' hTν => Finset.ext fun L' => by
      rw [mem_consistentLabelsWrt, mem_consistentLabelsWrt]
      exact ⟨fun h => ⟨h.1, (isConsistentLabel_congr_valuation (k := k) ν T h.1 hTn hω hConst
          ν' hConst' hTν).mp h.2⟩,
        fun h => ⟨h.1, (isConsistentLabel_congr_valuation (k := k) ν T h.1 hTn hω hConst
          ν' hConst' hTν).mpr h.2⟩⟩⟩

end Counting
