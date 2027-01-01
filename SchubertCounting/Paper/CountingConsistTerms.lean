module

public import SchubertCounting.Paper.CountingConsistDef
public import SchubertCounting.Paper.CountingResidueLabelExponent

/-! # Consistency at one point of the fiber (Lemma 2.42, (2.43))

The setting of `CountingConsistDef`. For `q ∈ Par_ω(L)` with `Inc_𝒜(q)` invertible,
`Inc^(q) = Inc(q) Inc_𝒜(q)⁻¹` is `hatIncAt a a' z L q`.

* `AnchorGraphbounds`: the equalities **(2.43)** at `q`.
* `isUnit_anchorDet_of_mem_range`: an `h ∈ im Inc(r)` with `ν(h_p) = ω_p` forces `Inc_𝒜(r)` to
  be invertible.
* `isConsistentLabel_iff_graphbounds`: the equivalence of Lemma 2.42.
* `graphbounds_unique_min`, `graphbounds_lowest_term`: the minimum in (2.43) is attained only at
  `a(p)`, and the lowest term of `Inc^(q)_{p,a(p)}` has exponent `𝓔_p`.
* `consistent_terms`: **Lemma 2.42**.
-/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial Matrix

variable {n : ℕ} {k K : Type} {Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {a a' z : Equiv.Perm (Fin n)}

local notation "σ" => Fin (numParams a a' z)

variable (a a' z) in
/-- **(2.43)** at `q`: `min_{a ∈ 𝒜} {ν(Inc^(q)_{p,a}) + ω_a} = ω_p` for every lower triangular
position `p`, where `ω_p = ν(g_p)`. -/
def AnchorGraphbounds (ν : AddValuation K (WithTop Γ)) (L : Label n (numParams a a' z))
    (T : Matrix (Fin n) (Fin n) K) (q : σ → K) : Prop :=
  ∀ p : LowerPos n, (Finset.univ.inf fun j => ν (hatIncAt a a' z L q p j) +
    ν (T (anchorRows z L j).row (anchorRows z L j).col)) = ν (T p.row p.col)

/-- The lowest term of `Inc^(q)_{p,a(p)}`, for the `i`th nonanchor position `p`, has exponent
`𝓔_p`: writing `Inc^(q)_{p,a(p)} = N(q)/Δ(q)` with `Δ = det Inc_𝒜` and the Cramer numerator `N`,
the least terms `c_m q^m` of `N` and `c_d q^d` of `Δ` satisfy `m - d = 𝓔_p`, so the lowest term
is `(c_m/c_d) q^{𝓔_p}` with `c_m/c_d ∈ 𝕜^×`. -/
def HasLabelLowestTerm (ν : AddValuation K (WithTop Γ)) (L : Label n (numParams a a' z))
    (hL : L.IsLabel z) (q : σ → K) (i : σ) : Prop :=
  let p := L.nonAnchorAt hL.card_nonAnchor i
  let D := anchorDetOver a a' z k L
  let N := cramerNumOver a a' z k L p (labelCol hL p)
  hatIncAt a a' z L q p (labelCol hL p) = aeval q N / aeval q D ∧
    ∃ d ∈ D.support, ∃ m ∈ N.support,
      (∀ j ∈ D.support, j ≠ d → ν (residueScaledCoeff q D d) < ν (residueScaledCoeff q D j)) ∧
      (∀ j ∈ N.support, j ≠ m → ν (residueScaledCoeff q N m) < ν (residueScaledCoeff q N j)) ∧
      ordinaryLaurentExponent m = ordinaryLaurentExponent d + L.exponentMatrix i

variable [Module ℚ Γ] (ν : AddValuation K (WithTop Γ)) {L : Label n (numParams a a' z)}
  (T : Matrix (Fin n) (Fin n) K)

/-- (2.41) for the rows of `Inc^(q)`: `ν((Inc^(q) t)_p) = min_a {ν(Inc^(q)_{p,a}) + ω_a}`. -/
theorem hatIncAt_mulVec_value (hL : L.IsLabel z)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (q : σ → K) (hq : ∀ i, q i ≠ 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (t : AllowedPos z → K) (ht : ∀ j, t j ≠ 0)
    (htv : ∀ j, ν (t j) = ν (T (anchorRows z L j).row (anchorRows z L j).col)) (p : LowerPos n) :
    ν ((hatIncAt a a' z L q *ᵥ t) p) = Finset.univ.inf fun j =>
      ν (hatIncAt a a' z L q p j) + ν (T (anchorRows z L j).row (anchorRows z L j).col) :=
  anchor_combination ν T hL hω hConst q hq hCarry t ht htv _ (hatIncAt_mem_adjoin (k := k) L q p)

/-- Nonzero polynomials in the parameters over `𝕜` have the same valuation at any two points
of `Par_ω(L)`. -/
theorem aeval_param_value_eq (hL : L.IsLabel z)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (q r : σ → K) (hq : ∀ i, q i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (hCq : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (hCr : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (r i)))
    (P : MvPolynomial σ k) : ν (aeval r P) = ν (aeval q P) := by
  have hW : LinearIndependent ℚ (fun i => val0 ν (r i)) :=
    (anchorParam_values_independent ν T hL hω r hCr
      (fun j => T (anchorRows z L j).row (anchorRows z L j).col) fun _ => rfl).comp
      Sum.inr Sum.inr_injective
  exact aeval_values_eq_of_generator_values_eq ν r q hr hq hConst hW
    (congrFun (label_values_eq_of_carries hL _ _ _ hCq hCr)) P

/-- The entries of `Inc^` have the same valuations at any two points of `Par_ω(L)`. -/
theorem hatIncAt_value_eq (hL : L.IsLabel z)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (q r : σ → K) (hq : ∀ i, q i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (hCq : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (hCr : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (r i)))
    (e : LowerPos n) (j : AllowedPos z) :
    ν (hatIncAt a a' z L r e j) = ν (hatIncAt a a' z L q e j) := by
  rw [hatIncAt_eq_cramer (k := k), hatIncAt_eq_cramer (k := k), ν.map_div, ν.map_div,
    aeval_param_value_eq ν T hL hω hConst q r hq hr hCq hCr,
    aeval_param_value_eq ν T hL hω hConst q r hq hr hCq hCr]

/-- Invertibility of `Inc_𝒜` at one point of `Par_ω(L)` gives it at every point. -/
theorem isUnit_anchorDet_congr (hL : L.IsLabel z)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (q r : σ → K) (hq : ∀ i, q i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (hCq : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (hCr : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (r i)))
    (h : IsUnit ((paramMatrix a a' z r).submatrix (anchorRows z L) id).det) :
    IsUnit ((paramMatrix a a' z q).submatrix (anchorRows z L) id).det := by
  rw [isUnit_iff_ne_zero] at h ⊢
  rw [← aeval_anchorDetOver (k := k) L q]
  rw [← aeval_anchorDetOver (k := k) L r] at h
  intro h0
  apply h
  apply ν.top_iff.mp
  rw [aeval_param_value_eq ν T hL hω hConst q r hq hr hCq hCr, h0, ν.map_zero]

/-- If `h ∈ im Inc(r)` has `ν(h_p) = ω_p` for every `p`, for `r ∈ Par_ω(L)`, then `Inc_𝒜(r)` is
invertible: a dependence over `𝕜(r)` among its rows would give one among the anchor entries
of `h`, which (2.41) excludes. -/
theorem isUnit_anchorDet_of_mem_range (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (hCr : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (r i)))
    (h : LowerPos n → K) (hh : h ∈ LinearMap.range (paramMatrix a a' z r).mulVecLin)
    (hv : ∀ p : LowerPos n, ν (h p) = ν (T p.row p.col)) :
    IsUnit ((paramMatrix a a' z r).submatrix (anchorRows z L) id).det := by
  classical
  obtain ⟨s, rfl⟩ := hh
  let J := anchorRows z L
  let B := (paramMatrix a a' z r).submatrix J id
  let F := IntermediateField.adjoin k (Set.range r)
  let rF : σ → F := fun i => ⟨r i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  let BF := (paramMatrix a a' z rF).submatrix J id
  have hB : BF.map (algebraMap F K) = B := by
    change ((paramMatrix a a' z rF).map (algebraMap F K)).submatrix J id = B
    rw [paramMatrix_map]
    rfl
  rw [isUnit_iff_ne_zero]
  intro hdet
  have hdetF : BF.det = 0 := by
    apply (algebraMap F K).injective
    rw [RingHom.map_det, map_zero]
    change (BF.map (algebraMap F K)).det = 0
    rw [hB]
    exact hdet
  obtain ⟨v, hv0, hvB⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdetF
  let c : AllowedPos z → K := fun j => algebraMap F K (v j)
  let t : AllowedPos z → K := fun j => (paramMatrix a a' z r *ᵥ s) (J j)
  have htv (j : AllowedPos z) : ν (t j) = ν (T (J j).row (J j).col) := hv (J j)
  have ht (j : AllowedPos z) : t j ≠ 0 := fun h0 =>
    hTn (J j) (ν.top_iff.mp ((htv j).symm.trans (by rw [h0, ν.map_zero])))
  have hcB : c ᵥ* B = 0 := by
    funext j
    rw [← hB, Pi.zero_apply]
    have h1 := RingHom.map_vecMul (algebraMap F K) BF v j
    rw [hvB, Pi.zero_apply, map_zero] at h1
    exact h1.symm
  have hsum : ∑ j, c j * t j = 0 := by
    have h1 : t = B *ᵥ s := rfl
    change c ⬝ᵥ t = 0
    rw [h1, dotProduct_mulVec, hcB, zero_dotProduct]
  have hcomb := anchor_combination ν T hL hω hConst r hr hCr t ht htv c (fun j => (v j).2)
  rw [hsum, ν.map_zero] at hcomb
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
  have hcj : c j ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr hj
  have hle := Finset.inf_le (f := fun j => ν (c j) + ν (T (J j).row (J j).col))
    (Finset.mem_univ j)
  rw [← hcomb] at hle
  exact (WithTop.add_ne_top.mpr ⟨ν.ne_top_iff.mpr hcj, ν.ne_top_iff.mpr (hTn _)⟩)
    (top_le_iff.mp hle)

/-- The equivalence of **Lemma 2.42**: for `q ∈ Par_ω(L)`, `L` is consistent if and only if
`Inc_𝒜(q)` is invertible and (2.43) holds at `q`. -/
theorem isConsistentLabel_iff_graphbounds (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (q : σ → K) (hq : ∀ i, q i ≠ 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i))) :
    IsConsistentLabel a a' z ν L T ↔
      IsUnit ((paramMatrix a a' z q).submatrix (anchorRows z L) id).det ∧
        AnchorGraphbounds a a' z ν L T q := by
  classical
  let J := anchorRows z L
  constructor
  · rintro ⟨⟨r, hr, hCr⟩, h, hh, hv⟩
    have hUr := isUnit_anchorDet_of_mem_range ν T hL hTn hω hConst r hr hCr h hh hv
    obtain ⟨s, rfl⟩ := hh
    let t : AllowedPos z → K := fun j => (paramMatrix a a' z r *ᵥ s) (J j)
    have htv (j : AllowedPos z) : ν (t j) = ν (T (J j).row (J j).col) := hv (J j)
    have ht (j : AllowedPos z) : t j ≠ 0 := fun h0 =>
      hTn (J j) (ν.top_iff.mp ((htv j).symm.trans (by rw [h0, ν.map_zero])))
    have hG : hatIncAt a a' z L r *ᵥ t = paramMatrix a a' z r *ᵥ s := by
      have h1 : t = (paramMatrix a a' z r).submatrix J id *ᵥ s := rfl
      rw [h1, hatIncAt, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUr,
        Matrix.mul_one]
    refine ⟨isUnit_anchorDet_congr ν T hL hω hConst q r hq hr hCarry hCr hUr, fun p => ?_⟩
    have hmin := hatIncAt_mulVec_value ν T hL hω hConst r hr hCr t ht htv p
    rw [hG] at hmin
    calc _ = Finset.univ.inf fun j => ν (hatIncAt a a' z L r p j) + ν (T (J j).row (J j).col) :=
          Finset.inf_congr rfl fun j _ => by
            rw [hatIncAt_value_eq ν T hL hω hConst q r hq hr hCarry hCr p j]
      _ = _ := hmin.symm
      _ = _ := hv p
  · rintro ⟨hU, hmin⟩
    let t : AllowedPos z → K := fun j => T (J j).row (J j).col
    refine ⟨⟨q, hq, hCarry⟩, hatIncAt a a' z L q *ᵥ t,
      ⟨((paramMatrix a a' z q).submatrix J id)⁻¹ *ᵥ t, ?_⟩, fun p => ?_⟩
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rfl
    · rw [hatIncAt_mulVec_value ν T hL hω hConst q hq hCarry t (fun j => hTn _) (fun j => rfl) p,
        hmin p]

/-- Invertibility of `Inc_𝒜(q)` and (2.43) give the Cramer form of consistency at `q`. -/
theorem labelConsistentAt_of_graphbounds (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (q : σ → K) (hq : ∀ i, q i ≠ 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (hU : IsUnit ((paramMatrix a a' z q).submatrix (anchorRows z L) id).det)
    (hmin : AnchorGraphbounds a a' z ν L T q) : LabelConsistentAt (k := k) ν L hL T q := by
  let t : AllowedPos z → K := fun j => T (anchorRows z L j).row (anchorRows z L j).col
  have h : LabelConsistentAt (k := k) ν L hL T q ↔
      ∀ e : LowerPos n, ν ((hatIncAt a a' z L q *ᵥ t) e) = ν (T e.row e.col) :=
    labelConsistentAt_iff_anchorGraph_value (k := k) ν L hL T hTn hω q hq hConst hCarry t
      (fun j => hTn _) (fun j => rfl) hU
  exact h.mpr fun e =>
    (hatIncAt_mulVec_value ν T hL hω hConst q hq hCarry t (fun j => hTn _) (fun j => rfl) e).trans
      (hmin e)

end Counting
