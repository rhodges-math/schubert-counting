module

public import SchubertCounting.Paper.CountingAnchorGraphValueTest
public import SchubertCounting.Paper.CountingValueLatticePrescribedFiber

/-! # Consistent labels and the valuation fiber (Definition 2.38, Lemma 2.40)

The setting of §2.6: `ν = ν_ω` is a valuation on a field `K` (an algebraic closure of `𝕜(g)`)
with values in a totally ordered `ℚ`-vector space `Γ`, trivial on the coefficient field `𝕜`
(here `k`). The lower triangular matrix `g` is `T`, with nonzero entries whose values
`ω_p = ν(g_p)` are linearly independent over `ℚ`. For a label `L`, the set `Par_ω(L)` of
parameter tuples with `[ν(q_i)]_i = Q_{ω,L}` is `PrescribedLabelFiber ν L g`, and `Inc(q)` is
`paramMatrix a a' z q` (`incMatrix_scalar_eq_paramMatrix`), with `a = w₀u`, `a' = w₀v` and
`z = w₀w`.

* `IsConsistentLabel`: **Definition 2.38**, consistency with respect to `ω`.
* `consistentLabelsWrt`: the set `Lab_ω(w)` of consistent labels.
* `hatIncAt`: the matrix `Inc^(q) = Inc(q) Inc_𝒜(q)⁻¹`.
* `label_valuation_fiber`: **Lemma 2.40**; `anchor_combination` is **(2.41)**.
-/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial

variable {n : ℕ} {k K : Type} {Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable (a a' z : Equiv.Perm (Fin n))

local notation "σ" => Fin (numParams a a' z)

/-- **Definition 2.38.** A label `L` is consistent with respect to `ω` if there are
`q ∈ Par_ω(L)` and `h ∈ im Inc(q)` with `ν_ω(h_p) = ω_p` for every lower triangular
position `p`, where `ω_p = ν_ω(g_p)`. -/
def IsConsistentLabel (ν : AddValuation K (WithTop Γ)) (L : Label n (numParams a a' z))
    (T : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ q : PrescribedLabelFiber ν L (fun e : LowerPos n => T e.row e.col),
    ∃ h ∈ LinearMap.range (paramMatrix a a' z q.1).mulVecLin,
      ∀ p : LowerPos n, ν (h p) = ν (T p.row p.col)

open Classical in
/-- **`Lab_ω(w)`**, the labels consistent with respect to `ω` (Definition 2.38). -/
noncomputable def consistentLabelsWrt (ν : AddValuation K (WithTop Γ))
    (T : Matrix (Fin n) (Fin n) K) : Finset (Label n (numParams a a' z)) :=
  (labelCandidates n (numParams a a' z) (Fintype.card (AllowedPos z))).filter fun L =>
    L.IsLabel z ∧ IsConsistentLabel a a' z ν L T

/-- Membership in `Lab_ω(w)`. -/
theorem mem_consistentLabelsWrt (ν : AddValuation K (WithTop Γ))
    (T : Matrix (Fin n) (Fin n) K) (L : Label n (numParams a a' z)) :
    L ∈ consistentLabelsWrt a a' z ν T ↔ L.IsLabel z ∧ IsConsistentLabel a a' z ν L T := by
  classical
  rw [consistentLabelsWrt, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_labelCandidates h.1.row_bound, h⟩⟩

/-- **`Inc^(q) = Inc(q) Inc_𝒜(q)⁻¹`**, for the anchors `𝒜` of `L`. -/
noncomputable def hatIncAt (L : Label n (numParams a a' z)) (q : σ → K) :
    Matrix (LowerPos n) (AllowedPos z) K :=
  paramMatrix a a' z q * ((paramMatrix a a' z q).submatrix (anchorRows z L) id)⁻¹

variable {a a' z}

/-- The entries of `Inc^(q)` lie in `𝕜(q)`: they are the Cramer quotients. -/
theorem hatIncAt_eq_cramer (L : Label n (numParams a a' z)) (q : σ → K) (e : LowerPos n)
    (j : AllowedPos z) :
    hatIncAt a a' z L q e j =
      aeval q (cramerNumOver a a' z k L e j) / aeval q (anchorDetOver a a' z k L) := by
  have h := anchor_incidence_coordinate_eq_cramer (k := k) L q e j
  unfold hatIncAt
  exact h

/-- The entries of `Inc^(q)` lie in the subfield `𝕜(q)`. -/
theorem hatIncAt_mem_adjoin (L : Label n (numParams a a' z)) (q : σ → K) (e : LowerPos n)
    (j : AllowedPos z) : hatIncAt a a' z L q e j ∈ IntermediateField.adjoin k (Set.range q) := by
  rw [hatIncAt_eq_cramer (k := k)]
  exact (IntermediateField.mem_adjoin_range_iff k q _).2
    ⟨cramerNumOver a a' z k L e j, anchorDetOver a a' z k L, rfl⟩

section Fiber

variable [Module ℚ Γ] (ν : AddValuation K (WithTop Γ)) {L : Label n (numParams a a' z)}
  (T : Matrix (Fin n) (Fin n) K)

/-- For `q ∈ Par_ω(L)` and anchor entries `t` with `ν(t_a) = ω_a`, the values of the `t_a` and
the `q_i` are linearly independent over `ℚ`. -/
theorem anchorParam_values_independent (hL : L.IsLabel z)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (q : σ → K) (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (t : AllowedPos z → K)
    (htv : ∀ j, ν (t j) = ν (T (anchorRows z L j).row (anchorRows z L j).col)) :
    LinearIndependent ℚ (Sum.elim (fun j => val0 ν (t j)) (fun i => val0 ν (q i))) := by
  have hA (j : AllowedPos z) :
      val0 ν (t j) = val0 ν (T (anchorRows z L j).row (anchorRows z L j).col) := by
    rw [val0, val0, htv]
  rw [funext hA]
  exact Label.anchorParamValues_independent hL (fun e : LowerPos n => val0 ν (T e.row e.col))
    (fun i => val0 ν (q i)) hω hCarry

omit [Module ℚ Γ] in
/-- The values of `Sum.elim t q` are those of `t` and `q`. -/
private theorem val0_sumElim (t : AllowedPos z → K) (q : σ → K) :
    (fun x => val0 ν (Sum.elim t q x)) =
      Sum.elim (fun j => val0 ν (t j)) (fun i => val0 ν (q i)) := by
  funext x
  cases x <;> rfl

/-- **(2.41).** For `q ∈ Par_ω(L)`, anchor entries `t` with `ν(t_a) = ω_a`, and coefficients
`f_a ∈ 𝕜(q)`: `ν(∑_a f_a t_a) = min_a {ν(f_a) + ω_a}`. -/
theorem anchor_combination (hL : L.IsLabel z)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (q : σ → K) (hq : ∀ i, q i ≠ 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (t : AllowedPos z → K) (ht : ∀ j, t j ≠ 0)
    (htv : ∀ j, ν (t j) = ν (T (anchorRows z L j).row (anchorRows z L j).col))
    (f : AllowedPos z → K) (hf : ∀ j, f j ∈ IntermediateField.adjoin k (Set.range q)) :
    ν (∑ j, f j * t j) =
      Finset.univ.inf fun j => ν (f j) + ν (T (anchorRows z L j).row (anchorRows z L j).col) := by
  rw [valued_anchor_combination ν q t hq ht hConst
    (anchorParam_values_independent ν T hL hω q hCarry t htv) f hf]
  exact Finset.inf_congr rfl fun j _ => by rw [htv]

/-- For two choices of `q ∈ Par_ω(L)` and of anchor entries `t`, nonzero polynomials over `𝕜`
take the same finite valuation. -/
theorem aeval_anchorParam_value_eq (hL : L.IsLabel z)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (q q' : σ → K) (hq : ∀ i, q i ≠ 0) (hq' : ∀ i, q' i ≠ 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (hCarry' : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q' i)))
    (t t' : AllowedPos z → K) (ht : ∀ j, t j ≠ 0) (ht' : ∀ j, t' j ≠ 0)
    (htv : ∀ j, ν (t j) = ν (T (anchorRows z L j).row (anchorRows z L j).col))
    (htv' : ∀ j, ν (t' j) = ν (T (anchorRows z L j).row (anchorRows z L j).col))
    (P : MvPolynomial (AllowedPos z ⊕ σ) k) (hP : P ≠ 0) :
    ν (aeval (Sum.elim t q) P) ≠ ⊤ ∧
      ν (aeval (Sum.elim t q) P) = ν (aeval (Sum.elim t' q') P) := by
  have hx : ∀ x, Sum.elim t q x ≠ 0 := by
    rintro (j | i)
    exacts [ht j, hq i]
  have hx' : ∀ x, Sum.elim t' q' x ≠ 0 := by
    rintro (j | i)
    exacts [ht' j, hq' i]
  have hW : LinearIndependent ℚ (fun x => val0 ν (Sum.elim t q x)) := by
    rw [val0_sumElim]
    exact anchorParam_values_independent ν T hL hω q hCarry t htv
  have hQ : (fun i => val0 ν (q' i)) = fun i => val0 ν (q i) :=
    label_values_eq_of_carries hL _ _ _ hCarry' hCarry
  have hValues (x : AllowedPos z ⊕ σ) : val0 ν (Sum.elim t' q' x) = val0 ν (Sum.elim t q x) := by
    cases x with
    | inl j => exact congrArg (WithTop.untopD 0) ((htv' j).trans (htv j).symm)
    | inr i => exact congrFun hQ i
  obtain ⟨-, -, hne, -, -⟩ := exists_aeval_monomial_value ν (AddMonoidHom.id Γ) hConst hx
    (by simpa only [AddMonoidHom.id_apply] using hW) hP
  exact ⟨ν.ne_top_iff.mpr hne,
    aeval_values_eq_of_generator_values_eq ν _ _ hx hx' hConst hW hValues P⟩

/-- **Lemma 2.40.** Let `L` be a label with anchor set `𝒜`. Then `Par_ω(L)` is nonempty. For
`q ∈ Par_ω(L)` and nonzero anchor entries `t` with `ν(t_a) = ω_a`, the `q_i` and the `t_a` are
algebraically independent over `𝕜`; the valuation of every nonzero polynomial over `𝕜` in them
is finite and independent of the choice of `q` and `t`; and (2.41) holds for coefficients in
`𝕜(q)`. -/
theorem label_valuation_fiber [IsAlgClosed K] (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) :
    let ParL := PrescribedLabelFiber ν L (fun e : LowerPos n => T e.row e.col)
    let Tₐ (j : AllowedPos z) := T (anchorRows z L j).row (anchorRows z L j).col
    Nonempty ParL ∧
      ∀ (q : ParL) (t : AllowedPos z → K), (∀ j, t j ≠ 0) → (∀ j, ν (t j) = ν (Tₐ j)) →
        AlgebraicIndependent k (Sum.elim t q.1) ∧
        (∀ (q' : ParL) (t' : AllowedPos z → K), (∀ j, t' j ≠ 0) → (∀ j, ν (t' j) = ν (Tₐ j)) →
          ∀ P : MvPolynomial (AllowedPos z ⊕ σ) k, P ≠ 0 →
            ν (aeval (Sum.elim t q.1) P) ≠ ⊤ ∧
              ν (aeval (Sum.elim t q.1) P) = ν (aeval (Sum.elim t' q'.1) P)) ∧
        ∀ f : AllowedPos z → K, (∀ j, f j ∈ IntermediateField.adjoin k (Set.range q.1)) →
          ν (∑ j, f j * t j) = Finset.univ.inf fun j => ν (f j) + ν (Tₐ j) := by
  intro ParL Tₐ
  refine ⟨(prescribed_label_valuation_fiber ν L hL _ hTn hω hConst).1,
    fun q t ht htv => ⟨?_, fun q' t' ht' htv' P hP => ?_, fun f hf => ?_⟩⟩
  · have hx : ∀ x, Sum.elim t q.1 x ≠ 0 := by
      rintro (j | i)
      exacts [ht j, q.2.1 i]
    refine algebraicIndependent_of_indep_values ν _ hx hConst ?_
    rw [val0_sumElim]
    exact anchorParam_values_independent ν T hL hω q.1 q.2.2 t htv
  · exact aeval_anchorParam_value_eq ν T hL hω hConst q.1 q'.1 q.2.1 q'.2.1 q.2.2 q'.2.2
      t t' ht ht' htv htv' P hP
  · exact anchor_combination ν T hL hω hConst q.1 q.2.1 q.2.2 t ht htv f hf

end Fiber

end Counting
