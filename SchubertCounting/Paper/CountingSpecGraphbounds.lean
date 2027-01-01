module

public import SchubertCounting.Paper.CountingSpecAnchorGauss
public import SchubertCounting.Paper.CountingGenericCountGraphEval
public import SchubertCounting.Paper.CountingValueLatticeField
public import SchubertCounting.Paper.CountingLabelCostSpan
public import Mathlib.Algebra.Order.Module.Equiv
public import SchubertCounting.Paper.CountingConsistTermsMin

/-! # Consistency over an algebraic closure (Proposition 5.5)

Let `K ⊆ 𝕜` be fields (for instance `𝕜 = K̄`), `ν_ω` a valuation on a field `𝔽 ⊇ 𝕜` with values in
`ℚ^N` (compared lexicographically) and trivial on `𝕜`, `g` a lower triangular matrix over `𝔽`
with nonzero entries and `ν_ω(g_p) = ω_p` for a basis `ω`, and `r ∈ Par_ω(L)`.

* `graphbounds_min`: **Proposition 5.5** with (5.6): `L` is consistent over `𝕜`
  (Definition 2.38) if and only if `det Inc_𝒜(q)` is nonzero over `K(q)` and
  `min_a {ν(Inc^(q)_{p,a}) + ω_a} = ω_p` for every `p`, for the Gauss valuation `ν` on `K(q)`
  trivial on `K` with `[ν(q_i)]_i = Q_{ω,L}`; and the criterion is the same over every field
  `F ⊇ K`.
* `graphbounds`: the same criterion for the Cramer form `LabelConsistentAt`, with the minima
  written as the valuations `ν(Ψ_𝒜(q,t)_p)` of `Ψ_𝒜(q,t)_p = ∑_a Inc^(q)_{p,a} t_a` for the
  Gauss valuation on `K(q,t)` with `ν(t_a) = ω_a`. The proof shows that evaluation at
  `(r, g_𝒜)` identifies the Gauss valuation with `ν_ω`, and passes from `𝕜` to `K` by
  `isConsistentOver_congr_field`.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Matrix Finset GaussSeries BruhatIntervals.TypeA

noncomputable section

variable {k 𝔽 : Type} [Field k] [Field 𝔽] [Algebra k 𝔽] {b : ℕ}

/-- For `x` with `ℚ`-independent values in `ℚ^N`, `ν(P(x))` is the Gauss valuation of `P`
trivial on `k`. -/
private theorem aeval_eq_lexGauss {ι : Type} [Fintype ι]
    (ν : AddValuation 𝔽 (WithTop (Lex (Fin b → ℚ)))) (x : ι → 𝔽) (hx : ∀ i, x i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k 𝔽 c) = 0) (c : ι → Fin b → ℚ)
    (hc : ∀ i, val0 ν (x i) = toLex (c i)) (hInd : LinearIndependent ℚ (toLex ∘ c))
    (P : MvPolynomial ι k) :
    ν (aeval x P) = weightedGauss (trivialValuation _) (gaussCosts (toLex ∘ c)) P := by
  classical
  let U := toLex ∘ c
  have hU : (fun i => val0 ν (x i)) = U := funext hc
  have hw (m : ι →₀ ℕ) : gaussCosts U m = ∑ i, m i • U i := by
    rw [gaussCosts, Finsupp.liftAddHom_apply, Finsupp.sum_fintype]
    · rfl
    · exact fun i => zero_nsmul (U i)
  by_cases hp : P = 0
  · rw [hp, map_zero, ν.map_zero, weightedGauss_zero]
  have hInd' : LinearIndependent ℚ (fun i => (AddMonoidHom.id _) (val0 ν (x i))) := by
    simpa only [AddMonoidHom.id_apply, hU] using hInd
  obtain ⟨m, hm, hn, hv, hmin⟩ := exists_aeval_monomial_value ν (AddMonoidHom.id _) hConst hx
    hInd' hp
  have hw2 (m : ι →₀ ℕ) : gaussCosts U m = ∑ i, m i • val0 ν (x i) := by
    rw [hw]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]; rfl
  have ht {e : ι →₀ ℕ} (he : e ∈ P.support) :
      weightedTerm (trivialValuation _) (gaussCosts U) P e = ↑(gaussCosts U e) := by
    rw [weightedTerm, trivialValuation_of_ne _ (mem_support_iff.mp he), zero_add]
  change ν (aeval x P) = P.support.inf (weightedTerm (trivialValuation _) (gaussCosts U) P)
  rw [← coe_val0 ν hn, hv, ← hw2]
  refine le_antisymm (Finset.le_inf fun e he => ?_) ((Finset.inf_le hm).trans_eq (ht hm))
  rw [ht he, WithTop.coe_le_coe]
  by_cases h : e = m
  · rw [h]
  · rw [hw2, hw2]
    exact (hmin e he h).le

variable {n : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "a₁" => Fin.revPerm * u
local notation "a₂" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Lbl" => Label n (numParams a₁ a₂ ζ)

/-- The criterion of Proposition 5.5 for the Cramer form `LabelConsistentAt` of consistency at
`r ∈ Par_ω(L)`: `det Inc_𝒜(q)` is a nonzero polynomial over `K` and `ν(Ψ_𝒜(q,t)_p) = ω_p` for
every lower triangular position `p`, for the Gauss valuation `ν` on `K(q,t)` trivial on `K` with
`[ν(q_i)]_i = Q_{ω,L}` and `ν(t_a) = ω_a`. -/
theorem graphbounds (K : Type) [Field K] [Algebra K k]
    (ν : AddValuation 𝔽 (WithTop (Lex (Fin b → ℚ)))) (L : Lbl) (hL : L.IsLabel ζ)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω)
    (T : Matrix (Fin n) (Fin n) 𝔽) (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hTω : ∀ e : LowerPos n, ν (T e.row e.col) = ↑(toLex (ω e)))
    (r : Fin (numParams a₁ a₂ ζ) → 𝔽) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k 𝔽 c) = 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (r i))) :
    LabelConsistentAt (k := k) ν L hL T r ↔
      ((incFrac K a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det ≠ 0 ∧
        ∀ p, lexGauss (Sum.elim (L.values ω) (ω ∘ anchorRows ζ L)) (psiAnchor K a₁ a₂ ζ L p) =
          ↑(toLex (ω p)) := by
  classical
  let t := toLexLinearEquiv ℚ (Fin b → ℚ)
  have hT0 (e : LowerPos n) : val0 ν (T e.row e.col) = toLex (ω e) := by
    rw [val0, hTω]
    rfl
  have hTv : (fun e : LowerPos n => val0 ν (T e.row e.col)) = toLex ∘ ω := funext hT0
  have hωΓ : LinearIndependent ℚ (toLex ∘ ω) :=
    hω.map' t.toLinearMap (LinearMap.ker_eq_bot.mpr t.injective)
  have hrowQ (e : LowerPos n) : (toLex ∘ ω) e - (toLex ∘ ω) (L.anchor e) =
      ∑ i, (L.row e i : ℚ) • (toLex ∘ L.values ω) i := by
    by_cases he : L.anchor e = e
    · simp [he, hL.row_anchor e he]
    · change toLex (ω e - ω (L.anchor e)) = toLex (∑ i, (L.row e i : ℚ) • L.values ω i)
      rw [← Label.rowVal_values hL ω he]
      rfl
  have hcarry' : LabelCarriesValues L (toLex ∘ ω) (toLex ∘ L.values ω) := fun e => by
    rw [hrowQ e]
    simp only [Int.cast_smul_eq_zsmul]
  have hW : (fun i => val0 ν (r i)) = toLex ∘ L.values ω :=
    label_values_eq_of_carries hL (toLex ∘ ω) _ _ (hTv ▸ hCarry) hcarry'
  have hInd : LinearIndependent ℚ (toLex ∘ Sum.elim (L.values ω) (ω ∘ anchorRows ζ L)) := by
    have h := (label_costSpan hL (toLex ∘ ω) (toLex ∘ L.values ω) hωΓ hrowQ).1
    convert h using 1
    funext x
    cases x <;> rfl
  let x : ScalarGraphVar a₁ a₂ ζ → 𝔽 :=
    Sum.elim r fun j => T (anchorRows ζ L j).row (anchorRows ζ L j).col
  have hx (i : ScalarGraphVar a₁ a₂ ζ) : x i ≠ 0 := by
    cases i with
    | inl i => exact hr i
    | inr j => exact hTn _
  have hxv (i : ScalarGraphVar a₁ a₂ ζ) :
      val0 ν (x i) = toLex (Sum.elim (L.values ω) (ω ∘ anchorRows ζ L) i) := by
    cases i with
    | inl i => exact congrFun hW i
    | inr j => exact hT0 _
  have key (P : MvPolynomial (ScalarGraphVar a₁ a₂ ζ) ℤ) :
      ν (evalLabelGraph (k := k) L T r P) =
        lexGauss (Sum.elim (L.values ω) (ω ∘ anchorRows ζ L)) (intFrac k _ P) := by
    change ν (aeval x (P.map (Int.castRingHom k))) = _
    rw [aeval_eq_lexGauss ν x hx hConst _ hxv hInd, intFrac, RingHom.comp_apply, lexGauss,
      weightedGaussFrac_algebraMap]
  rw [← isConsistentOver_iff_anchorValuation K u v w ω L,
    isConsistentOver_congr_field K u v w k ω L]
  unfold IsConsistentOver
  rw [fieldLexGraphTest_iff_lexGauss,
    labelConsistentAt_iff_scalarGraph_values ν L hL T hTn r hr hConst (hTv ▸ hωΓ) hCarry]
  refine and_congr ?_ (forall_congr' fun e => ?_)
  · rw [ne_eq, ne_eq, ← ν.top_iff, ← (lexGauss _).top_iff, key]
  · rw [AddValuation.map_div, AddValuation.map_div, key, key, hTω]


/-- **Proposition 5.5 and (5.6).** In the setting of `graphbounds`, `L` is consistent over `𝕜`
(Definition 2.38) if and only if `Inc_𝒜(q)` is invertible over `K(q)` and
`min_{a ∈ 𝒜} {ν(Inc^(q)_{p,a}) + ω_a} = ω_p` for every lower triangular position `p`, for the
Gauss valuation `ν` on `K(q)` trivial on `K` with `[ν(q_i)]_i = Q_{ω,L}`. Moreover, for a field
extension `K ⊆ F` this criterion holds over `K` if and only if it holds over `F`. -/
theorem graphbounds_min (K : Type) [Field K] [Algebra K k]
    (ν : AddValuation 𝔽 (WithTop (Lex (Fin b → ℚ)))) (L : Lbl) (hL : L.IsLabel ζ)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω)
    (T : Matrix (Fin n) (Fin n) 𝔽) (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hTω : ∀ e : LowerPos n, ν (T e.row e.col) = ↑(toLex (ω e)))
    (r : Fin (numParams a₁ a₂ ζ) → 𝔽) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k 𝔽 c) = 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (r i))) :
    (IsConsistentLabel a₁ a₂ ζ ν L T ↔
      ((incFrac K a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det ≠ 0 ∧
        ∀ p, (univ.inf fun j => lexGauss (L.values ω) (hatInc K a₁ a₂ ζ L p j) +
          ↑(toLex (ω (anchorRows ζ L j)))) = ↑(toLex (ω p))) ∧
    ∀ (F : Type) [Field F] [Algebra K F],
      (((incFrac K a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det ≠ 0 ∧
        ∀ p, (univ.inf fun j => lexGauss (L.values ω) (hatInc K a₁ a₂ ζ L p j) +
          ↑(toLex (ω (anchorRows ζ L j)))) = ↑(toLex (ω p))) ↔
      (((incFrac F a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det ≠ 0 ∧
        ∀ p, (univ.inf fun j => lexGauss (L.values ω) (hatInc F a₁ a₂ ζ L p j) +
          ↑(toLex (ω (anchorRows ζ L j)))) = ↑(toLex (ω p))) := by
  have hTv : (fun e : LowerPos n => val0 ν (T e.row e.col)) = toLex ∘ ω := funext fun e => by
    rw [val0, hTω]
    rfl
  have hωΓ : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)) := by
    rw [hTv]
    exact hω.map' (toLexLinearEquiv ℚ (Fin b → ℚ)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (toLexLinearEquiv ℚ (Fin b → ℚ)).injective)
  refine ⟨?_, fun F _ _ => ?_⟩
  · rw [isConsistentLabel_iff_labelConsistentAt (k := k) ν T hL hTn hωΓ hConst r hr hCarry,
      graphbounds u v w K ν L hL ω hω T hTn hTω r hr hConst hCarry,
      ← isConsistentOver_iff_anchorValuation K u v w ω L, isConsistentOver_iff_min]
  · rw [← isConsistentOver_iff_min, ← isConsistentOver_iff_min,
      isConsistentOver_congr_field K u v w F ω L]

end

end Counting.Spec
