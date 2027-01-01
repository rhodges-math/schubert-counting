module

public import SchubertCounting.Paper.CountingFormulaLiftData
public import SchubertCounting.Paper.CountingVectorsMinors

/-!
# The minors of a consistent label

Fix a consistent label `L` with anchors `J`, values `W` and independent `ω`, and write
`Δ = Δ_J = det M_J`, `D = M adj(M_J)` (so `G = D / Δ`, (2.39)). For rows `r` the Cramer numerators
on the rows `r f` satisfy `det D_r · Δ = Δ_r · Δ^m` (`det_cramerNum_rows`); this is
`det Ĝ_I = (Δ_I / Δ_J) ∏ t_j / ∏ μ_e`, with the common denominator cleared. Consistency bounds
every entry, `ν D_{ef} ≥ ν Δ + ω_e − ω_{j_f}` with equality exactly in the column of `j(e)`
(`valGe_cramerNum`, `valGt_cramerNum`), so in the expansion of `det D_r` only a matching of the
rows with their anchors reaches the bound, and such a matching exists exactly when the rows form
a transversal (`isTransversal_of_match`, `exists_match`). Hence, for `k` a term of `Δ_r`
(`r` injective, with image `I`):
* `kW − 1_I ω ≥ k_0 W − 1_J ω`, `k_0` the exponent of the least term of `Δ_J`
  (`pointVal_base_le`), strictly unless `I` is a transversal (`pointVal_base_lt`);
* for a transversal, `Δ_I` has a unique least term, with exponent `k_0 + ∑_{e ∈ I} α_e`
  (`isLowest_rowMinor`), and there equality holds (`pointVal_rowMinor_eq`).
-/

@[expose] public section

namespace Counting

open MvPolynomial Matrix

variable {n b : ℕ}

/-- For a square matrix, `det(adj A) · det A = (det A)^m`, `m` the order. -/
theorem det_adjugate_mul_det {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) : A.adjugate.det * A.det = A.det ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · have := Fintype.card_eq_zero_iff.1 h
    simp [Matrix.det_isEmpty]
  · rw [Matrix.det_adjugate, ← pow_succ, Nat.sub_add_cancel h]

/-- Comparison of differences in `ℚ^N` with the lexicographic order. -/
theorem lex_le_of_sub_eq {u v u' v' : Fin b → ℚ} (h : toLex u' ≤ toLex v')
    (e : v - u = v' - u') : toLex u ≤ toLex v := by
  have h' : (0 : Lex (Fin b → ℚ)) ≤ toLex v' - toLex u' := sub_nonneg.2 h
  have : (0 : Lex (Fin b → ℚ)) ≤ toLex v - toLex u := by
    change (0 : Lex (Fin b → ℚ)) ≤ toLex (v - u)
    rw [e]
    exact h'
  exact sub_nonneg.1 this

/-- Strict comparison of differences in `ℚ^N` with the lexicographic order. -/
theorem lex_lt_of_sub_eq {u v u' v' : Fin b → ℚ} (h : toLex u' < toLex v')
    (e : v - u = v' - u') : toLex u < toLex v := by
  have h' : (0 : Lex (Fin b → ℚ)) < toLex v' - toLex u' := sub_pos.2 h
  have : (0 : Lex (Fin b → ℚ)) < toLex v - toLex u := by
    change (0 : Lex (Fin b → ℚ)) < toLex (v - u)
    rw [e]
    exact h'
  exact sub_pos.1 this

/-- The value of a power of a monomial. -/
theorem expVal_nsmul {d : ℕ} (W : Fin d → Fin b → ℚ) (m : ℕ) (α : Fin d →₀ ℕ) :
    expVal W (m • α) = m • expVal W α := by
  induction m with
  | zero => simp [expVal_zero]
  | succ m ih => rw [succ_nsmul, expVal_add, ih, succ_nsmul]

/-- `expRow` is additive. -/
theorem expRow_add {d : ℕ} (α β : Fin d →₀ ℕ) : expRow (α + β) = expRow α + expRow β := by
  funext i
  simp [expRow]

/-- `expRow` of a multiple. -/
theorem expRow_nsmul {d : ℕ} (m : ℕ) (α : Fin d →₀ ℕ) : expRow (m • α) = m • expRow α := by
  funext i
  simp [expRow]

/-- `expRow` of a sum. -/
theorem expRow_sum {d : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Fin d →₀ ℕ) :
    expRow (∑ i ∈ s, A i) = ∑ i ∈ s, expRow (A i) := by
  funext i
  simp [expRow]

variable {a a' z : Equiv.Perm (Fin n)}

/-- **A transversal** of a label: a set of positions with exactly one position in each class. -/
def IsTransversal {d : ℕ} (L : Label n d) (s : Finset (LowerPos n)) : Prop :=
  ∀ j, L.anchor j = j → ∃! e, e ∈ s ∧ L.anchor e = j

variable (a a' z) in
/-- The exponent `k_0` of the least term of `Δ_J`, as an integer row. -/
noncomputable def baseExp (ω : LowerPos n → Fin b → ℚ) (L : Label n (numParams a a' z)) :
    Fin (numParams a a' z) → ℤ :=
  expRow (lowExp (L.values ω) (anchorDet a a' z L))

/-- **The minors of the Cramer numerators, cleared**: `det D_r · Δ_J = Δ_r · Δ_J^m`. -/
theorem det_cramerNum_rows (L : Label n (numParams a a' z)) (r : AllowedPos z → LowerPos n) :
    ((cramerNum a a' z L).submatrix r id).det * anchorDet a a' z L =
      rowMinor a a' z r * anchorDet a a' z L ^ Fintype.card (AllowedPos z) := by
  have h : (cramerNum a a' z L).submatrix r id =
      (formalMatrix a a' z).submatrix r id * adjugate (anchorMat a a' z L) := by
    ext i j
    simp [cramerNum, Matrix.mul_apply]
  rw [h, Matrix.det_mul, mul_assoc, rowMinor, anchorDet, det_adjugate_mul_det]

/-- The objective at a point `(k, 1_I)` of the rows `r`: `kW − ∑_f ω_{r f}`. -/
theorem pointVal_rows {d : ℕ} (W : Fin d → Fin b → ℚ) (ω : LowerPos n → Fin b → ℚ)
    {r : AllowedPos z → LowerPos n} (hr : Function.Injective r) (k : Fin d →₀ ℕ) :
    pointVal W ω (expRow k, indicator (Finset.univ.image r)) = expVal W k - ∑ f, ω (r f) := by
  rw [pointVal, sum_indicator_smul, Finset.sum_image fun x _ y _ h => hr h, expVal_eq_rowVal]
  rfl

variable {ω : LowerPos n → Fin b → ℚ} {L : Label n (numParams a a' z)}
  (hL : L.IsLabel z) (hA : IsConsistent a a' z ω L)

include hL hA

/-- **Bound on the Cramer numerators**: `ν D_{ef} ≥ ν Δ + ω_e − ω_{j_f}`. -/
theorem valGe_cramerNum (e : LowerPos n) (f : AllowedPos z) :
    ValGe (L.values ω) (cramerNum a a' z L e f)
      (polyVec (L.values ω) (anchorDet a a' z L) + ω e - ω (anchorRows z L f)) := by
  intro α hα
  have hN : cramerNum a a' z L e f ≠ 0 := by rintro h; rw [h] at hα; simp at hα
  have h := labelShift_nonneg hL hA e f hN
  rw [labelShift] at h
  refine le_trans (lex_le_of_sub_eq h ?_) (polyVec_le _ hα)
  abel

/-- **Strict bound off the anchor column** (Definition 2.38). -/
theorem valGt_cramerNum (e : LowerPos n) (f : AllowedPos z) (hf : f ≠ labelCol hL e) :
    ValGt (L.values ω) (cramerNum a a' z L e f)
      (polyVec (L.values ω) (anchorDet a a' z L) + ω e - ω (anchorRows z L f)) := by
  intro α hα
  have hN : cramerNum a a' z L e f ≠ 0 := by rintro h; rw [h] at hα; simp at hα
  have h := labelShift_pos hL hA e f hf hN
  rw [labelShift] at h
  refine lt_of_lt_of_le (lex_lt_of_sub_eq h ?_) (polyVec_le _ hα)
  abel

variable (ω) in
/-- The bound `m ν Δ + ∑_f ω_{r f} − ∑_f ω_{j_f}` for the terms of `det D_r`. -/
noncomputable def rowBound (L : Label n (numParams a a' z)) (r : AllowedPos z → LowerPos n) :
    Fin b → ℚ :=
  Fintype.card (AllowedPos z) • polyVec (L.values ω) (anchorDet a a' z L) + ∑ f, ω (r f) -
    ∑ f, ω (anchorRows z L f)

omit hL hA in
/-- The sum of the entry bounds along a permutation. -/
theorem sum_entry_bound (r : AllowedPos z → LowerPos n) (σ : Equiv.Perm (AllowedPos z)) :
    ∑ f, (polyVec (L.values ω) (anchorDet a a' z L) + ω (r (σ f)) - ω (anchorRows z L f)) =
      rowBound ω L r := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Equiv.sum_comp σ (fun f => ω (r f)), rowBound]

/-- Every term of the expansion of `det D_r` lies above the bound. -/
theorem valGe_term (r : AllowedPos z → LowerPos n) (σ : Equiv.Perm (AllowedPos z)) :
    ValGe (L.values ω) (∏ f, cramerNum a a' z L (r (σ f)) f) (rowBound ω L r) := by
  classical
  rw [← sum_entry_bound r σ]
  exact valGe_prod _ _ _ fun f _ => valGe_cramerNum hL hA _ _

/-- A term not matching every row with its anchor lies strictly above the bound. -/
theorem valGt_term (r : AllowedPos z → LowerPos n) (σ : Equiv.Perm (AllowedPos z))
    {f₀ : AllowedPos z} (hf₀ : labelCol hL (r (σ f₀)) ≠ f₀) :
    ValGt (L.values ω) (∏ f, cramerNum a a' z L (r (σ f)) f) (rowBound ω L r) := by
  classical
  rw [← sum_entry_bound r σ]
  exact valGt_prod _ _ _ (Finset.mem_univ f₀) (valGt_cramerNum hL hA _ _ (Ne.symm hf₀))
    fun f _ => valGe_cramerNum hL hA _ _

omit hA in
/-- A matching of the rows with the anchors makes the rows a transversal. -/
theorem isTransversal_of_match {r : AllowedPos z → LowerPos n}
    {σ : Equiv.Perm (AllowedPos z)} (hσ : ∀ f, labelCol hL (r (σ f)) = f) :
    IsTransversal L (Finset.univ.image r) := by
  intro j hj
  obtain ⟨f, hf⟩ := exists_anchorRows hL.card_anchor hj
  refine ⟨r (σ f), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
  · rw [← anchorRows_labelCol hL, hσ f, hf]
  · rintro e ⟨he, hej⟩
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 he
    have h1 := hσ (σ.symm g)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : anchorRows z L (σ.symm g) = anchorRows z L f := by
      rw [← h1, anchorRows_labelCol hL, hej, hf]
    rw [← anchorRows_injective hL.card_anchor h2, Equiv.apply_symm_apply]

omit hA in
/-- For a transversal, the rows can be matched with the anchors. -/
theorem exists_match {r : AllowedPos z → LowerPos n} (hT : IsTransversal L (Finset.univ.image r)) :
    ∃ σ : Equiv.Perm (AllowedPos z), ∀ f, labelCol hL (r (σ f)) = f := by
  have hex : ∀ f, ∃ g, L.anchor (r g) = anchorRows z L f := fun f => by
    obtain ⟨e, ⟨he, hej⟩, -⟩ := hT _ (anchor_anchorRows hL.card_anchor f)
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 he
    exact ⟨g, hej⟩
  choose τ hτ using hex
  have hlc : ∀ f, labelCol hL (r (τ f)) = f := fun f =>
    anchorRows_injective hL.card_anchor ((anchorRows_labelCol hL _).trans (hτ f))
  have hinj : Function.Injective τ := fun f f' h => by rw [← hlc f, ← hlc f', h]
  exact ⟨Equiv.ofBijective τ hinj.bijective_of_finite, hlc⟩

omit hA in
/-- The matching is unique. -/
theorem match_unique {r : AllowedPos z → LowerPos n} {σ σ' : Equiv.Perm (AllowedPos z)}
    (hσ : ∀ f, labelCol hL (r (σ f)) = f) (hσ' : ∀ f, labelCol hL (r (σ' f)) = f) :
    σ = σ' := by
  have h : σ.symm = σ'.symm := by
    ext g
    have h1 := hσ (σ.symm g)
    have h2 := hσ' (σ'.symm g)
    rw [Equiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2]
  rw [← σ.symm_symm, h, Equiv.symm_symm]

/-- **The bound on `det D_r`**: every term lies above `rowBound`. -/
theorem valGe_det_rows (r : AllowedPos z → LowerPos n) :
    ValGe (L.values ω) ((cramerNum a a' z L).submatrix r id).det (rowBound ω L r) :=
  valGe_det _ fun σ => valGe_term hL hA r σ

/-- Off a transversal every term of `det D_r` lies strictly above the bound. -/
theorem valGt_det_rows {r : AllowedPos z → LowerPos n}
    (hT : ¬ IsTransversal L (Finset.univ.image r)) :
    ValGt (L.values ω) ((cramerNum a a' z L).submatrix r id).det (rowBound ω L r) := by
  refine valGt_det _ fun σ => ?_
  by_cases h : ∀ f, labelCol hL (r (σ f)) = f
  · exact absurd (isTransversal_of_match hL h) hT
  · obtain ⟨f₀, hf₀⟩ := not_forall.1 h
    exact valGt_term hL hA r σ hf₀

/-- **The least term of `det D_r` on a transversal**: the matching term has a unique least
monomial, the sum of the least monomials of the `D_{e j(e)}`, of value `rowBound`. -/
theorem isLowest_det_rows (hω : LinearIndependent ℚ ω) {r : AllowedPos z → LowerPos n}
    {σ : Equiv.Perm (AllowedPos z)} (hσ : ∀ f, labelCol hL (r (σ f)) = f) :
    IsLowest (L.values ω) ((cramerNum a a' z L).submatrix r id).det
      (∑ f, lowExp (L.values ω) (cramerNum a a' z L (r (σ f)) f)) ∧
    expVal (L.values ω) (∑ f, lowExp (L.values ω) (cramerNum a a' z L (r (σ f)) f)) =
      rowBound ω L r := by
  classical
  have hW := Label.linearIndependent_values hL hω
  have hne : ∀ f, cramerNum a a' z L (r (σ f)) f ≠ 0 := fun f => by
    have := cramerNum_labelCol_ne hL hA (r (σ f))
    rwa [hσ f] at this
  have hval : expVal (L.values ω) (∑ f, lowExp (L.values ω) (cramerNum a a' z L (r (σ f)) f)) =
      rowBound ω L r := by
    rw [← sum_entry_bound r σ]
    have hsum : ∀ (s : Finset (AllowedPos z)), expVal (L.values ω)
        (∑ f ∈ s, lowExp (L.values ω) (cramerNum a a' z L (r (σ f)) f)) =
        ∑ f ∈ s, expVal (L.values ω) (lowExp (L.values ω) (cramerNum a a' z L (r (σ f)) f)) :=
      fun s => by
        induction s using Finset.induction_on with
        | empty => simp [expVal_zero]
        | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, expVal_add, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [expVal_lowExp _ (hne f)]
    have h := labelShift_labelCol hL hA (r (σ f))
    rw [hσ f, labelShift] at h
    rw [← sub_eq_zero, ← h]
    abel
  refine ⟨isLowest_det _ σ ?_ fun σ' hσ' => ?_, hval⟩
  · exact isLowest_prod _ _ _ fun f _ => isLowest_lowExp hW (hne f)
  · rw [hval]
    by_cases h : ∀ f, labelCol hL (r (σ' f)) = f
    · exact absurd (match_unique hL h hσ) hσ'
    · obtain ⟨f₀, hf₀⟩ := not_forall.1 h
      exact valGt_term hL hA r σ' hf₀

/-- `Δ_r ≠ 0` gives the identity of least monomials `lowExp(det D_r · Δ) = lowExp Δ_r + m k_0`
and the bound `ν Δ_r ≥ ν Δ + ∑ ω_{r f} − ∑ ω_{j_f}` (strict off a transversal). -/
theorem polyVec_rowMinor_ge (hω : LinearIndependent ℚ ω) {r : AllowedPos z → LowerPos n}
    (hne : rowMinor a a' z r ≠ 0) :
    toLex (polyVec (L.values ω) (anchorDet a a' z L) + ∑ f, ω (r f) - ∑ f, ω (anchorRows z L f))
      ≤ toLex (polyVec (L.values ω) (rowMinor a a' z r)) ∧
    (¬ IsTransversal L (Finset.univ.image r) →
      toLex (polyVec (L.values ω) (anchorDet a a' z L) + ∑ f, ω (r f) -
        ∑ f, ω (anchorRows z L f)) < toLex (polyVec (L.values ω) (rowMinor a a' z r))) := by
  have hW := Label.linearIndependent_values hL hω
  have hlow := ((isLowest_lowExp hW hne).mul
    ((isLowest_lowExp hW hA.1).pow (Fintype.card (AllowedPos z)))).1
  rw [← det_cramerNum_rows] at hlow
  have hv : expVal (L.values ω) (lowExp (L.values ω) (rowMinor a a' z r) +
      Fintype.card (AllowedPos z) • lowExp (L.values ω) (anchorDet a a' z L)) =
      polyVec (L.values ω) (rowMinor a a' z r) +
        Fintype.card (AllowedPos z) • polyVec (L.values ω) (anchorDet a a' z L) := by
    rw [expVal_add, expVal_nsmul, expVal_lowExp _ hne, expVal_lowExp _ hA.1]
  have he : polyVec (L.values ω) (rowMinor a a' z r) - (polyVec (L.values ω)
      (anchorDet a a' z L) + ∑ f, ω (r f) - ∑ f, ω (anchorRows z L f)) =
      (polyVec (L.values ω) (rowMinor a a' z r) +
        Fintype.card (AllowedPos z) • polyVec (L.values ω) (anchorDet a a' z L)) -
      (rowBound ω L r + polyVec (L.values ω) (anchorDet a a' z L)) := by
    rw [rowBound]
    abel
  refine ⟨lex_le_of_sub_eq ?_ he, fun hT => lex_lt_of_sub_eq ?_ he⟩
  · have := ((valGe_det_rows hL hA r).mul (valGe_polyVec _)) _ hlow.1
    rwa [hv] at this
  · have := ((valGt_det_rows hL hA hT).mul_valGe (valGe_polyVec _)) _ hlow.1
    rwa [hv] at this

/-- The objective at the base point `(k_0, 1_J)`: `ν Δ_J − ∑_f ω_{j_f}`. -/
theorem pointVal_base :
    pointVal (L.values ω) ω (baseExp a a' z ω L, indicator (Finset.univ.image (anchorRows z L))) =
      polyVec (L.values ω) (anchorDet a a' z L) - ∑ f, ω (anchorRows z L f) := by
  rw [baseExp, pointVal_rows _ _ (anchorRows_injective hL.card_anchor), expVal_lowExp _ hA.1]

/-- **The base point minimizes on every minor**: `kW − 1_I ω ≥ k_0 W − 1_J ω` for every term
`q^k` of `Δ_I`. -/
theorem pointVal_base_le (hω : LinearIndependent ℚ ω) {r : AllowedPos z → LowerPos n}
    (hr : Function.Injective r) {k : Fin (numParams a a' z) →₀ ℕ}
    (hk : k ∈ (rowMinor a a' z r).support) :
    toLex (pointVal (L.values ω) ω
        (baseExp a a' z ω L, indicator (Finset.univ.image (anchorRows z L)))) ≤
      toLex (pointVal (L.values ω) ω (expRow k, indicator (Finset.univ.image r))) := by
  have hne : rowMinor a a' z r ≠ 0 := by rintro h; rw [h] at hk; simp at hk
  rw [pointVal_base hL hA, pointVal_rows _ _ hr]
  have h1 := (polyVec_rowMinor_ge hL hA hω hne).1
  have h2 := polyVec_le (L.values ω) hk
  refine le_trans (lex_le_of_sub_eq
    (v := polyVec (L.values ω) (rowMinor a a' z r) - ∑ f, ω (r f)) h1 ?_)
      (lex_le_of_sub_eq h2 ?_) <;> abel

/-- **Off a transversal the inequality is strict.** -/
theorem pointVal_base_lt (hω : LinearIndependent ℚ ω) {r : AllowedPos z → LowerPos n}
    (hr : Function.Injective r) (hT : ¬ IsTransversal L (Finset.univ.image r))
    {k : Fin (numParams a a' z) →₀ ℕ} (hk : k ∈ (rowMinor a a' z r).support) :
    toLex (pointVal (L.values ω) ω
        (baseExp a a' z ω L, indicator (Finset.univ.image (anchorRows z L)))) <
      toLex (pointVal (L.values ω) ω (expRow k, indicator (Finset.univ.image r))) := by
  have hne : rowMinor a a' z r ≠ 0 := by rintro h; rw [h] at hk; simp at hk
  rw [pointVal_base hL hA, pointVal_rows _ _ hr]
  have h1 := (polyVec_rowMinor_ge hL hA hω hne).2 hT
  have h2 := polyVec_le (L.values ω) hk
  refine lt_of_lt_of_le (lex_lt_of_sub_eq
    (v := polyVec (L.values ω) (rowMinor a a' z r) - ∑ f, ω (r f)) h1 ?_)
      (lex_le_of_sub_eq h2 ?_) <;> abel

end Counting
