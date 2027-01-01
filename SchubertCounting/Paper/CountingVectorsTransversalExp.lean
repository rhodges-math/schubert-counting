module

public import SchubertCounting.Paper.CountingVectorsTransversal

/-!
# The transversal points of a consistent label

For a consistent label `L` (independent `ω`) and a transversal `I`, the minor `Δ_I` has a unique
least term, with exponent `k_0 + ∑_{e ∈ I} α_e` (`isLowest_rowMinor`): in the formula for `det Ĝ_I`
the factors `t_j` cancel and the remaining factor is `q^{−∑_{e ∈ I} α_e}`. The *transversal points*
`(k_0 + ∑_{e ∈ I} α_e, 1_I)` (`transPoint`) are generating points of `𝓟`, and on the generating
points the objective `kW − χω` takes its least value `k_0 W − 1_J ω` exactly at them
(`pointVal_minorPoints`). -/

@[expose] public section

namespace Counting

open MvPolynomial

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}
  {L : Label n (numParams a a' z)}

variable (a a' z ω) in
/-- **The transversal point** `(k_0 + ∑_{e ∈ I} α_e, 1_I)` of a transversal `I`. -/
noncomputable def transPoint (L : Label n (numParams a a' z)) (s : Finset (LowerPos n)) :
    (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ) :=
  (baseExp a a' z ω L + ∑ e ∈ s, L.row e, indicator s)

/-- A set of `m` positions is the image of an injective row map. -/
theorem exists_rows_of_card {s : Finset (LowerPos n)}
    (h : s.card = Fintype.card (AllowedPos z)) :
    ∃ r : AllowedPos z → LowerPos n, Function.Injective r ∧ Finset.univ.image r = s := by
  classical
  let e : AllowedPos z ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe, h])
  refine ⟨fun f => (e f).1, fun f g hfg => e.injective (Subtype.ext hfg), ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    exact (e f).2
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, by simp⟩

variable (hL : L.IsLabel z)
include hL

/-- A transversal has one position in each of the `m` classes. -/
theorem card_transversal {s : Finset (LowerPos n)} (hT : IsTransversal L s) :
    s.card = Fintype.card (AllowedPos z) := by
  rw [← hL.card_anchor, ← Fintype.card_coe s]
  refine Fintype.card_of_bijective
    (f := fun e : s => (⟨L.anchor e, hL.anchor_anchor e⟩ : L.Anchor)) ⟨?_, ?_⟩
  · intro e e' h
    have h' : L.anchor e.1 = L.anchor e'.1 := congrArg Subtype.val h
    obtain ⟨x, -, hx⟩ := hT (L.anchor e) (hL.anchor_anchor e)
    exact Subtype.ext ((hx e ⟨e.2, rfl⟩).trans (hx e' ⟨e'.2, h'.symm⟩).symm)
  · rintro ⟨j, hj⟩
    obtain ⟨x, ⟨hx, hxj⟩, -⟩ := hT j hj
    exact ⟨⟨x, hx⟩, Subtype.ext hxj⟩

/-- The anchors form a transversal. -/
theorem isTransversal_anchors : IsTransversal L (Finset.univ.image (anchorRows z L)) := by
  intro j hj
  obtain ⟨f, hf⟩ := exists_anchorRows hL.card_anchor hj
  refine ⟨j, ⟨Finset.mem_image.2 ⟨f, Finset.mem_univ _, hf⟩, hj⟩, ?_⟩
  rintro e ⟨he, hej⟩
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 he
  rw [← hej, anchor_anchorRows hL.card_anchor]

/-- The base point `(k_0, 1_J)` is the transversal point of the anchors. -/
theorem transPoint_anchors :
    transPoint a a' z ω L (Finset.univ.image (anchorRows z L)) =
      (baseExp a a' z ω L, indicator (Finset.univ.image (anchorRows z L))) := by
  rw [transPoint, Finset.sum_eq_zero fun e he => ?_, add_zero]
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 he
  exact hL.row_anchor _ (anchor_anchorRows hL.card_anchor g)

variable (hA : IsConsistent a a' z ω L) (hω : LinearIndependent ℚ ω)
include hA hω

/-- The identity of least monomials behind the formula for `det Ĝ_I`: for a matching `σ`, `Δ_r ≠ 0`
and `∑_f lowExp D_{r(σ f), f} + k_0 = lowExp Δ_r + m k_0`. -/
theorem lowest_rowMinor_eq {r : AllowedPos z → LowerPos n} {σ : Equiv.Perm (AllowedPos z)}
    (hσ : ∀ f, labelCol hL (r (σ f)) = f) :
    rowMinor a a' z r ≠ 0 ∧
      ∑ f, lowExp (L.values ω) (cramerNum a a' z L (r (σ f)) f) +
          lowExp (L.values ω) (anchorDet a a' z L) =
        lowExp (L.values ω) (rowMinor a a' z r) +
          Fintype.card (AllowedPos z) • lowExp (L.values ω) (anchorDet a a' z L) := by
  have hW := Label.linearIndependent_values hL hω
  have hD := isLowest_det_rows hL hA hω hσ
  have hne : rowMinor a a' z r ≠ 0 := by
    intro h
    have := det_cramerNum_rows L r
    rw [h, zero_mul] at this
    exact mul_ne_zero hD.1.ne_zero hA.1 this
  refine ⟨hne, ?_⟩
  have h1 := (hD.1.mul (isLowest_lowExp hW hA.1)).1
  rw [det_cramerNum_rows] at h1
  exact h1.unique ((isLowest_lowExp hW hne).mul ((isLowest_lowExp hW hA.1).pow _)).1

/-- **The least term on a transversal**: `Δ_I` has a unique least term, with exponent
`k_0 + ∑_{e ∈ I} α_e`. -/
theorem isLowest_rowMinor {r : AllowedPos z → LowerPos n} (hr : Function.Injective r)
    (hT : IsTransversal L (Finset.univ.image r)) :
    IsLowest (L.values ω) (rowMinor a a' z r) (lowExp (L.values ω) (rowMinor a a' z r)) ∧
      expRow (lowExp (L.values ω) (rowMinor a a' z r)) =
        baseExp a a' z ω L + ∑ e ∈ Finset.univ.image r, L.row e := by
  obtain ⟨σ, hσ⟩ := exists_match hL hT
  obtain ⟨hne, heq⟩ := lowest_rowMinor_eq hL hA hω hσ
  refine ⟨isLowest_lowExp (Label.linearIndependent_values hL hω) hne, ?_⟩
  have h1 := congrArg expRow heq
  rw [expRow_add, expRow_add, expRow_nsmul, expRow_sum] at h1
  have h2 : ∀ f, expRow (lowExp (L.values ω) (cramerNum a a' z L (r (σ f)) f)) =
      expRow (lowExp (L.values ω) (anchorDet a a' z L)) + L.row (r (σ f)) := fun f => by
    have := lowExp_sub_eq_row hL hA hω (r (σ f))
    rw [hσ f] at this
    rw [← this]
    funext i
    simp only [expRow, Pi.add_apply]
    ring
  rw [Finset.sum_congr rfl fun f _ => h2 f, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Equiv.sum_comp σ (fun f => L.row (r f))] at h1
  rw [baseExp, eq_sub_of_add_eq h1.symm, Finset.sum_image fun x _ y _ h => hr h]
  abel

/-- **The value at a transversal point is the base value** `k_0 W − 1_J ω`. -/
theorem pointVal_rowMinor_eq {r : AllowedPos z → LowerPos n} (hr : Function.Injective r)
    (hT : IsTransversal L (Finset.univ.image r)) :
    pointVal (L.values ω) ω
        (expRow (lowExp (L.values ω) (rowMinor a a' z r)), indicator (Finset.univ.image r)) =
      pointVal (L.values ω) ω
        (baseExp a a' z ω L, indicator (Finset.univ.image (anchorRows z L))) := by
  obtain ⟨σ, hσ⟩ := exists_match hL hT
  obtain ⟨hne, heq⟩ := lowest_rowMinor_eq hL hA hω hσ
  have hv := congrArg (expVal (L.values ω)) heq
  rw [expVal_add, expVal_add, expVal_nsmul, (isLowest_det_rows hL hA hω hσ).2,
    expVal_lowExp _ hne, expVal_lowExp _ hA.1] at hv
  rw [pointVal_rows _ _ hr, pointVal_base hL hA, expVal_lowExp _ hne, ← sub_eq_zero]
  have e : polyVec (L.values ω) (rowMinor a a' z r) - ∑ f, ω (r f) -
      (polyVec (L.values ω) (anchorDet a a' z L) - ∑ f, ω (anchorRows z L f)) =
      (polyVec (L.values ω) (rowMinor a a' z r) +
        Fintype.card (AllowedPos z) • polyVec (L.values ω) (anchorDet a a' z L)) -
      (rowBound ω L r + polyVec (L.values ω) (anchorDet a a' z L)) := by
    rw [rowBound]
    abel
  rw [e, hv, sub_self]

/-- **Transversal points are generating points of `𝓟`, at the base value.** -/
theorem transPoint_mem {s : Finset (LowerPos n)} (hT : IsTransversal L s) :
    transPoint a a' z ω L s ∈ minorPoints a a' z ∧
      pointVal (L.values ω) ω (transPoint a a' z ω L s) =
        pointVal (L.values ω) ω
          (baseExp a a' z ω L, indicator (Finset.univ.image (anchorRows z L))) := by
  obtain ⟨r, hr, rfl⟩ := exists_rows_of_card (card_transversal hL hT)
  obtain ⟨hlow, hexp⟩ := isLowest_rowMinor hL hA hω hr hT
  have hp : transPoint a a' z ω L (Finset.univ.image r) =
      (expRow (lowExp (L.values ω) (rowMinor a a' z r)), indicator (Finset.univ.image r)) := by
    rw [transPoint, hexp]
  rw [hp]
  exact ⟨mem_minorPoints_of a a' z hr hlow.1, pointVal_rowMinor_eq hL hA hω hr hT⟩

/-- **The least value on the generating points.** Every generating point has value at least
`k_0 W − 1_J ω`, with equality exactly at the transversal points. -/
theorem pointVal_minorPoints {p : (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)}
    (hp : p ∈ minorPoints a a' z) :
    toLex (pointVal (L.values ω) ω
        (baseExp a a' z ω L, indicator (Finset.univ.image (anchorRows z L)))) ≤
      toLex (pointVal (L.values ω) ω p) ∧
    (pointVal (L.values ω) ω p = pointVal (L.values ω) ω
        (baseExp a a' z ω L, indicator (Finset.univ.image (anchorRows z L))) ↔
      ∃ s, IsTransversal L s ∧ p = transPoint a a' z ω L s) := by
  obtain ⟨r, hr, k, hk, rfl⟩ := (mem_minorPoints a a' z).1 hp
  refine ⟨pointVal_base_le hL hA hω hr hk, ⟨fun heq => ?_, ?_⟩⟩
  · by_cases hT : IsTransversal L (Finset.univ.image r)
    · obtain ⟨hlow, hexp⟩ := isLowest_rowMinor hL hA hω hr hT
      by_cases hkl : k = lowExp (L.values ω) (rowMinor a a' z r)
      · exact ⟨_, hT, by rw [transPoint, ← hexp, hkl]⟩
      · exfalso
        have hlt := hlow.2 k hk hkl
        have e1 := pointVal_rowMinor_eq hL hA hω hr hT
        rw [pointVal_rows _ _ hr] at e1 heq
        rw [← heq] at e1
        exact hlt.ne (by rw [sub_left_inj.1 e1])
    · exact absurd heq (pointVal_base_lt hL hA hω hr hT hk).ne'
  · rintro ⟨s, hT, hps⟩
    rw [hps]
    exact (transPoint_mem hL hA hω hT).2

end Counting
