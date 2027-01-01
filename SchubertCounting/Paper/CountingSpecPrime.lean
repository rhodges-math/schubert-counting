module

public import SchubertCounting.Paper.CountingSpecPrimeCriteria
public import SchubertCounting.Paper.CountingSpecConstantOutput

/-! # Consistency does not depend on the ground field

Lemma 5.22. By Proposition 5.5 it suffices to compare `ℚ` with `𝔽_l` for every prime `l`. Both
are read off the same path `𝐝(τ)`: consistency over `𝔽_l` is `𝐝(τ) = ω^δ` for all large `τ`
((5.23)), and consistency over `ℚ` is `𝐝(0) = ω^δ` ((5.24)). Lemma 5.9 applied to
`g = Ψ_𝒜(q,t)` over `ℚ(q,t)` makes `𝐝` constant on `[0, ∞)`.

* `prime_criteria_rational`: **(5.24)**.
* `rat_iff_zmod`: a label is consistent over `ℚ` exactly when it is over `𝔽_l`.
* `prime_label`: **Lemma 5.22**.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Matrix Finset Filter GaussSeries BruhatIntervals.TypeA Incidence Set
open scoped Kronecker

noncomputable section

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "a₁" => Fin.revPerm * u
local notation "a₂" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Lbl" => Label n (numParams a₁ a₂ ζ)

/-- At `τ = 0`, `ν_0` is the real Gauss valuation `ν^δ` trivial on `ℚ` with
`ν^δ(q, t) = φ_δ(Val_ω(L), ω_𝒜)`. -/
private theorem specGauss_zero (l : ℕ) [Fact l.Prime] (δ : ℝ) (ω : LowerPos n → Fin b → ℚ)
    (L : Lbl) :
    specGauss (ordl l) (Sum.elim (realPriority δ b ∘ L.values ω)
        (realPriority δ b ∘ ω ∘ anchorRows ζ L)) 0 =
      trivialGauss (K := ℚ) (realPriority δ b ∘ Sum.elim (L.values ω) (ω ∘ anchorRows ζ L)) := by
  unfold specGauss trivialGauss
  have hv : scaledValuation (ordl l) 0 = zeroConstantValuation := by
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · rw [scaledValuation_apply _ le_rfl hx, zero_mul, zeroConstantValuation_of_ne hx]
      rfl
  have hc : Sum.elim (realPriority δ b ∘ L.values ω) (realPriority δ b ∘ ω ∘ anchorRows ζ L) =
      realPriority δ b ∘ Sum.elim (L.values ω) (ω ∘ anchorRows ζ L) := by
    funext x
    cases x <;> rfl
  rw [hv, hc]

/-- **(5.24).** If `Inc_𝒜(q)` is invertible over `ℚ(q)`, there is `ε > 0` such that for every
transcendental `δ ∈ (0, ε)`, `ω^δ` is strictly Monge and `L` is consistent over `ℚ` if and only
if `𝐝(0) = ω^δ`. -/
theorem prime_criteria_rational (l : ℕ) [Fact l.Prime] (ω : LowerPos n → Fin b → ℚ)
    (hm : IsStrictMonge ω) (L : Lbl)
    (hdet : ((incFrac ℚ a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Transcendental ℚ δ →
      IsStrictMongeValue (realPriority δ b ∘ ω) ∧
      (IsConsistentOver u v w ℚ ω L ↔
        ∀ p, primeMin u v w l δ ω L 0 p = ↑(realPriority δ b (ω p))) := by
  classical
  let c := Sum.elim (L.values ω) (ω ∘ anchorRows ζ L)
  let g := psiAnchor ℚ a₁ a₂ ζ L
  let R := (Finset.univ.image g).filter (· ≠ 0)
  let F := Finset.univ.image (fun xy : LowerPos n × LowerPos n => ω xy.1 + ω xy.2) ∪
    Finset.univ.image ω
  obtain ⟨ε, hε, hcor⟩ := gauss_specialization c F R fun f hf => (Finset.mem_filter.mp hf).2
  refine ⟨ε, hε, fun δ h0 hδ ht => ?_⟩
  obtain ⟨hord, hval⟩ := hcor δ h0 hδ ht
  have hsum (x y : LowerPos n) : ω x + ω y ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩)
  refine ⟨fun i k j l' hjl hli hik => ?_, ?_⟩
  · have h := hord _ (hsum _ _) _ (hsum _ _) (hm i j k l' hjl hli hik)
    simpa only [Function.comp_apply, map_add] using h
  rw [isConsistentOver_iff_anchorValuation, and_iff_right hdet]
  refine forall_congr' fun p => ?_
  rw [← prime_valuation_path u v w l δ ω L 0 p, specGauss_zero]
  change lexGauss c (g p) = _ ↔ trivialGauss _ (g p) = _
  by_cases hz : g p = 0
  · rw [hz, AddValuation.map_zero, AddValuation.map_zero]
    exact iff_of_false WithTop.top_ne_coe WithTop.top_ne_coe
  · rw [hval (g p) (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩, hz⟩),
      ← coe_val0 (lexGauss c) hz]
    constructor
    · intro h
      rw [WithTop.coe_injective h]
      rfl
    · intro h
      have he := realPriority_injective ht b (WithTop.coe_injective h)
      rw [← he]
      rfl

/-- The Gauss value of a Deodhar parameter `q_i ∈ ℚ(q,t)`. -/
private theorem specGauss_qVar (ord : AddValuation ℚ (WithTop ℝ))
    (γ : ScalarGraphVar a₁ a₂ ζ → ℝ) (τ : ℝ) (i : Fin (numParams a₁ a₂ ζ)) :
    specGauss ord γ τ (qVar ℚ (a := a₁) (a' := a₂) (z := ζ) i) = ↑(γ (Sum.inl i)) := by
  rw [specGauss, qVar, weightedGaussFrac_algebraMap, ← weightedGaussVal_apply,
    weightedGaussVal_X]

/-- **Lemma 5.22 for `ℚ` and `𝔽_l`.** A label is consistent over `ℚ` if and only if it is
consistent over `𝔽_l`. -/
theorem rat_iff_zmod
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE ζ a₁)
    (ha' : (permutationCoxeterSystem n).BruhatLE ζ a₂)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    (L : Lbl) (hL : L.IsLabel ζ) (l : ℕ) [Fact l.Prime] :
    IsConsistentOver u v w ℚ ω L ↔ IsConsistentOver u v w (ZMod l) ω L := by
  classical
  let D := ((formalMatZ a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det
  have hdetK (K : Type) [Field K] :
      ((incFrac K a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det = intFrac K _ D :=
    ((intFrac K _).map_det _).symm
  by_cases hdet : ((incFrac ℚ a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det = 0
  · have hD : D = 0 := by
      rw [hdetK] at hdet
      refine MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
      rw [map_zero]
      exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp hdet
    have hdet' : ((incFrac (ZMod l) a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det = 0 := by
      rw [hdetK, hD, map_zero]
    exact iff_of_false (fun h => ((isConsistentOver_iff_min ℚ u v w ω L).mp h).1 hdet)
      (fun h => ((isConsistentOver_iff_min (ZMod l) u v w ω L).mp h).1 hdet')
  obtain ⟨ε₁, hε₁, h526⟩ := prime_criteria_finite u v w ha ha' l ω L hdet
  obtain ⟨ε₂, hε₂, h528⟩ := prime_criteria_rational u v w l ω hm L hdet
  obtain ⟨δ, h0, hδ, ht⟩ := exists_transcendental_real_lt (lt_min hε₁ hε₂)
  rw [h526 δ h0 (hδ.trans_le (min_le_left _ _)) ht]
  obtain ⟨hmδ, h2⟩ := h528 δ h0 (hδ.trans_le (min_le_right _ _)) ht
  rw [h2]
  let f := realPriority δ b
  have hind : LinearIndependent ℚ (f ∘ ω) :=
    hω.map' f (LinearMap.ker_eq_bot.mpr (realPriority_injective ht b))
  let γ := Sum.elim (f ∘ L.values ω) (f ∘ ω ∘ anchorRows ζ L)
  let ν (τ : ℝ) := specGauss (ordl l) γ τ
  obtain ⟨S, g, hg, hgpsi, hgA⟩ := exists_chart_psiAnchor ℚ L hdet
  have hpath (τ : ℝ) (e : LowerPos n) : ν τ (g e.row e.col) = primeMin u v w l δ ω L τ e := by
    rw [hgpsi]
    exact prime_valuation_path u v w l δ ω L τ e
  have key : (∃ τ₀, 0 ≤ τ₀ ∧ ∀ p, primeMin u v w l δ ω L τ₀ p = ↑(f (ω p))) →
      ∀ τ ≥ 0, ∀ p, primeMin u v w l δ ω L τ p = ↑(f (ω p)) := by
    rintro ⟨τ₀, hτ₀0, hτ₀⟩ τ hτ p
    have hg0 (e : LowerPos n) : g e.row e.col ≠ 0 := by
      intro h
      have he := hpath τ₀ e
      rw [h, AddValuation.map_zero, hτ₀ e] at he
      exact WithTop.top_ne_coe he
    have hpw : PiecewiseAffineFamilyOn (Ici 0)
        fun τ (e : LowerPos n) => val0 (ν τ) (g e.row e.col) :=
      piecewiseAffineFamilyOn_of_forall ordConnected_Ici fun e =>
        coefficient_affine (ordl l) γ (hg0 e)
    have hc := constant_output hbal ha ha' L hL ω hind hmδ _ _ S g hg hg0 ordConnected_Ici ν
      (fun τ _ i => specGauss_qVar u v w (ordl l) γ τ _)
      (fun τ _ j => specGauss_qVar u v w (ordl l) γ τ _)
      (fun τ _ j => by rw [hgA]; exact weightedGaussFrac_anchorVar _ _ _ j) hpw
      (Set.mem_Ici.mpr hτ₀0) (funext fun e => by
        change val0 (ν τ₀) (g e.row e.col) = f (ω e)
        rw [val0, hpath τ₀ e, hτ₀ e]
        rfl) τ hτ
    rw [← hpath τ p, ← coe_val0 _ (hg0 p)]
    exact congrArg _ (congrFun hc p)
  constructor
  · intro h
    exact ⟨0, fun τ hτ => key ⟨0, le_rfl, h⟩ τ hτ⟩
  · rintro ⟨τ₀, hτ₀⟩
    exact key ⟨max τ₀ 0, le_max_right _ _, hτ₀ _ (le_max_left _ _)⟩ 0 le_rfl

private theorem iff_rat
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE ζ a₁)
    (ha' : (permutationCoxeterSystem n).BruhatLE ζ a₂)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    (L : Lbl) (hL : L.IsLabel ζ) (K : Type*) [Field K] :
    IsConsistentOver u v w K ω L ↔ IsConsistentOver u v w ℚ ω L := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    have : CharP K (ringChar K) := ringChar.charP K
    let _ := ZMod.algebra K (ringChar K)
    exact (isConsistentOver_congr_field (ZMod (ringChar K)) u v w K ω L).symm.trans
      (rat_iff_zmod u v w hbal ha ha' ω hω hm L hL (ringChar K)).symm
  · have : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact (isConsistentOver_congr_field ℚ u v w K ω L).symm

/-- **Lemma 5.22.** For a fixed strictly Monge basis `ω` of `ℚ^N`, the set of consistent labels
is independent of the ground field: a label is consistent over a field `K` if and only if it is
consistent over a field `F`. -/
theorem prime_label
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE ζ a₁)
    (ha' : (permutationCoxeterSystem n).BruhatLE ζ a₂)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    (L : Lbl) (hL : L.IsLabel ζ) (K F : Type*) [Field K] [Field F] :
    IsConsistentOver u v w K ω L ↔ IsConsistentOver u v w F ω L :=
  (iff_rat u v w hbal ha ha' ω hω hm L hL K).trans
    (iff_rat u v w hbal ha ha' ω hω hm L hL F).symm

end

end Counting.Spec
