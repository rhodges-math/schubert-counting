module

public import SchubertCounting.Paper.CountingSpecAnchorProduct

/-! # Anchor specialization

Lemma 5.15. `𝕀` is a domain with fraction field `K_gen`, `c ↦ c̄` a homomorphism to a field
`K_sp`, `ord` a valuation on `K_gen` with `ord(c) = 0` if `c̄ ≠ 0` and `ord(c) > 0` if
`c̄ = 0`. `P` is an `N × M` array of `r × r` blocks over `𝕀[q]` with `P̄ = Inc(q) ⊗ Id_r` and
`P_𝒜` invertible over `K_gen(q)`; `ν_τ` is the Gauss valuation on `K_gen(q)` with
`ν_τ(c) = τ ord(c)` and `ν_τ(q) = Val_{ω^δ}(L)`, and `d_p(τ)` is the minimum (5.16)
(`anchorSpecMin`).

* `anchor_specialized_min`: **(5.21)**.
* `anchor_real_min`: **(5.19)**, consistency over `K_sp` through the real valuation `ν^δ`.
* `anchor_specialization`: **Lemma 5.15**.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Matrix Finset Filter GaussSeries BruhatIntervals.TypeA
open scoped Kronecker

noncomputable section

variable {𝕀 : Type*} [CommRing 𝕀] {K : Type*} [Field K] [Algebra 𝕀 K] [IsFractionRing 𝕀 K]
  {Ksp : Type*} [Field Ksp] {φ : 𝕀 →+* Ksp}

section Limit

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {r : ℕ}

local notation "σ" => Fin (numParams a a' z)

private theorem block_inf (hr : 0 < r) (v : WithTop ℝ) (x : Fin r × Fin r → WithTop ℝ)
    (hx : ∀ ij, x ij = if ij.1 = ij.2 then v else ⊤) : univ.inf x = v := by
  apply le_antisymm
  · refine (Finset.inf_le (mem_univ (⟨0, hr⟩, ⟨0, hr⟩))).trans_eq ?_
    rw [hx]
    simp
  · refine Finset.le_inf fun ij _ => ?_
    rw [hx]
    split_ifs <;> simp

/-- **(5.21).** If `Inc_𝒜(q)` is invertible over `K_sp(q)`, then
`d_p(τ) → min_a {ν^δ(Inc^(q)_{p,a}) + c_a}` as `τ → +∞`, where `ν^δ` is the Gauss valuation on
`K_sp(q)` trivial on `K_sp` with `ν^δ(q) = γ`. -/
theorem anchor_specialized_min (ord : AddValuation K (WithTop ℝ)) (hord : OrdSeparates φ ord)
    (γ : σ → ℝ) (hr : 0 < r) (L : Label n (numParams a a' z))
    (P : Matrix (LowerPos n × Fin r) (AllowedPos z × Fin r) (MvPolynomial σ 𝕀))
    (hP : P.map (MvPolynomial.map φ) = incPoly Ksp a a' z ⊗ₖ 1)
    (hPA : (blockRows (P.map (genFrac K σ)) (anchorRows z L)).det ≠ 0)
    (hInc : ((incPoly Ksp a a' z).submatrix (anchorRows z L) id).det ≠ 0)
    (c : AllowedPos z → ℝ) (p : LowerPos n) :
    LimitsTo (fun τ => anchorSpecMin K ord γ P (anchorRows z L) c τ p)
      (univ.inf fun j => trivialGauss γ (hatInc Ksp a a' z L p j) + ↑(c j)) := by
  obtain ⟨Qs, hQ, hsp⟩ := specialized_anchor_product (K := K) L P hP hPA hInc
  have hfun : (fun τ => anchorSpecMin K ord γ P (anchorRows z L) c τ p) = fun τ =>
      univ.inf fun j => (univ.inf fun ij : Fin r × Fin r =>
        specGauss ord γ τ (Qs (p, ij.1) (j, ij.2))) + ↑(c j) := by
    funext τ
    simp only [anchorSpecMin, blockAnchorMin, hQ]
  rw [hfun]
  refine LimitsTo.inf _ fun j _ => ?_
  have hblock : (univ.inf fun ij : Fin r × Fin r =>
      trivialGauss γ (specMap K φ σ (Qs (p, ij.1) (j, ij.2)))) =
        trivialGauss γ (hatInc Ksp a a' z L p j) := by
    refine block_inf hr _ _ fun ij => ?_
    have he : specMap K φ σ (Qs (p, ij.1) (j, ij.2)) =
        hatInc Ksp a a' z L p j * (1 : Matrix (Fin r) (Fin r) _) ij.1 ij.2 :=
      congrFun (congrFun hsp (p, ij.1)) (j, ij.2)
    rw [he, Matrix.one_apply]
    split_ifs <;> simp
  rw [← hblock]
  exact (LimitsTo.inf _ fun ij _ => limitsTo_specGauss hord γ _).add_const (c j)

end Limit

section Transfer

variable {ι : Type*} {b : ℕ}

private theorem inf_eq_coe_iff {α : Type*} [LinearOrder α] (s : Finset ι)
    (x : ι → WithTop α) (t : α) :
    s.inf x = ↑t ↔ (∃ j ∈ s, x j = ↑t) ∧ ∀ j ∈ s, (t : WithTop α) ≤ x j := by
  constructor
  · intro h
    have hs : s.Nonempty := by
      by_contra hs
      rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.inf_empty] at h
      exact WithTop.top_ne_coe h
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf s hs x
    exact ⟨⟨j, hj, he ▸ h⟩, fun j hj => h ▸ Finset.inf_le hj⟩
  · rintro ⟨⟨j, hj, he⟩, h⟩
    exact le_antisymm (he ▸ Finset.inf_le hj) (Finset.le_inf h)

/-- A minimum of lexicographic values equals a target exactly when the minimum of their real
images does, if `φ_δ` is injective and preserves the comparisons. -/
theorem inf_transfer (s : Finset ι) (f : (Fin b → ℚ) → ℝ) (F : Finset (Fin b → ℚ))
    (hf : ∀ v ∈ F, ∀ w ∈ F, toLex v < toLex w → f v < f w) (hinj : Function.Injective f)
    (x : ι → WithTop (Lex (Fin b → ℚ))) (y : ι → WithTop ℝ)
    (hxy : ∀ j ∈ s, (x j = ⊤ ∧ y j = ⊤) ∨ ∃ v ∈ F, x j = ↑(toLex v) ∧ y j = ↑(f v))
    (t : Fin b → ℚ) (ht : t ∈ F) :
    s.inf x = ↑(toLex t) ↔ s.inf y = ↑(f t) := by
  have hle (v : Fin b → ℚ) (hv : v ∈ F) : toLex t ≤ toLex v ↔ f t ≤ f v := by
    constructor
    · intro h
      rcases h.lt_or_eq with h | h
      · exact (hf t ht v hv h).le
      · rw [toLex_inj.mp h]
    · intro h
      by_contra h'
      exact absurd h (not_le.mpr (hf v hv t ht (lt_of_not_ge h')))
  rw [inf_eq_coe_iff, inf_eq_coe_iff]
  refine and_congr (exists_congr fun j => ?_) (forall_congr' fun j => ?_)
  · constructor
    · rintro ⟨hj, he⟩
      refine ⟨hj, ?_⟩
      rcases hxy j hj with ⟨hx, -⟩ | ⟨v, -, hx, hy⟩
      · exact absurd (hx.symm.trans he) WithTop.top_ne_coe
      · rw [hy, toLex_inj.mp (WithTop.coe_injective (hx.symm.trans he))]
    · rintro ⟨hj, he⟩
      refine ⟨hj, ?_⟩
      rcases hxy j hj with ⟨-, hy⟩ | ⟨v, -, hx, hy⟩
      · exact absurd (hy.symm.trans he) WithTop.top_ne_coe
      · rw [hx, hinj (WithTop.coe_injective (hy.symm.trans he))]
  · refine forall_congr' fun hj => ?_
    rcases hxy j hj with ⟨hx, hy⟩ | ⟨v, hv, hx, hy⟩
    · simp [hx, hy]
    · rw [hx, hy, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact hle v hv

end Transfer


section Main

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "a₁" => Fin.revPerm * u
local notation "a₂" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Lbl" => Label n (numParams a₁ a₂ ζ)

omit [IsFractionRing 𝕀 K] in
private theorem incFrac_det_ne_zero_iff (A : AllowedPos ζ → LowerPos n) :
    ((incFrac Ksp a₁ a₂ ζ).submatrix A id).det ≠ 0 ↔
      ((incPoly Ksp a₁ a₂ ζ).submatrix A id).det ≠ 0 := by
  have h : (incFrac Ksp a₁ a₂ ζ).submatrix A id =
      (algebraMap _ (FractionRing (MvPolynomial (Fin (numParams a₁ a₂ ζ)) Ksp))).mapMatrix
        ((incPoly Ksp a₁ a₂ ζ).submatrix A id) := by
    ext
    rfl
  rw [h, ← RingHom.map_det, ne_eq, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]

omit [IsFractionRing 𝕀 K] in
/-- **(5.19).** There is `ε > 0` such that for every transcendental `δ ∈ (0, ε)`, if `Inc_𝒜(q)`
is invertible over `K_sp(q)`, then `L` is consistent over `K_sp` if and only if
`min_a {ν^δ(Inc^(q)_{p,a}) + ω_a^δ} = ω_p^δ` for every `p`, where `ν^δ` is the Gauss valuation on
`K_sp(q)` trivial on `K_sp` with `ν^δ(q) = Val_{ω^δ}(L)`. -/
theorem anchor_real_min (L : Lbl) (ω : LowerPos n → Fin b → ℚ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Transcendental ℚ δ →
      ((incFrac Ksp a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det ≠ 0 →
      (IsConsistentOver u v w Ksp ω L ↔ ∀ p, (univ.inf fun j =>
        trivialGauss (realPriority δ b ∘ L.values ω) (hatInc Ksp a₁ a₂ ζ L p j) +
          ↑(realPriority δ b (ω (anchorRows ζ L j)))) = ↑(realPriority δ b (ω p))) := by
  classical
  let h := hatInc Ksp a₁ a₂ ζ L
  let c := L.values ω
  let ℓ (pj : LowerPos n × AllowedPos ζ) : Fin b → ℚ := ofLex (val0 (lexGauss c) (h pj.1 pj.2))
  let R := (univ.image fun pj : LowerPos n × AllowedPos ζ => h pj.1 pj.2).filter (· ≠ 0)
  let F := (univ.image fun pj : LowerPos n × AllowedPos ζ => ℓ pj + ω (anchorRows ζ L pj.2)) ∪
    univ.image ω
  obtain ⟨ε, hε, hcor⟩ := gauss_specialization c F R fun f hf => (mem_filter.mp hf).2
  refine ⟨ε, hε, fun δ h0 hδ ht hdet => ?_⟩
  obtain ⟨hord, hval⟩ := hcor δ h0 hδ ht
  rw [isConsistentOver_iff_min, and_iff_right hdet]
  refine forall_congr' fun p => inf_transfer univ (realPriority δ b) F hord
    (realPriority_injective ht b) _ _ (fun j _ => ?_) (ω p)
    (mem_union_right _ (Finset.mem_image.mpr ⟨p, mem_univ _, rfl⟩))
  by_cases hz : h p j = 0
  · left
    change lexGauss c (h p j) + _ = ⊤ ∧ trivialGauss _ (h p j) + _ = ⊤
    simp [hz]
  · right
    refine ⟨ℓ (p, j) + ω (anchorRows ζ L j),
      mem_union_left _ (Finset.mem_image.mpr ⟨(p, j), mem_univ _, rfl⟩), ?_, ?_⟩
    · change lexGauss c (h p j) + _ = _
      rw [← coe_val0 _ hz, ← WithTop.coe_add]
      rfl
    · change trivialGauss _ (h p j) + _ = _
      rw [hval (h p j) (mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p, j), mem_univ _, rfl⟩, hz⟩),
        ← WithTop.coe_add, map_add]

/-- **Lemma 5.15.** Let `P` be an `N × M` array of `r × r` blocks over `𝕀[q]`, `r ≥ 1`, with
`P̄ = Inc(q) ⊗ Id_r` and `P_𝒜` invertible over `K_gen(q)`. There is `ε > 0` such that for every
transcendental `δ ∈ (0, ε)` the following are equivalent: (i) for all sufficiently large `τ`,
`d_p(τ) = ω_p^δ` for every lower triangular position `p`; (ii) `L` is consistent over `K_sp`. -/
theorem anchor_specialization
    (ha : (permutationCoxeterSystem n).BruhatLE ζ a₁)
    (ha' : (permutationCoxeterSystem n).BruhatLE ζ a₂)
    (L : Lbl) (ω : LowerPos n → Fin b → ℚ) (ord : AddValuation K (WithTop ℝ))
    (hord : OrdSeparates φ ord) {r : ℕ} (hr : 0 < r)
    (P : Matrix (LowerPos n × Fin r) (AllowedPos ζ × Fin r)
      (MvPolynomial (Fin (numParams a₁ a₂ ζ)) 𝕀))
    (hP : P.map (MvPolynomial.map φ) =
      (formalMatZ a₁ a₂ ζ).map (MvPolynomial.map (Int.castRingHom Ksp)) ⊗ₖ 1)
    (hPA : (blockRows (P.map (genFrac K _)) (anchorRows ζ L)).det ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Transcendental ℚ δ →
      ((∃ τ₀ : ℝ, ∀ τ ≥ τ₀, ∀ p : LowerPos n,
          anchorSpecMin K ord (realPriority δ b ∘ L.values ω) P (anchorRows ζ L)
            (realPriority δ b ∘ ω ∘ anchorRows ζ L) τ p = ↑(realPriority δ b (ω p))) ↔
        IsConsistentOver u v w Ksp ω L) := by
  obtain ⟨ε, hε, hreal⟩ := anchor_real_min (Ksp := Ksp) u v w L ω
  refine ⟨ε, hε, fun δ h0 hδ ht => ?_⟩
  let γ := realPriority δ b ∘ L.values ω
  let c := realPriority δ b ∘ ω ∘ anchorRows ζ L
  constructor
  · intro hi
    have hInc := anchor_invertible_of_eventual ha ha' ord hord γ (anchorRows ζ L) hr P hP hPA c
      (realPriority δ b ∘ ω) hi
    rw [hreal δ h0 hδ ht ((incFrac_det_ne_zero_iff u v w _).mpr hInc)]
    intro p
    obtain ⟨τ₀, hτ₀⟩ := hi
    exact (anchor_specialized_min ord hord γ hr L P hP hPA hInc c p).eq_of_eventually
      (eventually_atTop.mpr ⟨τ₀, fun τ hτ => hτ₀ τ hτ p⟩)
  · intro hcons
    have hdet := ((isConsistentOver_iff_min Ksp u v w ω L).mp hcons).1
    have hInc := (incFrac_det_ne_zero_iff u v w _).mp hdet
    have h522 := (hreal δ h0 hδ ht hdet).mp hcons
    have hev (p : LowerPos n) : ∀ᶠ τ in atTop,
        anchorSpecMin K ord γ P (anchorRows ζ L) c τ p = ↑(realPriority δ b (ω p)) := by
      have hl : LimitsTo (fun τ => anchorSpecMin K ord γ P (anchorRows ζ L) c τ p)
          (univ.inf fun j => trivialGauss (realPriority δ b ∘ L.values ω)
            (hatInc Ksp a₁ a₂ ζ L p j) + ↑(realPriority δ b (ω (anchorRows ζ L j)))) :=
        anchor_specialized_min ord hord γ hr L P hP hPA hInc c p
      rw [h522 p] at hl
      exact hl.eventually_eq
    obtain ⟨τ₀, hτ₀⟩ := eventually_atTop.mp (eventually_all.mpr hev)
    exact ⟨τ₀, fun τ hτ p => hτ₀ τ hτ p⟩

end Main

end

end Counting.Spec
