module

public import SchubertCounting.Paper.CountingVectorValuationClear

/-!
# From integer orders to vector valuations (Corollary 6.13)

Let `W_i ∈ ℚ^N` be the prescribed valuations of the `q_i`, with `DW_i ∈ [-R, R]^N`, put
`B = sh²`, `T = 2BR`, `β = 2T + 1`, and apply Theorem 6.12 with the integer exponents
`a_i = λ(W_i)`. For a full pencil, the returned order of `u L(π^a Z)⁻¹ v` is
`λ(ν_min(u L(qZ)⁻¹ v))`, and this valuation `γ` satisfies `Dγ ∈ [-T, T]^N`, so it is recovered
from the order by `unpack`. An order of `+∞` identifies a zero block.

* `vectorValuation_order`: **Corollary 6.13**, the identity
  `ord_π(u L(π^a Z)⁻¹ v) = λ(ν_min(u L(qZ)⁻¹ v))` with the digit bound.
-/

@[expose] public section

namespace Counting.VectorValuation

open CentralMultivar GaussSeries Matrix MvPolynomial SkewFields OrderPrice

noncomputable section

section Values

variable {TF : Type*} [Field TF] {σ ι : Type*} [Fintype σ] [LinearOrder σ] [WellFoundedLT σ]
  {m : ι → σ} {N : ℕ}

/-- A nonzero small polynomial has a finite valuation with digits in `[-BR, BR]`. -/
theorem gaussValue_small {B : ℕ} {D R : ℤ} (hR : 0 ≤ R) {W : σ → Lex (Fin N → ℚ)}
    (hW : ∀ l, IntDigits D R (ofLex (W (m l)))) {p : MvPolynomial σ TF} (hp : Small m B p)
    (hp0 : p ≠ 0) :
    ∃ c : Lex (Fin N → ℚ), fractionGaussValue (gaussCosts W) (ofPoly p : Frac TF σ) = ↑c ∧
      IntDigits D (B * R) (ofLex c) := by
  have hne : p.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hp0 (AddMonoidAlgebra.ext h)
  obtain ⟨d, hd, hmin, -⟩ := exists_gauss_minimum p.coeff.support hne (gaussCosts W)
  exact ⟨_, fractionGaussValue_ofPoly _ p hd hmin, intDigits_gaussCosts hR hW hp hd⟩

/-- A cleared fraction with a nonzero numerator has the difference of the two valuations. -/
theorem gaussValue_of_clear {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : (σ →₀ ℕ) →+ Γ) {x : Frac TF σ} {p q : MvPolynomial σ TF} (cp cq : Γ)
    (h : ofPoly q * x = ofPoly p) (hp : fractionGaussValue w (ofPoly p : Frac TF σ) = ↑cp)
    (hq : fractionGaussValue w (ofPoly q : Frac TF σ) = ↑cq) :
    fractionGaussValue w x = ↑(cp - cq) := by
  have hmul := (fractionGaussValue w).map_mul (ofPoly q) x
  rw [h, hp, hq] at hmul
  cases hx : fractionGaussValue w x using WithTop.recTopCoe with
  | top => rw [hx, WithTop.add_top] at hmul; exact absurd hmul WithTop.coe_ne_top
  | coe y =>
    rw [hx, ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul
    rw [WithTop.coe_eq_coe, hmul]
    abel

end Values

/-- Strictly increasing additive maps commute with finite minima. -/
theorem inf_map_of_strictMono {Γ Γ' T : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [AddCommGroup Γ'] [LinearOrder Γ']
    (φ : Γ →+ Γ') (s : Finset T) (f : T → WithTop Γ)
    (hφ : ∀ t ∈ s, ∀ t' ∈ s, ∀ x y : Γ, f t = ↑x → f t' = ↑y → x < y → φ x < φ y) :
    s.inf (fun t => WithTop.map φ (f t)) = WithTop.map φ (s.inf f) := by
  classical
  refine finset_inf_map_of_strictMonoOn φ s f
    ((s.filter fun t => f t ≠ ⊤).image fun t => (f t).untopD 0) (fun t ht x hx => ?_) ?_
  · refine Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨ht, by rw [hx]; exact WithTop.coe_ne_top⟩,
      by rw [hx]; rfl⟩
  · intro x hx y hy hxy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ht, htop⟩ := Finset.mem_filter.1 ht
    obtain ⟨ht', htop'⟩ := Finset.mem_filter.1 ht'
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp htop
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp htop'
    rw [← ha, ← hb] at hxy ⊢
    exact hφ t ht t' ht' a b ha.symm hb.symm hxy

section Corollary

variable {k : Type} [Field k] {g r h : ℕ} {σ : Type} [Fintype σ] [LinearOrder σ]
  [WellFoundedLT σ] {m : Fin g ⊕ Fin r → σ} {s N : ℕ}

local notation "TF" => TensorGenField k (Fin g) (Fin r) h h
local notation "Ix" => ((Fin s × Fin h) × Fin h)
local notation "Ox" => ((Unit × Fin h) × Fin h)

/-- **Corollary 6.13.** Let `DW(q_{m(l)}) ∈ [-R, R]^N`, `B = sh²`, `β = 2T + 1` with `T = 2BR`,
and let the integer exponents be `a = λ ∘ W`. If `L(π^a Z)` and `L(qZ)` are full, then
`ord_π(u L(π^a Z)⁻¹ v) = λ(ν_min(u L(qZ)⁻¹ v))`, and a finite valuation `γ` on the right
satisfies `Dγ ∈ [-T, T]^N`. -/
theorem vectorValuation_order (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    {D R β : ℤ} (hD : 0 < D) (hR : 0 ≤ R) (hβ : β = 2 * (2 * (s * h * h : ℕ) * R) + 1)
    (W : σ → Lex (Fin N → ℚ)) (hW : ∀ l, IntDigits D R (ofLex (W (m l)))) (a : σ → ℤ)
    (ha : ∀ x, (a x : ℚ) = pack N D β (W x)) (A : (Matrix Ix Ix (Laur TF))ˣ)
    (hA : A.val = FixedJoin.scalarOrdinarySquare C (a ∘ m) h h)
    (Q : (Matrix Ix Ix (Frac TF σ))ˣ) (hQ : Q.val = qSquare k h m C) (u v : Fin s → k) :
    let order := Finset.univ.inf fun ij : Ox × Ox => ordL (FixedJoin.scalarTensorOutput
      (algebraMap k TF ∘ u) (algebraMap k TF ∘ v) (A⁻¹).val ij.1 ij.2)
    let ν := Finset.univ.inf fun ij : Ox × Ox =>
      fractionGaussValue (gaussCosts W) (qOutput k h u v (Q⁻¹).val ij.1 ij.2)
    order.map (Int.cast : ℤ → ℚ) = ν.map (pack N D β) ∧
      ∀ γ : Lex (Fin N → ℚ), ν = ↑γ → IntDigits D (2 * (s * h * h : ℕ) * R) (ofLex γ) := by
  intro order ν
  obtain ⟨hdet0, hclear⟩ := det_mul_qOutput C Q hQ u v
  have hcard : Fintype.card Ix = s * h * h := by simp
  have hΔ : Small m (s * h * h) (qSquarePoly k h m C).det :=
    hcard ▸ small_det _ (small_qSquarePoly k h m C)
  obtain ⟨cΔ, hcΔ, hdΔ⟩ := gaussValue_small hR hW hΔ hdet0
  let x := fun ij : Ox × Ox => qOutput k h u v (Q⁻¹).val ij.1 ij.2
  have hentry (ij : Ox × Ox) : WithTop.map (Int.castAddHom ℚ) (ordL (FixedJoin.scalarTensorOutput
      (algebraMap k TF ∘ u) (algebraMap k TF ∘ v) (A⁻¹).val ij.1 ij.2)) =
        WithTop.map (pack N D β) (fractionGaussValue (gaussCosts W) (x ij)) := by
    rw [ordL_scalarTensorOutput C a A hA Q hQ u v ij.1 ij.2]
    exact gaussValue_pack hD hR hβ W hW a ha _ _ hdet0 (hclear ij.1 ij.2)
      (small_qOutputPoly C u v ij.1 ij.2) hΔ
  have hval (ij : Ox × Ox) (γ : Lex (Fin N → ℚ))
      (hγ : fractionGaussValue (gaussCosts W) (x ij) = ↑γ) :
      ∃ c, γ = c - cΔ ∧ IntDigits D ((s * h * h : ℕ) * R) (ofLex c) := by
    by_cases hp : qOutputPoly k h m C u v ij.1 ij.2 = 0
    · have hx : x ij = 0 := by
        have h0 := hclear ij.1 ij.2
        rw [hp, map_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left
          ((map_ne_zero_iff _ ofPoly_injective).2 hdet0)
      rw [hx, AddValuation.map_zero] at hγ
      exact absurd hγ.symm WithTop.coe_ne_top
    · obtain ⟨c, hc, hdc⟩ := gaussValue_small hR hW (small_qOutputPoly C u v ij.1 ij.2) hp
      have hxv := gaussValue_of_clear _ c cΔ (hclear ij.1 ij.2) hc hcΔ
      rw [hγ, WithTop.coe_eq_coe] at hxv
      exact ⟨c, hxv, hdc⟩
  have hT : (0 : ℤ) ≤ 2 * (s * h * h : ℕ) * R := by positivity
  have hβ' : 2 * (2 * (s * h * h : ℕ) * R) < β := by omega
  have hdiff (ij ij' : Ox × Ox) (γ γ' : Lex (Fin N → ℚ))
      (hγ : fractionGaussValue (gaussCosts W) (x ij) = ↑γ)
      (hγ' : fractionGaussValue (gaussCosts W) (x ij') = ↑γ') :
      IntDigits D (2 * (s * h * h : ℕ) * R) (ofLex γ' - ofLex γ) := by
    obtain ⟨c, rfl, hc⟩ := hval ij γ hγ
    obtain ⟨c', rfl, hc'⟩ := hval ij' γ' hγ'
    have hd := hc'.sub hc
    have he : ofLex (c' - cΔ) - ofLex (c - cΔ) = ofLex c' - ofLex c := by
      change (ofLex c' - ofLex cΔ) - (ofLex c - ofLex cΔ) = _
      abel
    rw [he]
    exact hd.mono (le_of_eq (by ring))
  refine ⟨?_, fun γ hγ => ?_⟩
  · have h1 := inf_map_of_strictMono (Int.castAddHom ℚ) Finset.univ (fun ij : Ox × Ox =>
      ordL (FixedJoin.scalarTensorOutput (algebraMap k TF ∘ u) (algebraMap k TF ∘ v)
        (A⁻¹).val ij.1 ij.2)) (fun _ _ _ _ x y _ _ hxy => by simpa using hxy)
    have h2 := inf_map_of_strictMono (pack N D β) Finset.univ
      (fun ij => fractionGaussValue (gaussCosts W) (x ij))
      (fun ij _ ij' _ γ γ' hγ hγ' hlt =>
        (pack_lt_pack_iff hD hT hβ' (hdiff ij ij' γ γ' hγ hγ')).2 hlt)
    refine h1.symm.trans (Eq.trans ?_ h2)
    exact Finset.inf_congr rfl fun ij _ => hentry ij
  · have hne : (Finset.univ : Finset (Ox × Ox)).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : ν = ⊤ := by
        change Finset.univ.inf _ = ⊤
        rw [hne, Finset.inf_empty]
      exact WithTop.coe_ne_top (hγ.symm.trans h0)
    obtain ⟨ij, -, hij⟩ := Finset.exists_mem_eq_inf Finset.univ hne
      (fun ij => fractionGaussValue (gaussCosts W) (x ij))
    obtain ⟨c, rfl, hc⟩ := hval ij γ (hij.symm.trans hγ)
    have he : ofLex (c - cΔ) = ofLex c - ofLex cΔ := rfl
    rw [he]
    exact (hc.sub hdΔ).mono (le_of_eq (by ring))

end Corollary

end

end Counting.VectorValuation
