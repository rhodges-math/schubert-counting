module

public import SchubertCounting.Paper.CountingCentralMultivarGauss

/-! # Gauss values under an order-preserving change of the value group

Lemma 5.7 replaces lexicographic costs by real numbers preserving finitely many comparisons.
For a fraction cleared as `q x = p`, the Gauss value only compares the costs of the supported
monomials of `p` and `q`. An additive map that is strictly increasing on these costs therefore
transports the Gauss value. The same holds for minima of finitely many values.
-/

@[expose] public section

namespace Counting.GaussSeries

open CentralMultivar

noncomputable section

variable {D Γ Γ' ι : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

local notation "E" => (ι →₀ ℕ)

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] in
private theorem support_nonempty_of_ne {p : Polys D ι} (hp : p ≠ 0) :
    p.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr (fun h => hp (AddMonoidAlgebra.ext h))

omit [IsOrderedAddMonoid Γ] [IsOrderedAddMonoid Γ'] [Fintype ι] [LinearOrder ι]
  [WellFoundedLT ι] in
private theorem primary_min_eq (φ : Γ →+ Γ') (w : E →+ Γ) (s : Finset E) {a a' : E}
    (ha : a ∈ s) (ha' : a' ∈ s) (hmin : ∀ e ∈ s, w a ≤ w e)
    (hmin' : ∀ e ∈ s, φ (w a') ≤ φ (w e))
    (hφ : ∀ x ∈ s, ∀ y ∈ s, w x < w y → φ (w x) < φ (w y)) :
    φ (w a') = φ (w a) := by
  rcases lt_or_eq_of_le (hmin a' ha') with hlt | heq
  · exact absurd (hmin' a ha) (not_le.mpr (hφ a ha a' ha' hlt))
  · rw [heq]

/-- **Transport of a Gauss value.** If `q x = p` and the additive map `φ` is strictly increasing
on the costs of the supported monomials of `p`, and on those of `q`, then the Gauss value of `x`
at the costs `φ ∘ w` is the image under `φ` of its Gauss value at the costs `w`. -/
theorem fractionGaussValue_comp_of_clear (φ : Γ →+ Γ') (w : E →+ Γ) {x : Frac D ι}
    (p q : Polys D ι) (hq : q ≠ 0) (h : ofPoly q * x = ofPoly p)
    (hφp : ∀ s ∈ p.coeff.support, ∀ t ∈ p.coeff.support, w s < w t → φ (w s) < φ (w t))
    (hφq : ∀ s ∈ q.coeff.support, ∀ t ∈ q.coeff.support, w s < w t → φ (w s) < φ (w t)) :
    fractionGaussValue (φ.comp w) x = WithTop.map φ (fractionGaussValue w x) := by
  by_cases hp : p = 0
  · have hx0 : x = 0 := by
      rw [hp, map_zero] at h
      exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero_iff ofPoly ofPoly_injective).2 hq)
    simp [hx0]
  have hpn := support_nonempty_of_ne hp
  have hqn := support_nonempty_of_ne hq
  obtain ⟨a, ha, haRef, haMin⟩ := exists_gauss_minimum p.coeff.support hpn w
  obtain ⟨b, hb, hbRef, hbMin⟩ := exists_gauss_minimum q.coeff.support hqn w
  obtain ⟨a', ha', haRef', haMin'⟩ := exists_gauss_minimum p.coeff.support hpn (φ.comp w)
  obtain ⟨b', hb', hbRef', hbMin'⟩ := exists_gauss_minimum q.coeff.support hqn (φ.comp w)
  have hP := fractionGaussValue_clear w p q h ha hb haRef hbRef
  have hR := fractionGaussValue_clear (φ.comp w) p q h ha' hb' haRef' hbRef'
  have hA := primary_min_eq φ w _ ha ha' haMin haMin' hφp
  have hB := primary_min_eq φ w _ hb hb' hbMin hbMin' hφq
  rw [hR, hP, WithTop.map_coe]
  change ((φ (w a') - φ (w b') : Γ') : WithTop Γ') = ↑(φ (w a - w b))
  rw [hA, hB, map_sub]

private theorem inf_eq_top_iff' {Λ T : Type*} [LinearOrder Λ] {s : Finset T}
    {f : T → WithTop Λ} :
    s.inf f = ⊤ ↔ ∀ t ∈ s, f t = ⊤ := by
  simp only [← top_le_iff, Finset.le_inf_iff]

omit [IsOrderedAddMonoid Γ] [IsOrderedAddMonoid Γ'] [Fintype ι] [LinearOrder ι]
  [WellFoundedLT ι] in
/-- **Transport of a finite minimum.** If `φ` is strictly increasing on a finite set `C`
containing every finite value of `f`, then `φ` commutes with the minimum of `f`. -/
theorem finset_inf_map_of_strictMonoOn {T : Type*} (φ : Γ →+ Γ') (s : Finset T)
    (f : T → WithTop Γ) (C : Finset Γ) (hC : ∀ t ∈ s, ∀ x : Γ, f t = ↑x → x ∈ C)
    (hφ : ∀ x ∈ C, ∀ y ∈ C, x < y → φ x < φ y) :
    s.inf (fun t => WithTop.map φ (f t)) = WithTop.map φ (s.inf f) := by
  by_cases htop : s.inf f = ⊤
  · rw [htop, WithTop.map_top, inf_eq_top_iff']
    intro t ht
    rw [inf_eq_top_iff'.mp htop t ht, WithTop.map_top]
  · have hs : s.Nonempty := by
      by_contra hn
      exact htop (by rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.inf_empty])
    obtain ⟨t₀, ht₀, he⟩ := Finset.exists_mem_eq_inf s hs f
    obtain ⟨x₀, hx₀⟩ := WithTop.ne_top_iff_exists.mp (he ▸ htop)
    have hx₀C := hC t₀ ht₀ x₀ hx₀.symm
    rw [he, ← hx₀, WithTop.map_coe]
    apply le_antisymm
    · exact (Finset.inf_le ht₀).trans_eq (by rw [← hx₀, WithTop.map_coe])
    · refine Finset.le_inf fun t ht => ?_
      by_cases hft : f t = ⊤
      · simp [hft]
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp hft
      have hle : (x₀ : WithTop Γ) ≤ ↑y := by
        rw [hx₀, ← he, hy]
        exact Finset.inf_le ht
      rw [← hy, WithTop.map_coe, WithTop.coe_le_coe]
      rcases lt_or_eq_of_le (WithTop.coe_le_coe.mp hle) with hlt | heq
      · exact (hφ x₀ hx₀C y (hC t ht y hy.symm) hlt).le
      · rw [heq]

end

end Counting.GaussSeries
