module

public import SchubertCounting.Paper.CountingVectorPackingOrder
public import SchubertCounting.Ellipsoid.WordSem

/-!
# The final comparisons of Theorem 6.16

The condition `min_a {ν_min(C_{p,a}) + ω_a} = ω_p` is checked one anchor at a time, and each
comparison of decoded valuations is a comparison of packed integers.
-/

@[expose] public section

namespace Counting.AnchorPencil

open VectorValuation LinearProgramming

/-- A minimum over a finite set equals a finite value `x` exactly when every term is at least
`x` and some term equals `x`. -/
theorem inf_eq_coe_iff {ι X : Type*} [Fintype ι] [LinearOrder X] (f : ι → WithTop X) (x : X) :
    Finset.univ.inf f = ↑x ↔ (∀ i, (x : WithTop X) ≤ f i) ∧ ∃ i, f i = x := by
  constructor
  · intro h
    refine ⟨fun i => h ▸ Finset.inf_le (Finset.mem_univ i), ?_⟩
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf _ hne f
      exact ⟨i, hi.symm.trans h⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.inf_empty] at h
      exact absurd h.symm WithTop.coe_ne_top
  · rintro ⟨hle, i, hi⟩
    exact le_antisymm (hi ▸ Finset.inf_le (Finset.mem_univ i)) (Finset.le_inf fun j _ => hle j)

variable {N : ℕ} {D T β : ℤ}

/-- **Comparison of packed values**: with `Dγ, D(ω_p - ω_a) ∈ [-T, T]^N`, `d = λ(γ)` and
`t = λ(ω_p) - λ(ω_a)`, we have `ω_p ≤ γ + ω_a` iff `t ≤ d`. -/
theorem le_add_iff_packed (hD : 0 < D) (hT : 0 ≤ T) (hβ : β = 2 * T + 1)
    {γ ωp ωa : Lex (Fin N → ℚ)} (hγ : IntDigits D T (ofLex γ))
    (hω : IntDigits D T (ofLex ωp - ofLex ωa)) {d t : ℤ} (hd : (d : ℚ) = pack N D β γ)
    (ht : (t : ℚ) = pack N D β ωp - pack N D β ωa) : ωp ≤ γ + ωa ↔ t ≤ d := by
  have hω' : IntDigits D T (ofLex (ωp - ωa)) := hω
  rw [← sub_le_iff_le_add, ← pack_le_pack_iff_of_range hD hT hβ hω' hγ, map_sub, ← ht, ← hd]
  exact_mod_cast Iff.rfl

/-- **Equality of packed values**: `γ + ω_a = ω_p` iff `d = t`. -/
theorem add_eq_iff_packed (hD : 0 < D) (hT : 0 ≤ T) (hβ : β = 2 * T + 1)
    {γ ωp ωa : Lex (Fin N → ℚ)} (hγ : IntDigits D T (ofLex γ))
    (hω : IntDigits D T (ofLex ωp - ofLex ωa)) {d t : ℤ} (hd : (d : ℚ) = pack N D β γ)
    (ht : (t : ℚ) = pack N D β ωp - pack N D β ωa) : γ + ωa = ωp ↔ d = t := by
  have hω' : IntDigits D T (ofLex (ωp - ωa)) := hω
  rw [← eq_sub_iff_add_eq, ← pack_eq_pack_iff_of_range hD hT hβ hγ hω', map_sub, ← ht, ← hd]
  exact_mod_cast Iff.rfl

/-- **The lower bound at one anchor**, on the returned answer. -/
theorem le_iff_answer {X : ℕ} {Lx : Type*} [LinearOrder Lx] [Add Lx] (o : WithTop ℤ)
    (fin : Prop) (hfin : fin ↔ o ≠ ⊤) (ord t : ℤ) (hord : ∀ d : ℤ, o = d → ord = d)
    (hfit : o ≠ ⊤ → Fits X (ord - t)) (dec : ℤ → Lx) (ωp ωa : Lx)
    (hdec : ∀ d : ℤ, o = d → (ωp ≤ dec d + ωa ↔ t ≤ d)) :
    ((ωp : WithTop Lx) ≤ o.map dec + ↑ωa) ↔ (fin → ¬ Ellipsoid.negW X (ord - t)) := by
  cases o using WithTop.recTopCoe with
  | top =>
    simp only [WithTop.map_top, WithTop.top_add, le_top, true_iff]
    exact fun h => absurd rfl (hfin.1 h)
  | coe d =>
    have hf : fin := hfin.2 WithTop.coe_ne_top
    rw [WithTop.map_coe, ← WithTop.coe_add, WithTop.coe_le_coe, hdec d rfl, hord d rfl,
      Ellipsoid.negW_iff (hord d rfl ▸ hfit WithTop.coe_ne_top), sub_neg, not_lt]
    exact ⟨fun h _ => h, fun h => h hf⟩

/-- **Equality at one anchor**, on the returned answer. -/
theorem eq_iff_answer {X : ℕ} {Lx : Type*} [Add Lx] (o : WithTop ℤ)
    (fin : Prop) (hfin : fin ↔ o ≠ ⊤) (ord t : ℤ) (hord : ∀ d : ℤ, o = d → ord = d)
    (hfit : o ≠ ⊤ → Fits X (ord - t)) (dec : ℤ → Lx) (ωp ωa : Lx)
    (hdec : ∀ d : ℤ, o = d → (dec d + ωa = ωp ↔ d = t)) :
    (o.map dec + ↑ωa = (ωp : WithTop Lx)) ↔
      (fin ∧ ¬ Ellipsoid.negW X (ord - t) ∧ ¬ Ellipsoid.negW X (t - ord)) := by
  cases o using WithTop.recTopCoe with
  | top =>
    simp only [WithTop.map_top, WithTop.top_add, WithTop.top_ne_coe, false_iff]
    exact fun h => hfin.1 h.1 rfl
  | coe d =>
    have hf : fin := hfin.2 WithTop.coe_ne_top
    have h1 := hfit WithTop.coe_ne_top
    have h2 : Fits X (t - ord) := by rw [← neg_sub]; exact fits_neg_iff.2 h1
    rw [WithTop.map_coe, ← WithTop.coe_add, WithTop.coe_eq_coe, hdec d rfl,
      Ellipsoid.negW_iff h1, Ellipsoid.negW_iff h2, hord d rfl]
    constructor
    · rintro rfl
      exact ⟨hf, by simp, by simp⟩
    · rintro ⟨-, h1, h2⟩
      omega

end Counting.AnchorPencil
