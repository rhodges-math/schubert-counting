module

public import SchubertCounting.SkewFields.FullSupport
public import SchubertCounting.SkewFields.ProductCanon

/-! # The order `≺` on words in the free group

* `SkewFields.letterLt`: the alphabet ordered by increasing index, each `Uᵢ = (i, true)`
  immediately before `Uᵢ⁻¹ = (i, false)`; `SkewFields.wordPrec a` is the order `≺` on words at
  costs `a`.
* `SkewFields.positiveCycles_of_stateOrder`: the state order for `≺` gives the cycle
  property `LinRep.PositiveCycles` (every nonempty closed walk spells `w` with `[w] > 1`); in
  particular for full canonical representations (`SkewFields.IsFullCanon.positiveCycles`) and for
  data passing the test (`SkewFields.canonTest_positiveCycles`).
* `SkewFields.wellFounded_wordCoeff`: for a series with a finite representation of its
  coefficient function, `≺` is well founded on the prefixes with nonzero derivative.
-/

@[expose] public section

namespace SkewFields

open Matrix

variable {ι : Type*} [LinearOrder ι]

/-- The order of the alphabet: by index, each `Uᵢ` immediately before `Uᵢ⁻¹`. -/
def letterLt (x y : ι × Bool) : Prop := toLex (x.1, !x.2) < toLex (y.1, !y.2)

/-- The order of the alphabet is a strict total order. -/
instance letterLt.isStrictTotalOrder : IsStrictTotalOrder (ι × Bool) letterLt where
  trichotomous x y h₁ h₂ := by
    have := le_antisymm (not_lt.1 h₂) (not_lt.1 h₁)
    simp only [toLex_inj, Prod.mk.injEq, Bool.not_inj_iff] at this
    exact Prod.ext this.1 this.2
  irrefl x := lt_irrefl (toLex (x.1, !x.2))
  trans _ _ _ := lt_trans

/-- The order of the alphabet is decidable. -/
instance letterLt.decidableRel : DecidableRel (letterLt (ι := ι)) :=
  fun x y => by unfold letterLt; infer_instance

variable [WellFoundedLT ι]

/-- The order `≺` on words at costs `a`. -/
abbrev wordPrec (a : ι → ℤ) : List (ι × Bool) → List (ι × Bool) → Prop :=
  wordLt (freeLetter a) letterLt

variable {K : Type*} [Field K] {n : ℕ} (a : ι → ℤ)

/-- The state order for `≺` gives positive cycles. -/
theorem positiveCycles_of_stateOrder {p : Fin n → List (ι × Bool)} {α β : Fin n → K}
    {M : ι × Bool → Matrix (Fin n) (Fin n) K}
    (hst : ∀ ℓ i j, M ℓ i j ≠ 0 → p j = p i ++ [ℓ] ∨ wordPrec a (p j) (p i ++ [ℓ])) :
    (LinRep.ofData α M β).PositiveCycles a := by
  intro i w hw hc
  have hwalk : ∀ {u v : Fin n} {s : List (ι × Bool)}, LWalk (LinRep.ofData α M β).Edge u s v →
      p v = p u ++ s ∨ wordPrec a (p v) (p u ++ s) := by
    intro u v s h
    induction h with
    | nil => simp
    | @cons u v w ℓ s he _ ih =>
      have e' : p u ++ ℓ :: s = (p u ++ [ℓ]) ++ s := by simp
      rw [e']
      rcases hst ℓ u v he with he | he
      · rw [← he]; exact ih
      · have h2 := wordLt_append_right he s
        rcases ih with ih | ih
        · exact Or.inr (ih ▸ h2)
        · exact Or.inr (_root_.trans (r := wordPrec a) ih h2)
  rw [← wordProd_freeLetter]
  by_contra hle
  have h1 : wordPrec a (p i ++ w) (p i) :=
    wordLt_append_of_prod_le_one (p i) hw (not_lt.1 hle)
  rcases hwalk hc with h | h
  · have := congrArg List.length h
    simp only [List.length_append] at this
    exact hw (List.eq_nil_of_length_eq_zero (by omega))
  · exact asymm (r := wordPrec a) h h1

/-- A full canonical representation for `≺` has positive cycles. -/
theorem IsFullCanon.positiveCycles {f : List (ι × Bool) → K} {p : Fin n → List (ι × Bool)}
    {α β : Fin n → K} {M : ι × Bool → Matrix (Fin n) (Fin n) K}
    (h : IsFullCanon f (wordPrec a) p α M β)
    (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ wordPrec a p q) :
    (LinRep.ofData α M β).PositiveCycles a :=
  positiveCycles_of_stateOrder a fun _ _ _ hij => h.trans_ne_zero hwf hij

/-- Data passing the test for `≺` have positive cycles. -/
theorem canonTest_positiveCycles [DecidableEq ι] [DecidableEq K] {letters : List (ι × Bool)}
    (hl : ∀ ℓ, ℓ ∈ letters) {inv : ι × Bool → ι × Bool} {p : Fin n → List (ι × Bool)}
    {α β : Fin n → K} {M : ι × Bool → Matrix (Fin n) (Fin n) K}
    (h : canonTest letters inv (wordPrec a) p α M β = true) :
    (LinRep.ofData α M β).PositiveCycles a := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := canonTest_eq_true.1 h
  exact positiveCycles_of_stateOrder a fun ℓ i j hij => (h6 ℓ (hl ℓ) (i, j)).resolve_left hij

variable {k : Type*} [Field k] [Fintype ι] [DecidableEq ι]

omit [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] in
/-- The group element of a word is the product of its letters. -/
theorem wordElt_eq_wordProd (w : List (ι × Bool)) :
    wordElt a w = wordProd (freeLetter a) w := by
  rw [wordProd_freeLetter]; rfl

/-- If the coefficient function of a series `f ∈ k((F))` is
represented by `Rep`, then `≺` is well founded on the prefixes with nonzero derivative. -/
theorem wellFounded_wordCoeff {R : ℕ} (Rep : LinRep k (ι × Bool) (Fin R)) (f : SeriesField k ι a)
    (hf : (CentralCoeffs.free k a).wordCoeff f = Rep.eval) :
    WellFounded fun p q =>
      (fun s => (CentralCoeffs.free k a).wordCoeff f (p ++ s)) ≠ 0 ∧ wordPrec a p q := by
  have e : ∀ w, (CentralCoeffs.free k a).wordCoeff f w =
      (Rep.start ᵥ* (w.map Rep.trans).prod) ⬝ᵥ Rep.term := fun w => by
    rw [hf, linRep_eval_eq_vecMul]
  have hred : ∀ w, (Rep.start ᵥ* (w.map Rep.trans).prod) ⬝ᵥ Rep.term ≠ 0 →
      FreeGroup.IsReduced w ∧ f.coeff (wordElt a w) ≠ 0 := fun w hw => by
    rw [← e, wordCoeff_free] at hw
    split_ifs at hw with hr
    · exact ⟨hr, hw⟩
    · exact absurd rfl hw
  simp only [e]
  refine wellFounded_rep_of_isPWO (f.isPWO_support.mono ?_) fun u v hu hv huv => ?_
  · rintro _ ⟨w, hw, rfl⟩
    rw [← wordElt_eq_wordProd]
    exact (hred w hw).2
  · rw [← wordElt_eq_wordProd, ← wordElt_eq_wordProd] at huv
    exact eq_of_mk_eq_mk (hred u hu).1 (hred v hv).1 (mk_eq_of_wordElt_eq huv)

end SkewFields
