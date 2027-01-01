module

public import SchubertCounting.SkewFields.InverseSpec
public import SchubertCounting.SkewFields.FullFree

/-! # Positive pieces of a full canonical representation

In the computation of the inverse of a series, each piece between successive restarts is a path for
the full canonical representation `(u, M, v)` of `r` from a state with `uᵢ ≠ 0` to a state with
`vⱼ ≠ 0`. By the state order its word `w` satisfies `pⱼ ≼ w`, and `pⱼ` lies in the support of `r`;
if that support lies strictly above the identity, the piece has group product `[w] > 1`.

* `SkewFields.walk_stateOrder`: along a walk from `i` to `j` spelling `s`, `pⱼ ≼ pᵢ s`.
* `SkewFields.IsFullCanon.positivePieces`: the positive pieces `LinRep.PositivePieces` of a full
  canonical representation for `≺` of a function supported on words of product `> 1`.
* `SkewFields.LinRep.coeff_gSeries_mul`: the coefficients of `g f`, `g = c⁻¹ [w₀]⁻¹`.
-/

@[expose] public section

namespace SkewFields

open Matrix

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {K : Type*} [Field K] {n : ℕ}
  (a : ι → ℤ)

/-- The state order along walks: a walk from `i` to `j` spelling `s` has `pⱼ ≼ pᵢ s`.
-/
theorem walk_stateOrder {p : Fin n → List (ι × Bool)} {α β : Fin n → K}
    {M : ι × Bool → Matrix (Fin n) (Fin n) K}
    (hst : ∀ ℓ i j, M ℓ i j ≠ 0 → p j = p i ++ [ℓ] ∨ wordPrec a (p j) (p i ++ [ℓ]))
    {u v : Fin n} {s : List (ι × Bool)} (h : LWalk (LinRep.ofData α M β).Edge u s v) :
    p v = p u ++ s ∨ wordPrec a (p v) (p u ++ s) := by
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

/-- The state order gives the positive pieces used for the inverse: if `f` vanishes except on
words of group product `> 1`, every walk for its full canonical representation from a state with
`αᵢ ≠ 0` to a state with `βⱼ ≠ 0` spells a word `w` with `[w] > 1`. -/
theorem IsFullCanon.positivePieces [Fintype ι] {f : List (ι × Bool) → K}
    {p : Fin n → List (ι × Bool)} {α β : Fin n → K} {M : ι × Bool → Matrix (Fin n) (Fin n) K}
    (h : IsFullCanon f (wordPrec a) p α M β)
    (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ wordPrec a p q)
    (hpos : ∀ w, f w ≠ 0 → 1 < wordProd (freeLetter a) w) :
    (LinRep.ofData α M β).PositivePieces a := by
  intro i j w hi hj hw
  have h0 : p i ++ w = w ∨ wordPrec a (p i ++ w) w := by
    rcases h.start_ne_zero hwf hi with e | e
    · left; simp [e]
    · right; simpa using wordLt_append_right e w
  have h1 : p j = w ∨ wordPrec a (p j) w := by
    rcases walk_stateOrder a (fun _ _ _ hij => h.trans_ne_zero hwf hij) hw with e | e <;>
      rcases h0 with e2 | e2
    · exact Or.inl (e.trans e2)
    · exact Or.inr (e ▸ e2)
    · exact Or.inr (e2 ▸ e)
    · exact Or.inr (_root_.trans (r := wordPrec a) e e2)
  have hpj : 1 < wordProd (freeLetter a) (p j) := hpos _ (by rw [← h.term]; exact hj)
  rw [← wordProd_freeLetter]
  rcases h1 with e | e
  · rwa [← e]
  · exact lt_of_lt_of_le hpj (wordProd_le_of_wordLt e)

namespace LinRep

variable {k : Type*} [Field k] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The coefficients of `g f` for `g = c⁻¹ [w₀]⁻¹`: `(g f)(x) = c⁻¹ f([w₀] x)`. -/
theorem coeff_gSeries_mul (w₀ : Word ι) (c : k) (f : SeriesField k ι a) (x : CostGroup ι a) :
    (gSeries a w₀ c * f).coeff x = c⁻¹ * f.coeff (wordElt a w₀ * x) := by
  rw [gSeries, mul_assoc, MNSeries.C_apply, MNSeries.coeff_single_mul, inv_one, one_mul,
    MNSeries.coeff_of_mul, wordElt_invRev, inv_inv]

end LinRep

end SkewFields
