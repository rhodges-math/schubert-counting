module

public import SchubertCounting.Paper.CountingRectSubstitution
public import SchubertCounting.Paper.CountingFoldedBasis
public import SchubertCounting.Paper.CountingFoldedOutput

/-! # The polynomial vanishing bound

Lemma 7.8. Let `V` be a `t`-dimensional left `E`-space of polynomials of degree below `D`, with
`D` at most the multiplicative order of `γ`, and for each stretch `S` of Construction 7.6 let
`V_S` be the members of `V` vanishing on `S`. Then
`∑_{S ∈ 𝒮} (|S| - t + 1) dim V_S ≤ t (D - 1)`, which is (7.9).

A polynomial of degree below `D` is its coefficient vector in `E^D`, evaluated at a central
point `x` as `∑ⱼ xʲ cⱼ`. The proof takes a basis with distinct degrees (left Gaussian
elimination, `exists_folded_degree_basis`). Multiplication by the `t × t` matrix
`M(x) = (fᵢ(γʲ x))` is injective on columns of polynomials of degree below `m`, so its image has
codimension `t (D - 1)`. Each window of length `t` in a stretch gives `dim V_S`
independent linear conditions on the image (`foldedStretch_bound`).
-/

@[expose] public section

namespace Counting

open Matrix Module MulOpposite SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {b h l t D n : ℕ}

/-- `V_S`: the members of `V` vanishing at the points `x`. -/
def rectVanish (V : Submodule E (Fin D → E)) (x : Fin n → k) : Submodule E (Fin D → E) :=
  V ⊓ LinearMap.ker (foldedRowEval (E := E) (d := D) x)

/-- Rank-nullity for the evaluation of `V` at the points `x`. -/
theorem rectVanish_add (V : Submodule E (Fin D → E)) (x : Fin n → k) :
    finrank E (rectVanish V x) + finrank E (V.map (foldedRowEval x)) = finrank E V := by
  let f := (foldedRowEval (E := E) (d := D) x).domRestrict V
  have hf := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hf
  have hk : finrank E ((LinearMap.ker (foldedRowEval (E := E) (d := D) x)).comap V.subtype) =
      finrank E (rectVanish V x) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    rfl
  omega

/-- For a spanning family `p` of `V` with `t = dim V`, the vanishing dimension on a stretch
counted on coefficient rows is `dim V_S`. -/
theorem foldedVanishDim_eq_rectVanish (γ : k) (p : Fin t → Fin D → E)
    (V : Submodule E (Fin D → E)) (hp : Submodule.span E (Set.range p) = V)
    (ht : t = finrank E V) (s n : ℕ) :
    foldedVanishDim γ p s n = finrank E (rectVanish V (foldedNodes γ s n)) := by
  have h1 := foldedVanishDim_eq γ p s n
  have h2 : rightRank (foldedStretch γ p s n) =
      finrank E (V.map (foldedRowEval (E := E) (d := D) (foldedNodes γ s n))) := by
    rw [← hp]
    exact foldedEval_rank (foldedNodes γ s n) p
  have h3 := rectVanish_add V (foldedNodes γ s n)
  omega

/-- Lemma 7.8 with the weights `|S| + 1 - t` truncated at zero. -/
theorem rect_vanishing_nat (γ : k) (hγ : b + (l + 1) * h ≤ orderOf γ)
    (V : Submodule E (Fin D → E)) (hD : D ≤ orderOf γ) :
    ∑ S : Option (Fin (l + 1)), (foldedBandLength b h S + 1 - finrank E V) *
      finrank E (rectVanish V (rectStretches γ b h S)) ≤ finrank E V * (D - 1) := by
  classical
  rcases Nat.eq_zero_or_pos (finrank E V) with ht | ht
  · have hz (S : Option (Fin (l + 1))) :
        finrank E (rectVanish V (rectStretches γ b h S)) = 0 :=
      Nat.eq_zero_of_le_zero ((Submodule.finrank_mono inf_le_left).trans ht.le)
    simp [hz]
  let B := Module.finBasis E V
  let q : Fin (finrank E V) → Fin D → E := fun i => (B i : Fin D → E)
  have hq : Submodule.span E (Set.range q) = V := by
    have hr : Set.range q = V.subtype '' Set.range B := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨t, p, deg, htq, hSpan, hdeg, hupper, hlead⟩ := exists_folded_degree_basis q
  rw [hq] at htq hSpan
  subst htq
  have hd : 0 < D := Nat.zero_lt_of_lt (deg ⟨0, ht⟩).isLt
  have hDeg : Function.Injective (fun i => γ ^ (deg i).val) := by
    intro i j hij
    apply hdeg
    apply Fin.ext
    exact pow_injOn_Iio_orderOf ((deg i).isLt.trans_le hD) ((deg j).isLt.trans_le hD) hij
  have hb := foldedStretch_bound γ p hd deg hupper hlead hDeg (foldedBandStart (l := l) b h)
    (foldedBandLength b h) (foldedBandWindows_inj γ ht hγ)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun S _ => ?_) hb
  rw [foldedVanishDim_eq_rectVanish γ p V hSpan rfl]
  rfl

/-- **Lemma 7.8** ((7.9)). In the setting of Construction 7.6, let `V` be a left `E`-space of
polynomials of degree below `D ≤ ord γ`, of dimension `t`. Then
`∑_{S ∈ 𝒮} (|S| - t + 1) dim V_S ≤ t (D - 1)`. -/
theorem rect_polynomial_vanishing (γ : k) (hγ : (l + 1) * h + b < orderOf γ)
    (V : Submodule E (Fin D → E)) (hD : D ≤ orderOf γ) :
    ∑ S : Option (Fin (l + 1)), ((foldedBandLength b h S : ℤ) - finrank E V + 1) *
        finrank E (rectVanish V (rectStretches γ b h S)) ≤ finrank E V * ((D : ℤ) - 1) := by
  have hnat := rect_vanishing_nat (b := b) (h := h) (l := l) γ (by omega) V hD
  have hDt : finrank E V ≤ D := (Submodule.finrank_le V).trans_eq (by simp)
  calc _ ≤ ∑ S : Option (Fin (l + 1)), (((foldedBandLength b h S + 1 - finrank E V) *
          finrank E (rectVanish V (rectStretches γ b h S)) : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    _ ≤ ((finrank E V * (D - 1) : ℕ) : ℤ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hnat
    _ = _ := by
        rcases Nat.eq_zero_or_pos D with hD0 | hD0
        · have hz : finrank E V = 0 := by omega
          simp [hz]
        · push_cast [Nat.cast_sub (show 1 ≤ D from hD0)]
          ring

end Counting
