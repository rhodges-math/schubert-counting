module

public import SchubertCounting.SeriesFields.Main
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RingTheory.Ideal.Operations

/-! # Simple residue roots are unique in the lexicographic valuation ring -/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux MvPolynomial Matrix Finset

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Two integral zeros that reduce to the same simple root agree. The principal ideal of a
least-value difference contains every coordinate difference. The quadratic Taylor remainder
lies in its square, so cancellation and reduction force every normalized difference to vanish. -/
theorem lexRoots_eq_of_residue_eq (b : ℕ) (F : σ → MvPolynomial σ (integers b))
    {x y : σ → integers b} (hX : ∀ i, eval x (F i) = 0) (hY : ∀ i, eval y (F i) = 0)
    (hRes : ∀ i, residue b (x i) = residue b (y i))
    (hJ : (jacobianAt (fun i => (F i).map (residue b)) (residue b ∘ y)).det ≠ 0) :
    x = y := by
  classical
  by_contra hne
  let d := x - y
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hk' : (d k : IterPuiseux b) ≠ 0 := by
    intro h
    have hz : d k = 0 := Subtype.ext h
    exact hk (sub_eq_zero.mp hz)
  obtain ⟨j, -, hMin⟩ := (univ : Finset σ).exists_min_image
    (fun i => val b (d i : IterPuiseux b)) ⟨k, mem_univ _⟩
  let δ := d j
  have hδv : (δ : IterPuiseux b) ≠ 0 := by
    intro hz
    have hh := hMin k (mem_univ _)
    change val b (δ : IterPuiseux b) ≤ val b (d k : IterPuiseux b) at hh
    rw [hz, AddValuation.map_zero] at hh
    exact ((val b).ne_top_iff.mpr hk') (top_unique hh)
  have hδ : δ ≠ 0 := fun h => hδv (congrArg Subtype.val h)
  have hδr : residue b δ = 0 := by
    change residue b (x j - y j) = 0
    rw [map_sub, hRes, sub_self]
  have hqI (i : σ) : (d i : IterPuiseux b) / (δ : IterPuiseux b) ∈ integers b := by
    rw [mem_integers_iff]
    by_cases hz : (d i : IterPuiseux b) = 0
    · rw [hz, zero_div, AddValuation.map_zero]
      exact le_top
    have hi := hMin i (mem_univ _)
    change val b (δ : IterPuiseux b) ≤ val b (d i : IterPuiseux b) at hi
    rw [val_of_ne_zero b hδv, val_of_ne_zero b hz, WithTop.coe_le_coe] at hi
    rw [AddValuation.map_div, val_of_ne_zero b hδv, val_of_ne_zero b hz]
    change (↑(0 : Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ))) ≤
      ↑(toLex (valVec b (d i : IterPuiseux b)) - toLex (valVec b (δ : IterPuiseux b)))
    exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr hi)
  let q (i : σ) : integers b := ⟨(d i : IterPuiseux b) / (δ : IterPuiseux b), hqI i⟩
  have hq (i : σ) : δ * q i = d i := by
    apply Subtype.ext
    change (δ : IterPuiseux b) * ((d i : IterPuiseux b) / (δ : IterPuiseux b)) = _
    rw [mul_comm, div_mul_cancel₀ _ hδv]
  have hqj : q j = 1 := Subtype.ext (div_self hδv)
  let I : Ideal (integers b) := Ideal.span {δ}
  have hd (i : σ) : d i ∈ I := Ideal.mem_span_singleton.mpr ⟨q i, (hq i).symm⟩
  have he : y + d = x := by dsimp [d]; abel
  have hSum (i : σ) :
      ∑ l, eval y (pderiv l (F i)) * d l = δ * ∑ l, eval y (pderiv l (F i)) * q l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [← hq l]; ring
  have hLin (i : σ) : ∑ l, residue b (eval y (pderiv l (F i))) * residue b (q l) = 0 := by
    have ht := eval_add_sub_sub_mem I (F i) y d hd
    rw [he, hX i, hY i, sub_self, zero_sub, hSum] at ht
    change _ ∈ Ideal.span {δ} ^ 2 at ht
    rw [Ideal.span_singleton_pow] at ht
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ht
    rw [← mul_neg, pow_two, mul_assoc] at hu
    have hs := congrArg (residue b) (mul_left_cancel₀ hδ hu)
    rw [map_neg, map_mul, hδr, zero_mul, neg_eq_zero, map_sum] at hs
    simpa only [map_mul] using hs
  have hjq : jacobianAt (fun i => (F i).map (residue b)) (residue b ∘ y) *ᵥ
      (residue b ∘ q) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, jacobianAt_apply, pderiv_map, ← MvPolynomial.map_eval,
      Function.comp_apply, Pi.zero_apply]
    exact hLin i
  have hj := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hJ hjq) j
  change residue b (q j) = 0 at hj
  rw [hqj, map_one] at hj
  exact one_ne_zero hj

end Counting
