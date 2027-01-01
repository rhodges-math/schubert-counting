module

public import SchubertCounting.Paper.CountingRankSecondGalois
public import SchubertCounting.Paper.CountingRankGenLeast

/-!
# Descent of stable lattices (for the least maximizing pair)

In particular the least pair is fixed by all automorphisms of the field of definition over `𝕜`,
and each coefficient is in `𝔻` by Galois descent.

For a finite Galois extension `K/𝕜` with basis `b`, every series `x` over `𝔻_K` is written
coefficientwise as `x = ∑_t x_t b_t` with `x_t` over `𝔻` (`laurCoord`), and by Dedekind's
independence of the automorphisms (`exists_galInv`) each `x_t` is a combination of the conjugates
`τ(x)` with constant right factors (`extendL_laurCoord`). Hence a right `𝒪_K`-closed set of
columns stable under all `τ` is spanned by its columns over `𝔻` (`subset_extendSet_desc`), with no
need for a canonical triangular basis.

* `galL τ`: `τ` on the coefficients of `𝔻_K((π))`; it fixes `𝔻((π))` (`galL_extendL`);
* `laurCoord`, `sum_laurCoord`, `extendL_laurCoord`: the coordinates and Dedekind's formula;
* `subset_extendSet_desc`: **descent** of stable right `𝒪_K`-closed sets.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k : Type} [Field k] {r : ℕ} {K : Type} [Field K] [Algebra k K]

/-- **`τ` acting on the coefficients of `𝔻_K((π))`.** -/
noncomputable def galL (τ : K ≃ₐ[k] K) : Laur (SkewD K r) →+* Laur (SkewD K r) := mapL (galD τ)

/-- `τ` fixes the series over `𝔻`. -/
theorem galL_extendL (τ : K ≃ₐ[k] K) (x : Laur (SkewD k r)) :
    galL τ (extendL K r x) = extendL K r x := by
  refine laur_ext fun a => ?_
  rw [galL, extendL_eq_mapL, coeffL_mapL, coeffL_mapL, galD_extendD]

/-- `τ⁻¹` undoes `τ`. -/
theorem galL_symm (τ : K ≃ₐ[k] K) (x : Laur (SkewD K r)) : galL τ (galL τ.symm x) = x := by
  refine laur_ext fun a => ?_
  rw [galL, galL, coeffL_mapL, coeffL_mapL]
  refine Subtype.ext (MNSeries.ext (funext fun g => ?_))
  change τ (τ.symm ((coeffL x a).1.coeff g)) = (coeffL x a).1.coeff g
  exact τ.apply_symm_apply _

variable [FiniteDimensional k K] {m : ℕ} (b : Module.Basis (Fin m) k K)

/-- **The coordinates** `x_t` of a series `x = ∑_t x_t b_t` over `𝔻_K`, coefficientwise. -/
noncomputable def laurCoord (x : Laur (SkewD K r)) (t : Fin m) : Laur (SkewD k r) where
  coeff n := (exists_spanD b (x.coeff n)).choose t
  isPWO_support' := x.isPWO_support.mono fun n hn => by
    intro hx
    refine hn ?_
    have hz : (exists_spanD b (x.coeff n)).choose = 0 :=
      spanD_injective b ((exists_spanD b (x.coeff n)).choose_spec.trans
        ((show x.coeff n = 0 from hx).trans (spanD_zero b).symm))
    show (exists_spanD b (x.coeff n)).choose t = 0
    rw [hz]
    rfl

omit [FiniteDimensional k K] in
/-- The coefficients of `laurCoord`. -/
theorem coeffL_laurCoord (x : Laur (SkewD K r)) (t : Fin m) (a : ℤ) :
    coeffL (laurCoord b x t) a = (exists_spanD b (coeffL x a)).choose t := rfl

omit [FiniteDimensional k K] in
/-- `x = ∑_t x_t b_t`. -/
theorem sum_laurCoord (x : Laur (SkewD K r)) :
    x = ∑ t, extendL K r (laurCoord b x t) * constL K r (b t) := by
  refine laur_ext fun a => ?_
  rw [coeffL_sum]
  simp only [constL, RingHom.comp_apply, coeffL_mul_C, extendL_eq_mapL, coeffL_mapL,
    coeffL_laurCoord]
  have hd := (exists_spanD b (coeffL x a)).choose_spec
  generalize (exists_spanD b (coeffL x a)).choose = d at hd ⊢
  rw [← hd]
  simp only [spanD, constD_mul_swap]

omit [FiniteDimensional k K] in
/-- **Dedekind's formula**: `x_t = ∑_τ τ(x) B_{tτ}` for a left inverse `B` of `(τ(b_l))`. -/
theorem extendL_laurCoord {B : Fin m → (K ≃ₐ[k] K) → K} {s : Finset (K ≃ₐ[k] K)}
    (hB : ∀ j l, ∑ τ ∈ s, B j τ * τ (b l) = if j = l then 1 else 0) (x : Laur (SkewD K r))
    (t : Fin m) :
    extendL K r (laurCoord b x t) = ∑ τ ∈ s, galL τ x * constL K r (B t τ) := by
  refine laur_ext fun a => ?_
  rw [coeffL_sum]
  simp only [constL, RingHom.comp_apply, coeffL_mul_C, extendL_eq_mapL, coeffL_mapL, galL,
    coeffL_laurCoord]
  have hd := (exists_spanD b (coeffL x a)).choose_spec
  generalize (exists_spanD b (coeffL x a)).choose = d at hd ⊢
  rw [← hd]
  simp only [spanD, map_sum, map_mul, galD_constD, galD_extendD, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hl : ∀ l, ∑ τ ∈ s, constD K r (τ (b l)) * extendD K r (d l) * constD K r (B t τ) =
      constD K r (if t = l then 1 else 0) * extendD K r (d l) := by
    intro l
    rw [← hB t l, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [mul_assoc, ← constD_mul_swap, ← mul_assoc, ← map_mul, mul_comm (τ (b l))]
  simp only [hl]
  rw [Finset.sum_eq_single t (fun l _ hl => by simp [Ne.symm hl])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- Right `𝒪`-closed sets are closed under finite sums. -/
theorem IsRClosed.sum_mem {D : Type*} [DivisionRing D] {n : Type*} {R : Set (n → Laur D)}
    (hR : IsRClosed R) {ι : Type*} (s : Finset ι) {x : ι → n → Laur D} (hx : ∀ i ∈ s, x i ∈ R) :
    ∑ i ∈ s, x i ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hR.1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hR.2.1 _ (hx a (Finset.mem_insert_self a s)) _
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

omit [FiniteDimensional k K] in
/-- `τ` applied to each entry of a column. -/
noncomputable abbrev galVec (τ : K ≃ₐ[k] K) {s : ℕ} (x : Fin s → Laur (SkewD K r)) :
    Fin s → Laur (SkewD K r) := fun p => galL τ (x p)

/-- **Descent.** For `K/𝕜` finite Galois, a right `𝒪_K`-closed set of columns stable under every
`τ` lies in the span of its columns over `𝔻`. -/
theorem subset_extendSet_desc [IsGalois k K] {s : ℕ} {R : Set (Fin s → Laur (SkewD K r))}
    (hR : IsRClosed R) (hst : ∀ (τ : K ≃ₐ[k] K) x, x ∈ R → galVec τ x ∈ R) :
    R ⊆ extendSet K {y : Fin s → Laur (SkewD k r) | (fun p => extendL K r (y p)) ∈ R} := by
  let b := Module.finBasis k K
  obtain ⟨B, S, hB⟩ := exists_galInv b
  intro x hx
  have hy : ∀ t, (fun p => extendL K r (laurCoord b (x p) t)) ∈ R := by
    intro t
    have : (fun p => extendL K r (laurCoord b (x p) t)) =
        ∑ τ ∈ S, rMul (galVec τ x) (constL K r (B t τ)) := by
      funext p
      rw [extendL_laurCoord b hB, Finset.sum_apply]
      rfl
    rw [this]
    exact hR.sum_mem S fun τ _ => hR.2.2 _ (hst τ x hx) _ (isIntL_constL _)
  have hx' : x = ∑ t, rMul (fun p => extendL K r (laurCoord b (x p) t)) (constL K r (b t)) := by
    funext p
    rw [Finset.sum_apply]
    exact sum_laurCoord b (x p)
  rw [hx']
  refine (isRClosed_rSpan _).sum_mem _ fun t _ => (isRClosed_rSpan _).2.2 _ ?_ _
    (isIntL_constL _)
  exact subset_rSpan _ ⟨_, hy t, rfl⟩

end Counting
