module

public import SchubertCounting.Paper.CountingRankParamSer

/-!
# Values of rational expressions in series with restricted coefficients

The computations of the common domain with parameters and of evaluation at generic matrices take
place in a
series ring `R((G))`. Inverting a nonzero series uses the inverse of its first coefficient, followed
by sums and products of coefficients (`Counting.inv_mem_serSub`). Hence for a rational expression
`e` with value `x` there is a finite list `T` of elements of `R`, the inverses of the first
coefficients of the inverted series (`Counting.exists_serSub_eval`), with the following
property. For every subring `S` of `R` containing `T`, if the constants of `e` and the letters
are series with coefficients in `S`, then so is `x`, and `e` has the value `x` already in the ring
`serSub S`. A coefficientwise homomorphism (`Counting.serHom`) then carries the whole computation
to the specialized coefficients.
-/

@[expose] public section

namespace Counting

open SkewFields

/-- The constants occurring in a rational expression. -/
def ratConsts {k ι : Type*} : RatExpr k ι → List k
  | .const c => [c]
  | .letter _ => []
  | .add e f => ratConsts e ++ ratConsts f
  | .mul e f => ratConsts e ++ ratConsts f
  | .inv e => ratConsts e

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  {R : Type*} [DivisionRing R] {k ι : Type*}

open Classical in
/-- The constants `c` restricted to `serSub S` (`0` where a constant does not lie in it). -/
noncomputable def serConst (S : Subring R) (c : k → MNSeries G R) (κ : k) : serSub (G := G) S :=
  if h : c κ ∈ serSub S then ⟨c κ, h⟩ else 0

/-- `serConst` on constants in `serSub S`. -/
theorem serConst_of_mem {S : Subring R} {c : k → MNSeries G R} {κ : k} (h : c κ ∈ serSub S) :
    serConst S c κ = ⟨c κ, h⟩ := by
  rw [serConst, dite_eq_left h]

/-- **Values in `serSub S`.** For an expression `e` with value `x` in `R((G))` there is a finite
list `T` (inverses of first coefficients) such that, for every subring `S` containing `T` for
which the constants of `e` and the letters have coefficients in `S`, also `x` has coefficients in
`S` and `e` has the value `x` in the ring `serSub S`. -/
theorem exists_serSub_eval {c : k → MNSeries G R} {X : ι → MNSeries G R} {e : RatExpr k ι}
    {x : MNSeries G R} (he : e.Eval c X x) :
    ∃ T : List R, ∀ S : Subring R, (∀ t ∈ T, t ∈ S) → (∀ κ ∈ ratConsts e, c κ ∈ serSub S) →
      ∀ hX : ∀ i, X i ∈ serSub S, ∃ hx : x ∈ serSub S,
        e.Eval (serConst S c) (fun i => ⟨X i, hX i⟩) ⟨x, hx⟩ := by
  induction he with
  | const κ =>
    refine ⟨[], fun S _ hc hX => ⟨hc κ (List.mem_singleton_self κ), ?_⟩⟩
    have h := RatExpr.Eval.const (c := serConst S c) (X := fun i => (⟨X i, hX i⟩ : serSub S)) κ
    rwa [serConst_of_mem (hc κ (List.mem_singleton_self κ))] at h
  | letter i => exact ⟨[], fun S _ _ hX => ⟨hX i, .letter i⟩⟩
  | add _ _ ihe ihf =>
    obtain ⟨T1, h1⟩ := ihe
    obtain ⟨T2, h2⟩ := ihf
    refine ⟨T1 ++ T2, fun S hT hc hX => ?_⟩
    obtain ⟨hx1, e1⟩ := h1 S (fun t ht => hT t (List.mem_append_left _ ht))
      (fun κ hκ => hc κ (List.mem_append_left _ hκ)) hX
    obtain ⟨hx2, e2⟩ := h2 S (fun t ht => hT t (List.mem_append_right _ ht))
      (fun κ hκ => hc κ (List.mem_append_right _ hκ)) hX
    exact ⟨add_mem hx1 hx2, .add e1 e2⟩
  | mul _ _ ihe ihf =>
    obtain ⟨T1, h1⟩ := ihe
    obtain ⟨T2, h2⟩ := ihf
    refine ⟨T1 ++ T2, fun S hT hc hX => ?_⟩
    obtain ⟨hx1, e1⟩ := h1 S (fun t ht => hT t (List.mem_append_left _ ht))
      (fun κ hκ => hc κ (List.mem_append_left _ hκ)) hX
    obtain ⟨hx2, e2⟩ := h2 S (fun t ht => hT t (List.mem_append_right _ ht))
      (fun κ hκ => hc κ (List.mem_append_right _ hκ)) hX
    exact ⟨mul_mem hx1 hx2, .mul e1 e2⟩
  | @inv e x y _ hxy hyx ih =>
    obtain ⟨T1, h1⟩ := ih
    have hx0 : x ≠ 0 := fun h => by rw [h, zero_mul] at hxy; exact zero_ne_one hxy
    refine ⟨(x.coeff x.order)⁻¹ :: T1, fun S hT hc hX => ?_⟩
    obtain ⟨hx1, e1⟩ := h1 S (fun t ht => hT t (List.mem_cons_of_mem _ ht)) hc hX
    have hy : y = x⁻¹ := (eq_inv_of_mul_eq_one_right hxy)
    have hyS : y ∈ serSub S := hy ▸ inv_mem_serSub hx1 hx0 (hT _ List.mem_cons_self)
    exact ⟨hyS, .inv e1 (Subtype.ext hxy) (Subtype.ext hyx)⟩

end Counting
