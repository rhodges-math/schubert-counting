module

public import SchubertCounting.SkewFields.TightLoss

/-! # The primary coefficients lie in `𝔻`

Let `R` have positive cycles, `M_ℓ M_{ℓ⁻¹} = 0` and nonnegative losses for a potential `P`.
Write `X = ∑ M_ℓ [ℓ] = X⁰ + X⁺` (tight and loose parts), `Z` for the path sums of `R` and `T`
for those of its tight part: `Z (I - X) = I`, `T (I - X⁰) = I`, and `T` is the tight
inverse. Then `Z = T + T X⁺ Z` (`SkewFields.eq_add_mul_of_inv`).

The entry `Zᵢⱼ` lies above `P j - P i` and `Tᵢⱼ` is homogeneous of that value. Taking the part
of value `P j - P i + L` of `Z = T + T X⁺ Z` and using that every loose edge has positive loss
gives the recursion `SkewFields.valPart_stackSeries_rec`: the part at loss `L` is `Tᵢⱼ` (if
`L = 0`) plus a sum over loose edges `s → t` with label `ℓ` and loss `λ ≤ L` of
`Tᵢₛ [ℓ] (M_ℓ)ₛₜ` times the part of `Zₜⱼ` at loss `L - λ`. Unrolled, this is the finite
sum over sequences of positive-loss edges with `T` inserted between them and at both ends.

`SkewFields.primaryAux` is this expression in any `k`-algebra `E`, for given values `U ℓ` of the
letters and a given matrix `T`; it uses only the letters, their inverses (as values `U ℓ` of the
inverse letters) and the entries of `T`. `SkewFields.primaryExpr` is `∑ αᵢ (…)ᵢⱼ βⱼ`. In `k((F))`
it computes the coefficient at value `d` (`SkewFields.valPart_uZv_eq_primaryExpr`), and it lies in
any subring containing `k`, the letters and the entries of `T` (`SkewFields.primaryExpr_mem`).
-/

@[expose] public section

namespace SkewFields

open Matrix LinRep MNSeries

variable {k ι : Type*} [Field k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι]
  {a : ι → ℤ} {σ : Type*} [Fintype σ] [DecidableEq σ]

section Expr

variable {E : Type*} [Ring E] [Algebra k E]

variable (a) in
/-- The coefficient expression at loss `L` (with recursion depth `n`): `T` if `L = 0`, plus the
sum over edges `s → t` with label `ℓ` and loss `0 < λ ≤ L` of `Tᵢₛ U_ℓ (M_ℓ)ₛₜ` times the
expression at loss `L - λ`. -/
def primaryAux (R : LinRep k (ι × Bool) σ) (P : σ → ℤ) (U : ι × Bool → E) (T : Matrix σ σ E) :
    ℕ → ℕ → Matrix σ σ E
  | 0, L => if L = 0 then T else 0
  | n + 1, L => (if L = 0 then T else 0) + Matrix.of fun i j => ∑ s, ∑ ℓ, ∑ t,
      if 0 < loss a P s ℓ t ∧ loss a P s ℓ t ≤ L then
        T i s * U ℓ * algebraMap k E (R.trans ℓ s t) *
          primaryAux R P U T n (L - (loss a P s ℓ t).toNat) t j
      else 0

variable (a) in
/-- The expression for the coefficient at primary value `d`: `∑ αᵢ Φᵢⱼ βⱼ` over the pairs with
`P j - P i ≤ d`, with `Φᵢⱼ` the expression at loss `d - (P j - P i)`. -/
def primaryExpr (R : LinRep k (ι × Bool) σ) (P : σ → ℤ) (U : ι × Bool → E) (T : Matrix σ σ E)
    (d : ℤ) : E :=
  ∑ i, ∑ j, if P j - P i ≤ d then
    algebraMap k E (R.start i) * primaryAux a R P U T (d - (P j - P i)).toNat
      (d - (P j - P i)).toNat i j * algebraMap k E (R.term j) else 0

omit [LinearOrder ι] [WellFoundedLT ι] [DecidableEq ι] [DecidableEq σ] in
/-- The expression at loss `L` lies in any subring containing `k`, the letter values and the entries
of `T`. -/
theorem primaryAux_mem (S : Subring E) (R : LinRep k (ι × Bool) σ) (P : σ → ℤ)
    {U : ι × Bool → E} {T : Matrix σ σ E} (hU : ∀ ℓ, U ℓ ∈ S) (hT : ∀ i j, T i j ∈ S)
    (hk : ∀ c, algebraMap k E c ∈ S) (n L : ℕ) (i j : σ) : primaryAux a R P U T n L i j ∈ S := by
  induction n generalizing L i j with
  | zero =>
    simp only [primaryAux]
    split_ifs
    · exact hT i j
    · exact S.zero_mem
  | succ n ih =>
    simp only [primaryAux, Matrix.add_apply, Matrix.of_apply]
    refine S.add_mem ?_ (S.sum_mem fun s _ => S.sum_mem fun ℓ _ => S.sum_mem fun t _ => ?_)
    · split_ifs
      · exact hT i j
      · exact S.zero_mem
    · split_ifs
      · exact S.mul_mem (S.mul_mem (S.mul_mem (hT i s) (hU ℓ)) (hk _)) (ih _ t j)
      · exact S.zero_mem

omit [LinearOrder ι] [WellFoundedLT ι] [DecidableEq ι] [DecidableEq σ] in
/-- The expression lies in any subring containing `k`, the letter values and the entries of
`T`. -/
theorem primaryExpr_mem (S : Subring E) (R : LinRep k (ι × Bool) σ) (P : σ → ℤ)
    {U : ι × Bool → E} {T : Matrix σ σ E} (hU : ∀ ℓ, U ℓ ∈ S) (hT : ∀ i j, T i j ∈ S)
    (hk : ∀ c, algebraMap k E c ∈ S) (d : ℤ) : primaryExpr a R P U T d ∈ S := by
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  split_ifs
  · exact S.mul_mem (S.mul_mem (hk _) (primaryAux_mem S R P hU hT hk _ _ i j)) (hk _)
  · exact S.zero_mem

end Expr

/-- If `Z (I - (X⁰ + X⁺)) = I` and `T (I - X⁰) = I` over a division ring, then
`Z = T + T X⁺ Z`. -/
theorem eq_add_mul_of_inv {D : Type*} [DivisionRing D] {Z T X₀ X₁ : Matrix σ σ D}
    (hZ : Z * (1 - (X₀ + X₁)) = 1) (hT : T * (1 - X₀) = 1) : Z = T + T * X₁ * Z := by
  have hZ' := (entries_mem_of_mul_eq_one ⊤ (fun _ _ => Subfield.mem_top _) hZ).2
  calc Z = T * (1 - X₀) * Z := by rw [hT, Matrix.one_mul]
    _ = T * ((1 - (X₀ + X₁)) * Z + X₁ * Z) := by
        rw [Matrix.mul_assoc, ← Matrix.add_mul]; congr 2; abel
    _ = T + T * X₁ * Z := by rw [hZ', Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]

end SkewFields
