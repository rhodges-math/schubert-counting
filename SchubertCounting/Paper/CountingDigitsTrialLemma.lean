module

public import SchubertCounting.Paper.CountingDigitsTrialConj
public import SchubertCounting.Paper.CountingDigitsStrict

/-!
# The range in trial coordinates

The steps of the proof of the range bound in trial coordinates, over a division ring `D`:

* upper inclusions: the least pair in trial coordinates is `(V_{s-1}, R_{s-1})` of the lattice
  iteration `R_0 = Σ𝒪^s`, `V_l = ∑_{i,j} K_{ij} R_l`, `R_{l+1} = R_0 + ∑_f A_f V_l` for
  the trial data `M_f`, `Σ_0` and `M(Y)⁻¹`; with `|d' - md| ≤ B`, `h ≤ s + 1`, `B₁ = (s+1)²B` the
  entries of `M(Y)⁻¹` have order at least `-B₁` and both lattices lie in `π^{-2sB₁}𝒪^s`
  (`trial_upper`);
* reverse inclusions: the basis at the intermediate costs, in the trial coordinates of the reverse
  step, lies in that step's range, so its entries have order at least `-2sB₁`
  (`isOrdGe_of_latOf_subset`); changing the weight in the middle factor lowers every finite order
  by at most `B` (`isOrdGe_of_ord_drop`, `ordZ_piPow_mul_mul_piPow`); the result `T` takes trial
  coordinates to coordinates in the new canonical basis, so `π^{B₂}𝒪^s` lies in the lattice
  (`piLat_subset_of_coords`);
* **The trial range** (`trialRange`): `π^{B₂}𝒪^s ⊆ Ṽ, R̃ ⊆ π^{-B₂}𝒪^s` with `B₂ = (2s+1)B₁`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] {s h : ℕ} {ι : Type*}

/-- **Upper inclusions of the trial range.** Let all entries of `Σ_0`, of the `M_f` and of the
square `M(Y)` have order at least `-B`, `orddet M(Y) = h δ` with `|δ| ≤ B` and `h ≤ s + 1`, and
`Hi M(Y) = 1`. Then the lattices `R_{s-1}`, `V_{s-1}` of the iteration lie in `π^{-2sB₁}𝒪^s` with
`B₁ = (s+1)²B`. -/
theorem trial_upper {M : ι → Matrix (Fin s) (Fin s) (Laur D)} {S0 : Matrix (Fin s) (Fin s) (Laur D)}
    {MY Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D)} {B δ : ℤ} (hδ : |δ| ≤ B)
    (hh : h ≤ s + 1) (hS : IsOrdGe S0 (-B)) (hM : ∀ f, IsOrdGe (M f) (-B))
    (hMY : IsOrdGe MY (-B)) (hdet : IsOrdDet MY (h * δ)) (hi : Hi * MY = 1) :
    genPairR M S0 Hi (s - 1) ⊆ piLat s (-(2 * s * ((s + 1) ^ 2 * B))) ∧
      genPairV M S0 Hi (s - 1) ⊆ piLat s (-(2 * s * ((s + 1) ^ 2 * B))) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg δ) hδ
  have hHi : IsOrdGe Hi (-((s + 1) ^ 2 * B)) := by
    refine isOrdGe_inv_of_scale hB hMY hdet hi ?_
    have := trial_inv_count (s := s) hδ hh
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  have hB₁ : B ≤ (s + 1) ^ 2 * B := by
    nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ (s : ℤ) ^ 2 + 2 * s) hB]
  exact genPair_bound_last hB hB₁ hS hM hHi

/-- The columns of a basis whose lattice lies in `π^{-b}𝒪^s` have entries of order at least
`-b`. -/
theorem isOrdGe_of_latOf_subset {G : Matrix (Fin s) (Fin s) (Laur D)} {b : ℤ}
    (hG : latOf G ⊆ piLat s (-b)) : IsOrdGe G (-b) := by
  intro i j
  rw [neg_neg]
  have hx : G *ᵥ Pi.single j 1 ∈ latOf G := ⟨Pi.single j 1, fun c => by
    by_cases hc : c = j
    · subst hc; rw [Pi.single_eq_same]; exact isIntL_one
    · rw [Pi.single_eq_of_ne hc]; exact isIntL_zero, rfl⟩
  have := (mem_piLat_iff_int.1 (hG hx)) i
  rwa [neg_neg, mulVec_single_apply, mul_one] at this

/-- The order of `π^p y π^q` is `p + ord y + q`. -/
theorem ordZ_piPow_mul_mul_piPow {y : Laur D} (hy : y ≠ 0) (p q : ℤ) :
    ordZ (piPow p * y * piPow q) = p + ordZ y + q := by
  have h1 : piPow p * y ≠ 0 := mul_ne_zero (piPow_ne_zero' p) hy
  rw [(ordZ_mul h1 (piPow_ne_zero' q)).1, (ordZ_mul (piPow_ne_zero' p) hy).1, ordZ_piPow,
    ordZ_piPow]

/-- **Lowering orders entrywise**: if every nonzero entry of `X'` sits over a nonzero entry of `X`
whose order is at most `B` larger, and all entries of `X` have order at least `c`, then all
entries of `X'` have order at least `c - B`. -/
theorem isOrdGe_of_ord_drop {m n : Type*} {X X' : Matrix m n (Laur D)} {c B : ℤ}
    (hX : IsOrdGe X c)
    (hd : ∀ i j, X' i j ≠ 0 → X i j ≠ 0 ∧ ordZ (X i j) - B ≤ ordZ (X' i j)) :
    IsOrdGe X' (c - B) := by
  intro i j
  by_cases h0 : X' i j = 0
  · rw [h0, mul_zero]; exact isIntL_zero
  obtain ⟨hx0, hle⟩ := hd i j h0
  have h1 := (isIntL_iff_ordZ (mul_ne_zero (piPow_ne_zero' _) hx0)).1 (hX i j)
  rw [(ordZ_mul (piPow_ne_zero' _) hx0).1, ordZ_piPow] at h1
  rw [isIntL_iff_ordZ (mul_ne_zero (piPow_ne_zero' _) h0), (ordZ_mul (piPow_ne_zero' _) h0).1,
    ordZ_piPow]
  linarith

/-- **Coordinates in the new basis**: if `G T = 1` and all entries of `T` have order at least
`-b`, then `π^{b}𝒪^s ⊆ latOf G`. -/
theorem piLat_subset_of_coords {G T : Matrix (Fin s) (Fin s) (Laur D)} {b : ℤ} (hGT : G * T = 1)
    (hT : IsOrdGe T (-b)) : piLat s b ⊆ latOf G := by
  intro x hx
  have hTx := mulVec_mem_piLat_of hT (c := -b) (by rwa [neg_neg])
  rw [neg_add_cancel, neg_zero, mem_piLat_iff_int] at hTx
  refine ⟨T *ᵥ x, fun i => by simpa [piPow_zero] using hTx i, ?_⟩
  rw [mulVec_mulVec, hGT, one_mulVec]

/-- **The trial range**, for one side. Let `W = latOf G` be a lattice in trial
coordinates.
* Upper: `W ⊆ π^{-2sB₁}𝒪^s` (`trial_upper`).
* Lower: `G T = 1`, where `T` is obtained from the basis `G_m` of the intermediate least lattice
  in the trial coordinates of the reverse step, whose lattice lies in `π^{-2sB₁}𝒪^s`, by changing
  the weight in the middle factor, which lowers every finite order by at most `B`.
With `B₂ = (2s+1)B₁` and `B ≤ B₁`, `π^{B₂}𝒪^s ⊆ W ⊆ π^{-B₂}𝒪^s`. -/
theorem trialRange {G T Gm : Matrix (Fin s) (Fin s) (Laur D)} {B B₁ : ℤ} (hB : 0 ≤ B)
    (hB₁ : B ≤ B₁) (hup : latOf G ⊆ piLat s (-(2 * s * B₁))) (hGT : G * T = 1)
    (hGm : latOf Gm ⊆ piLat s (-(2 * s * B₁)))
    (hd : ∀ i j, T i j ≠ 0 → Gm i j ≠ 0 ∧ ordZ (Gm i j) - B ≤ ordZ (T i j)) :
    piLat s ((2 * s + 1) * B₁) ⊆ latOf G ∧ latOf G ⊆ piLat s (-((2 * s + 1) * B₁)) := by
  have hB1 : 0 ≤ B₁ := hB.trans hB₁
  refine ⟨?_, hup.trans (piLat_anti (by nlinarith))⟩
  have hT : IsOrdGe T (-(2 * s * B₁ + B)) := by
    have := isOrdGe_of_ord_drop (isOrdGe_of_latOf_subset hGm) hd
    rwa [show -(2 * (s : ℤ) * B₁) - B = -(2 * s * B₁ + B) by ring] at this
  exact (piLat_anti (by linarith)).trans (piLat_subset_of_coords hGT hT)

end Counting
