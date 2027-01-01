module

public import SchubertCounting.Paper.CountingVectorsCostData
public import SchubertCounting.Paper.CountingVectorsMinors

/-!
# Comparisons on the generating points

For every label `L`, with `W` the values (2.37) at the weights `ω` (6.18) and `W*`, `Ω` their
readings in the radix `R`:
* `commonVal L p = k W* - χ Ω` on a generating point `p = (k, χ)`; it is the
  reading of `k W - χ ω` (`commonVal_eq`);
* the difference of the objectives at two generating points has, after multiplication by
  `δ = |det 𝓔|`, integer digits of absolute value at most `(N^2 + N) C` (`intDigits_pointVal_sub`);
* **Comparisons** (`commonVal_le_iff`, `commonVal_eq_iff`): replacing `W, ω` by `W*, Ω` preserves
  all comparisons between the values of `kW - χω` on the generating points.
-/

@[expose] public section

namespace Counting

variable {n d : ℕ}

/-- **The objective `k W* - χ Ω`** on an integer point `(k, χ)`. -/
noncomputable def commonVal (L : Label n d) (p : (Fin d → ℤ) × (LowerPos n → ℤ)) : ℚ :=
  ∑ i, (p.1 i : ℚ) * commonValues L i - ∑ e, (p.2 e : ℚ) * commonCost n e

/-- `k W* - χ Ω` is the reading of `k W - χ ω`. -/
theorem commonVal_eq (L : Label n d) (p : (Fin d → ℤ) × (LowerPos n → ℤ)) :
    commonVal L p = radixRead (vecRadix n) (pointVal (L.values stdWeight) stdWeight p) := by
  rw [pointVal, map_sub, radixRead_rowVal, map_sum]
  simp [commonVal, commonValues, commonCost, map_smul]

variable {a a' z : Equiv.Perm (Fin n)}

/-- The `χ`-coordinates of a generating point are `0` or `1`. -/
theorem minorPoints_chi {p : (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)}
    (hp : p ∈ minorPoints a a' z) (e : LowerPos n) : p.2 e = 0 ∨ p.2 e = 1 := by
  obtain ⟨r, -, k, -, rfl⟩ := (mem_minorPoints a a' z).1 hp
  exact indicator_mem _ e

variable {L : Label n (numParams a a' z)}

/-- **The digits of a difference of objectives** at two generating points. -/
theorem intDigits_pointVal_sub (hL : L.IsLabel z) (hn : 0 < n)
    {p p' : (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)} (hp : p ∈ minorPoints a a' z)
    (hp' : p' ∈ minorPoints a a' z) :
    IntDigits (L.weight : ℤ) (diffBound n) (pointVal (L.values stdWeight) stdWeight p' -
      pointVal (L.values stdWeight) stdWeight p) := by
  have e : pointVal (L.values stdWeight) stdWeight p' - pointVal (L.values stdWeight) stdWeight p
      = rowVal (L.values stdWeight) (p'.1 - p.1) -
        ∑ e, (((p'.2 - p.2) e : ℤ) : ℚ) • stdWeight e := by
    simp only [pointVal, rowVal, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [e]
  have hm : (Fintype.card (AllowedPos z) : ℤ) ≤ numLower n := by
    exact_mod_cast card_allowedPos_le z
  have h1 := intDigits_rowVal hL hn (M := numLower n) (p'.1 - p.1) fun i => by
    have b1 := minorPoints_bound a a' z hp i
    have b2 := minorPoints_bound a a' z hp' i
    rw [Pi.sub_apply, abs_sub_le_iff]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have h2 := intDigits_chi hL hn (p'.2 - p.2) fun e => by
    rw [Pi.sub_apply]
    rcases minorPoints_chi hp e with h | h <;> rcases minorPoints_chi hp' e with h' | h' <;>
      simp [h, h']
  refine (h1.sub h2).mono ?_
  have hd : ((numParams a a' z : ℕ) : ℤ) ≤ numLower n := by exact_mod_cast le_numLower hL
  have hC := digitBound_nonneg (n := n)
  have hN : (0 : ℤ) ≤ numLower n := by positivity
  rw [diffBound]
  nlinarith [mul_le_mul_of_nonneg_right hd (mul_nonneg hN hC)]

/-- **Equalities on the generating points** are preserved by the common costs. -/
theorem commonVal_eq_iff (hL : L.IsLabel z) (hn : 0 < n)
    {p p' : (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)} (hp : p ∈ minorPoints a a' z)
    (hp' : p' ∈ minorPoints a a' z) :
    commonVal L p = commonVal L p' ↔ pointVal (L.values stdWeight) stdWeight p =
      pointVal (L.values stdWeight) stdWeight p' := by
  rw [commonVal_eq, commonVal_eq]
  exact radixRead_eq_iff (two_diffBound_lt hn) diffBound_nonneg
    (by linarith [one_le_weight hL]) (intDigits_pointVal_sub hL hn hp hp')

/-- **Weak comparisons on the generating points** are preserved by the common costs. -/
theorem commonVal_le_iff (hL : L.IsLabel z) (hn : 0 < n)
    {p p' : (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)} (hp : p ∈ minorPoints a a' z)
    (hp' : p' ∈ minorPoints a a' z) :
    commonVal L p ≤ commonVal L p' ↔ toLex (pointVal (L.values stdWeight) stdWeight p) ≤
      toLex (pointVal (L.values stdWeight) stdWeight p') := by
  rw [commonVal_eq, commonVal_eq]
  exact radixRead_le_iff (two_diffBound_lt hn) diffBound_nonneg
    (by linarith [one_le_weight hL]) (intDigits_pointVal_sub hL hn hp hp')

end Counting
