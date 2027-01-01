module

public import SchubertCounting.Paper.CountingVectorsCostsInt
public import SchubertCounting.Paper.CountingLatticeSquareLabel

/-!
# The integer costs of the variables

For a label `L` with values `W` (2.37) at the weights `ω` (6.18) and `δ = |det 𝓔|`, the vectors
`δ W_i` and `δ ω_e` are integral (Cramer's rule). With `s` the size of the square `H`
(`sqSize`), `L = 20 (s + 1) (n + 1)^4` (`costRange`), `C₀` the largest absolute component of
these vectors (`digitMax`, at least one) and `R = 2 N L C₀ + 3` (`costRadix`), the **cost** of a
variable is its integer vector read in radix `R` (`qCost` for `q_i`, `tCost` for `t_e`).
* `qCost_cast`, `tCost_cast`: the costs are `δ` times the readings of the values;
* `monoWt_qCost`: the cost of a monomial is `δ` times the reading of its value;
* `muWt_qCost`: **the cost of `μ_e` is the cost of `t_e`**, since `ν μ_e = ω_e`;
* `intDigits_costDiff`, `two_mul_costDiff_lt`: a difference of two monomial values with
  exponents in `[0, m]`, plus two weights, has digits at most `(ℓ(w) m + 2) C₀ ≤ N L C₀`, so
  the leading nonzero digit determines the sign (`costDiff_lt_iff`, `costDiff_eq_iff`).
-/

@[expose] public section

namespace Counting

open MvPolynomial

variable {n : ℕ}

/-- **The size `s` of the square `H`** of the square system. -/
noncomputable def sqSize (a' z : Equiv.Perm (Fin n)) : ℕ :=
  Fintype.card ((chartCols a' z).InitIdx ⊕ (chartCols a' z).NewIdx)

/-- **The cost range `L = 20 (s + 1) (n + 1)^4`.** -/
def costRange (n s : ℕ) : ℕ := 20 * (s + 1) * (n + 1) ^ 4

variable {d : ℕ}

/-- The integer components `δ W_{i,t}` of the scaled values (2.37). -/
noncomputable def valDigit (L : Label n d) (i : Fin d) (t : Fin (numLower n)) : ℤ :=
  ⌊(L.weight : ℚ) * L.values stdWeight i t⌋

/-- The largest absolute component of the vectors `δ W_i`. -/
noncomputable def digitSup (L : Label n d) : ℕ :=
  Finset.univ.sup fun p : Fin d × Fin (numLower n) => (valDigit L p.1 p.2).natAbs

/-- **`C₀`**: the largest absolute component of the integer vectors `δ W_i` and `δ ω_e` (whose
components are `0` and `δ`), at least one. -/
noncomputable def digitMax (L : Label n d) : ℕ := max 1 (max L.weight (digitSup L))

/-- **The cost radix `R = 2 N L C₀ + 3`.** -/
noncomputable def costRadix (s : ℕ) (L : Label n d) : ℤ :=
  2 * numLower n * costRange n s * digitMax L + 3

/-- **The cost of `q_i`**: the integer vector `δ W_i` read in radix `R`. -/
noncomputable def qCost (s : ℕ) (L : Label n d) (i : Fin d) : ℤ :=
  ⌊(L.weight : ℚ) * radixRead (costRadix s L) (L.values stdWeight i)⌋

/-- **The cost of `t_e`**: the integer vector `δ ω_e` read in radix `R`. -/
noncomputable def tCost (s : ℕ) (L : Label n d) (e : LowerPos n) : ℤ :=
  ⌊(L.weight : ℚ) * radixRead (costRadix s L) (stdWeight e)⌋

variable {z : Equiv.Perm (Fin n)} {L : Label n d} (s : ℕ)

/-- `δ ≤ C₀`. -/
theorem weight_le_digitMax : L.weight ≤ digitMax L :=
  le_max_of_le_right (le_max_left _ _)

/-- `1 ≤ C₀`. -/
theorem one_le_digitMax : 1 ≤ digitMax L := le_max_left _ _

/-- `|δ W_{i,t}| ≤ C₀`. -/
theorem natAbs_valDigit_le (i : Fin d) (t : Fin (numLower n)) :
    (valDigit L i t).natAbs ≤ digitMax L := by
  have h := Finset.le_sup (s := (Finset.univ : Finset (Fin d × Fin (numLower n))))
    (f := fun p : Fin d × Fin (numLower n) => (valDigit L p.1 p.2).natAbs)
    (Finset.mem_univ (i, t))
  have h2 : digitSup L ≤ digitMax L := le_max_of_le_right (le_max_right _ _)
  exact h.trans h2

/-- **The components of `δ W_i`** are integers of absolute value at most `C₀`. -/
theorem intDigits_values_digitMax (hL : L.IsLabel z) (hn : 0 < n) (i : Fin d) :
    IntDigits (L.weight : ℤ) (digitMax L) (L.values stdWeight i) := fun t => by
  obtain ⟨c, hc, -⟩ := intDigits_values hL hn i t
  refine ⟨c, hc, ?_⟩
  have hc' : (L.weight : ℚ) * L.values stdWeight i t = c := by
    rw [← hc]; push_cast; ring
  have hv : valDigit L i t = c := by
    unfold valDigit
    rw [hc', Int.floor_intCast]
  have h1 := natAbs_valDigit_le (L := L) i t
  rw [hv] at h1
  have h2 : ((c.natAbs : ℕ) : ℤ) ≤ (digitMax L : ℤ) := Nat.cast_le.2 h1
  rw [Int.abs_eq_natAbs]
  exact h2

/-- The components of `δ ω_e` are `0` and `δ ≤ C₀`. -/
theorem intDigits_stdWeight_digitMax (e : LowerPos n) :
    IntDigits (L.weight : ℤ) (digitMax L) (stdWeight e) :=
  (intDigits_stdWeight (Int.natCast_nonneg L.weight) e).mono (by
    exact_mod_cast (weight_le_digitMax (L := L)))

/-- `δ W_i` read in radix `R` is the integer `qCost s L i`. -/
theorem qCost_cast (hL : L.IsLabel z) (hn : 0 < n) (i : Fin d) :
    (qCost s L i : ℚ) = L.weight * radixRead (costRadix s L) (L.values stdWeight i) := by
  obtain ⟨k, hk⟩ := (intDigits_values_digitMax hL hn i).exists_int (costRadix s L)
  rw [Int.cast_natCast] at hk
  rw [qCost, hk, Int.floor_intCast]

/-- `δ ω_e` read in radix `R` is the integer `tCost s L e`. -/
theorem tCost_cast (e : LowerPos n) :
    (tCost s L e : ℚ) = L.weight * radixRead (costRadix s L) (stdWeight e) := by
  obtain ⟨k, hk⟩ := (intDigits_stdWeight_digitMax (L := L) e).exists_int (costRadix s L)
  rw [Int.cast_natCast] at hk
  rw [tCost, hk, Int.floor_intCast]

variable {a a' : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)}

/-- **The cost of a monomial** is `δ` times the reading of its value. -/
theorem monoWt_qCost (hL : L.IsLabel z) (hn : 0 < n) (m : Fin (numParams a a' z) →₀ ℕ) :
    ((monoWt a a' z (qCost s L) m : ℤ) : ℚ) =
      L.weight * radixRead (costRadix s L) (expVal (L.values stdWeight) m) := by
  rw [expVal_eq_rowVal, radixRead_rowVal, monoWt, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, qCost_cast s hL hn]
  ring

/-- **The cost of `μ_e = t_{j(e)} q^{α_e}` is the cost of `t_e`**, since `ν μ_e = ω_e`. -/
theorem muWt_qCost (hL : L.IsLabel z) (hn : 0 < n) :
    muWt a a' z L (qCost s L) (tCost s L) = tCost s L := by
  funext e
  have h : ((muWt a a' z L (qCost s L) (tCost s L) e : ℤ) : ℚ) = (tCost s L e : ℚ) := by
    rw [muWt, tCost_cast, ← monoVal_eq hL stdWeight e, monoVal, map_add, radixRead_rowVal]
    push_cast
    rw [tCost_cast, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, Int.cast_mul, qCost_cast s hL hn]
    ring
  exact_mod_cast h

/-- The digit bound `(ℓ(w) m + 2) C₀` of the compared differences. -/
noncomputable def costDiff (a a' z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z)) : ℤ :=
  ((numParams a a' z : ℤ) * Fintype.card (AllowedPos z) + 2) * digitMax L

/-- **The digits of a difference of monomial values** with exponents in `[0, m]`, plus the
difference of two weights `ω_e`. -/
theorem intDigits_costDiff (hL : L.IsLabel z) (hn : 0 < n) {k k' : Fin (numParams a a' z) →₀ ℕ}
    (hk : ∀ i, k i ≤ Fintype.card (AllowedPos z)) (hk' : ∀ i, k' i ≤ Fintype.card (AllowedPos z))
    (x y : LowerPos n) :
    IntDigits (L.weight : ℤ) (costDiff a a' z L)
      (expVal (L.values stdWeight) k' + stdWeight x - stdWeight y -
        expVal (L.values stdWeight) k) := by
  have e : expVal (L.values stdWeight) k' + stdWeight x - stdWeight y -
      expVal (L.values stdWeight) k =
      (∑ i, (((k' i : ℤ) - k i : ℤ) : ℚ) • L.values stdWeight i) +
        (stdWeight x - stdWeight y) := by
    simp only [expVal, Int.cast_sub, Int.cast_natCast, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [e]
  have hC : (0 : ℤ) ≤ digitMax L := Int.natCast_nonneg _
  have h1 := intDigits_sum Finset.univ _ (fun i => |(k' i : ℤ) - k i| * digitMax L)
    fun i _ => (intDigits_values_digitMax hL hn i).zsmul ((k' i : ℤ) - k i)
  have h2 := (intDigits_stdWeight_digitMax (L := L) x).sub (intDigits_stdWeight_digitMax y)
  refine (h1.add h2).mono ?_
  have hb : ∀ i, |(k' i : ℤ) - k i| ≤ Fintype.card (AllowedPos z) := fun i => by
    have b1 : ((k i : ℕ) : ℤ) ≤ Fintype.card (AllowedPos z) := by exact_mod_cast hk i
    have b2 : ((k' i : ℕ) : ℤ) ≤ Fintype.card (AllowedPos z) := by exact_mod_cast hk' i
    rw [abs_sub_le_iff]
    constructor <;> linarith [Int.natCast_nonneg (k i), Int.natCast_nonneg (k' i)]
  calc ∑ i, |(k' i : ℤ) - k i| * (digitMax L : ℤ) + ((digitMax L : ℤ) + digitMax L)
      ≤ ∑ _i : Fin (numParams a a' z), (Fintype.card (AllowedPos z) : ℤ) * digitMax L +
          2 * digitMax L := by
        gcongr with i
        · exact hb i
        · linarith
    _ = costDiff a a' z L := by simp [costDiff]; ring

/-- `N ≤ (n + 1)^2`. -/
theorem numLower_le_sq (n : ℕ) : numLower n ≤ (n + 1) ^ 2 := by
  have h : numLower n ≤ Fintype.card (Fin n × Fin n) :=
    Fintype.card_le_of_injective (fun e : LowerPos n => e.1) Subtype.val_injective
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  nlinarith

/-- **The radix is large enough**: `2 (ℓ(w) m + 2) C₀ < R`. -/
theorem two_mul_costDiff_lt (hL : L.IsLabel z) (hn : 0 < n) :
    2 * costDiff a a' z L < costRadix s L := by
  have hd : numParams a a' z ≤ numLower n := le_numLower hL
  have hm : Fintype.card (AllowedPos z) ≤ numLower n := card_allowedPos_le z
  have hN := numLower_le_sq n
  have hL4 : numLower n * numLower n + 2 ≤ costRange n s := by
    have h1 : numLower n * numLower n ≤ (n + 1) ^ 4 := by
      calc numLower n * numLower n ≤ (n + 1) ^ 2 * (n + 1) ^ 2 := Nat.mul_le_mul hN hN
        _ = (n + 1) ^ 4 := by ring
    have h2 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    unfold costRange
    nlinarith
  have hkey : numParams a a' z * Fintype.card (AllowedPos z) + 2 ≤
      numLower n * costRange n s := by
    have h3 : numParams a a' z * Fintype.card (AllowedPos z) ≤ numLower n * numLower n :=
      Nat.mul_le_mul hd hm
    have h4 := one_le_numLower hn
    have h5 : costRange n s ≤ numLower n * costRange n s := Nat.le_mul_of_pos_left _ h4
    omega
  have hkey' : ((numParams a a' z : ℤ) * Fintype.card (AllowedPos z) + 2) ≤
      (numLower n : ℤ) * costRange n s := by exact_mod_cast hkey
  have hC : (0 : ℤ) ≤ digitMax L := Int.natCast_nonneg _
  unfold costDiff costRadix
  nlinarith [mul_le_mul_of_nonneg_right hkey' hC]

/-- **Strict comparisons are preserved** by the costs. -/
theorem costDiff_lt_iff (hL : L.IsLabel z) (hn : 0 < n) {u v : Fin (numLower n) → ℚ}
    (h : IntDigits (L.weight : ℤ) (costDiff a a' z L) (v - u)) :
    (L.weight : ℚ) * radixRead (costRadix s L) u < L.weight * radixRead (costRadix s L) v ↔
      toLex u < toLex v := by
  have hw : (0 : ℚ) < L.weight := by exact_mod_cast (one_le_weight hL).trans_lt' zero_lt_one
  rw [mul_lt_mul_iff_of_pos_left hw]
  have hC : (0 : ℤ) ≤ costDiff a a' z L := by
    unfold costDiff; exact mul_nonneg (by positivity) (Int.natCast_nonneg _)
  exact radixRead_lt_iff (two_mul_costDiff_lt s hL hn) hC (by linarith [one_le_weight hL]) h

/-- **Equalities are preserved** by the costs. -/
theorem costDiff_eq_iff (hL : L.IsLabel z) (hn : 0 < n) {u v : Fin (numLower n) → ℚ}
    (h : IntDigits (L.weight : ℤ) (costDiff a a' z L) (v - u)) :
    (L.weight : ℚ) * radixRead (costRadix s L) u = L.weight * radixRead (costRadix s L) v ↔
      u = v := by
  have hw : (L.weight : ℚ) ≠ 0 := by
    exact_mod_cast ((one_le_weight hL).trans_lt' zero_lt_one).ne'
  rw [mul_right_inj' hw]
  have hC : (0 : ℤ) ≤ costDiff a a' z L := by
    unfold costDiff; exact mul_nonneg (by positivity) (Int.natCast_nonneg _)
  exact radixRead_eq_iff (two_mul_costDiff_lt s hL hn) hC (by linarith [one_le_weight hL]) h

end Counting
