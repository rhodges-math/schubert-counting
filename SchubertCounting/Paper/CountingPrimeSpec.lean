module

public import SchubertCounting.Paper.CountingPrimeEquiv
public import SchubertCounting.Paper.CountingPrimeSelect
public import SchubertCounting.Paper.CountingMembershipCode

/-!
# The test at one prime (what we need from a prime field)

The test at one prime is a function `g` on bit strings. Its input is the codes of the triple and
of the label paired with the prime `p₀` in unary; its output `o`
is read as follows:
* `primeKept o`: the first bit; the prime is discarded when it is `false`;
* `primeOrd o = a - b`: the order `δ_{p₀}`, for the numbers `a`, `b` in binary in `pair a b`;
* `primeNz o t`: bit `t` of the last field, saying whether `C^{(p₀)}_{e, j(e)} ≠ 0` for the
  position `e` of index `t` (the acceptance rule of the selection of primes reads only these
  entries).

`PrimeTestSpec g` states the soundness and completeness of the test at one prime for the integer
costs (`primeDelta` is `Δ(π)`, `primeNum` are the scaled Cramer numerators
`𝒩 = E_0 adj(H) I_J diag(t_j)`, `primeCols` the prescribed columns):
(i) at a retained prime, `Δ ≢ 0` with order `δ_{p₀}`, `𝒩` has no terms below `δ_{p₀}` and is
`([π^{δ_{p₀}}] Δ) C^{(p₀)}` there, the anchor rows of `C^{(p₀)}` form the identity and
`C^{(p₀)}_{ej} = 0` for `j ≠ j(e)`;
(ii) for a consistent label, every prime at which the leading coefficient of `Δ` survives is
retained. `PrimeTestInFP` asks for such a `g` in `FP`.
-/

@[expose] public section

namespace Counting

open Complexity Encodings BruhatIntervals.TypeA

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z))

/-- `Δ(π)`: the scalar determinant at the integer costs. -/
noncomputable def primeDelta : ℤ →₀ ℤ := scalarDelta a a' z L (qCost (sqSize a' z) L)

/-- The scaled Cramer numerators at the integer costs. -/
noncomputable def primeNum (i : LowerPos n × AllowedPos z) : ℤ →₀ ℤ :=
  scaledNum a a' z L (qCost (sqSize a' z) L) (tCost (sqSize a' z) L) i.1 i.2

/-- The prescribed columns: the column of `j(e)` in row `e`. -/
def primeCols (i : LowerPos n × AllowedPos z) : Prop := anchorRows z L i.2 = L.anchor i.1

variable {a a' z L}

/-- **Consistency in the form used by the selection.** -/
theorem isConsistent_iff_absConsistent (hL : L.IsLabel z) (hn : 0 < n) :
    IsConsistent a a' z stdWeight L ↔
      AbsConsistent (primeDelta a a' z L) (primeNum a a' z L) (primeCols a a' z L) := by
  rw [isConsistent_iff_costConsistent hL hn, CostConsistent, AbsConsistent]
  simp only [primeDelta, primeNum, Prod.forall]
  rfl

/-- Whether the prime is retained. -/
def primeKept (o : List Bool) : Prop := o.headD false = true

/-- The order returned: `a - b` for `pair a b` in the second field. -/
def primeOrd (o : List Bool) : ℤ :=
  (Nat.fromBitsLE (pairFst (pairFst o.tail)) : ℤ) - Nat.fromBitsLE (pairSnd (pairFst o.tail))

/-- Whether the returned entry `C_{e, j(e)}` is nonzero, for the position of index `t`. -/
def primeNz (o : List Bool) (t : ℕ) : Prop := (pairSnd o.tail).getD t false = true

/-- The output at a retained prime has the properties of the soundness part (i). -/
def PrimeSound (hL : L.IsLabel z) (p : ℕ) (o : List Bool) : Prop :=
  ∃ C : LowerPos n × AllowedPos z → ZMod p,
    PrimeSoundAbs p (primeDelta a a' z L) (primeNum a a' z L) (primeCols a a' z L)
      (primeOrd o) C ∧
    (∀ e, L.anchor e = e → C (e, labelCol hL e) = 1) ∧
    ∀ e, (primeNz o (posIdx n e) ↔ C (e, labelCol hL e) ≠ 0)

/-- **The test at one prime** `g`: parts (i) and (ii), for every triple of rank at least two, every
label satisfying Definition 2.38 and every prime. -/
def PrimeTestSpec (g : List Bool → List Bool) : Prop :=
  ∀ (n : ℕ) (u v w : Equiv.Perm (Fin n)), 2 ≤ n →
    (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v →
    (permutationCoxeterSystem n).BruhatLE u w → (permutationCoxeterSystem n).BruhatLE v w →
    ∀ (j : LowerPos n → LowerPos n)
      (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
        (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
      (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w)) (p : ℕ), p.Prime →
      (primeKept (g (pair (pair (tripleCode u v w) (labelCode j E)) (List.replicate p true))) →
        PrimeSound hL p (g (pair (pair (tripleCode u v w) (labelCode j E))
          (List.replicate p true)))) ∧
      (IsConsistent (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) stdWeight
          (Label.ofData j E) →
        ∀ δ, IsLowOrd (primeDelta (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)
          (Label.ofData j E)) δ →
        ¬ (p : ℤ) ∣ primeDelta (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)
          (Label.ofData j E) δ →
        primeKept (g (pair (pair (tripleCode u v w) (labelCode j E)) (List.replicate p true))))

/-- **The test at one prime**: a deterministic polynomial-time test at one prime (in `FP`) with
parts (i) and (ii). -/
def PrimeTestInFP : Prop := ∃ g ∈ FP, PrimeTestSpec g

end Counting
