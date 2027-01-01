module

public import SchubertCounting.Paper.CountingPrimeOut
public import SchubertCounting.Paper.CountingPrimeDescShear
public import SchubertCounting.Paper.CountingPrimeComplete
public import SchubertCounting.Paper.CountingConsistencyTestFPBase

/-!
# The test at one prime (statement of its parts)

The test at one prime runs the lattice optimizer and the leading-data test on the data at one
prime, then reads the result at `θ = 0`:

* `Counting.primeIn`: the input `((w, label), 1^{p₀})`;
* `Counting.InputOK`: a polynomial-time map from the input to the
  input of the leading-data test for the data at one prime at the integer costs (the entries
  from `X` have polynomial-size acyclic descriptions), with the anchor coordinates
  in the column order of `M` (`Counting.allowedRank`), the positions in order, the high exponent
  `g_*`, and a width fitting every cost;
* `Counting.PrimeReadFP`: a polynomial-time reading of the output of the leading-data test
  (`Counting.readOut`, at `θ = 0`);
* `Counting.primeTest`: discard unless the lattice optimizer finds a full substitution, the
  leading-data test passes and the reading passes; otherwise return `δ_{p₀}` (from the lattice
  optimizer) and the bits of the reading.
-/

@[expose] public section

namespace Counting

open Complexity LinearProgramming Polynomial BruhatIntervals.TypeA

variable {n : ℕ}

/-- The rank of an allowed position in the column order of `M`. -/
noncomputable def allowedRank {z : Equiv.Perm (Fin n)} (f : AllowedPos z) : ℕ :=
  (Fintype.orderIsoFinOfCardEq (AllowedPos z) rfl).symm f

/-- The input of the test at one prime: the codes of the triple and of the label, and `p₀` in
unary. -/
noncomputable def primeIn (u v w : Equiv.Perm (Fin n)) (j : LowerPos n → LowerPos n) {d : ℕ}
    (E : Matrix (Fin d) (Fin d) ℤ) (p : ℕ) : List Bool :=
  pair (pair (tripleCode u v w) (labelCode j E)) (List.replicate p true)

/-- The data at one prime at the integer costs `qCost`, `tCost`. -/
noncomputable abbrev primeDataQ {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))
    (p : ℕ) [Fact p.Prime] {s m : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m)
    (gs : ℤ) : OptData (ZMod p) (paramCount a z) s (Fin m) :=
  primeData L (ZMod p) eS eF (qCost (sqSize a' z) L) (tCost (sqSize a' z) L) gs

/-- The exponents of the rows of `E_0` at the integer costs, positions in order. -/
noncomputable abbrev primeObsQ {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))
    (i : Fin (numLower n)) : ℤ :=
  primeObsExp a a' z L (qCost (sqSize a' z) L) (tCost (sqSize a' z) L) ((posIdx n).symm i)

/-- **The input map at one input**: `y` is mapped to the input of the leading-data test for the
data at one prime at the integer costs, for orders `eS`, `eF` of the
coordinates and incidences (anchor coordinates in the column order of `M`), positions in order, a
width `W` fitting the costs, and `g_* ≥ 2s²M + sM` with `M` bounding the costs. -/
def InputOK (Lin : List Bool → List Bool) (a a' z : Equiv.Perm (Fin n))
    (L : Label n (numParams a a' z)) (p : ℕ) [Fact p.Prime] (y : List Bool) : Prop :=
  ∃ (s m : ℕ) (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m) (W : ℕ) (gs c₀ β M : ℤ),
    (∀ f : AllowedPos z, (eS (.inl ((allowedEquiv a' z).symm f)) : ℕ) = allowedRank f) ∧
    0 ≤ c₀ ∧ (∀ i, -primeA (qCost (sqSize a' z) L) i ≤ c₀) ∧
    (∀ f, |primeIncCost a a' z (qCost (sqSize a' z) L) f| ≤ β) ∧
    (∀ e, |primeObsExp a a' z L (qCost (sqSize a' z) L) (tCost (sqSize a' z) L) e| ≤ β) ∧
    (insertionWord a).length * c₀ + β ≤ M ∧ ∑ i, |qCost (sqSize a' z) L i| ≤ M ∧
    (s : ℤ) * ((2 * s + 1) * M) ≤ gs ∧
    (∀ i, Fits W ((primeDataQ L p eS eF gs).a i)) ∧ (∀ f, Fits W ((primeDataQ L p eS eF gs).b f)) ∧
    (∀ j, Fits W ((primeDataQ L p eS eF gs).g j)) ∧ (∀ i, Fits W (primeObsQ L i)) ∧
    Lin y = leadingTestEnc W (primeDescB (p := p) a z L eS eF) (primeDataQ L p eS eF gs).a
      (primeDataQ L p eS eF gs).b (primeDataQ L p eS eF gs).g
      (primeDescObs (p := p) a z eS (posIdx n).toEquiv) (primeObsQ L)

/-- **The reading at `θ = 0` in polynomial time**: on the input and the output
`true :: leadEnc …` of the leading-data test (rows of `C_Σ` indexed by positions in order, the
anchor columns first in the column order of `M`), the reading `readOut`. -/
def PrimeReadFP : Prop :=
  ∃ R ∈ FP, ∀ (n : ℕ) (u v w : Equiv.Perm (Fin n)), 2 ≤ n →
    (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v →
    (permutationCoxeterSystem n).BruhatLE u w → (permutationCoxeterSystem n).BruhatLE v w →
    ∀ (j : LowerPos n → LowerPos n)
      (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
        (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
      (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w)) (p : ℕ) [Fact p.Prime]
      (q : (ZMod p)[X]) (hq : q.Monic) [Fact (Irreducible q)] (r s ℓ : ℕ)
      (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) (AdjoinRoot q)) (χn χd : (AdjoinRoot q)[X])
      (Cn Cd : Fin (numLower n) × Fin ℓ → Fin s × Fin ℓ → (AdjoinRoot q)[X]),
      Fintype.card (AllowedPos (Fin.revPerm * w)) ≤ s →
      R (pair (primeIn u v w j E p) (true :: leadEnc hq ℓ Z χn χd Cn Cd)) =
        readOut χn χd Cn Cd (Fintype.card (AllowedPos (Fin.revPerm * w)))
          fun i => allowedRank (labelCol hL ((posIdx n).symm i))

/-- **The test at one prime**: `Lin` maps the input to the input of
the leading-data test, `fO` is the lattice optimizer (run on the first part of that input), `fL` is
the leading-data test and `R` the reading. The prime is retained when a full substitution exists,
the leading-data tests pass and the reading passes; then the output is `δ_{p₀}` and
the bits `C^{(p₀)}_{e, j(e)} ≠ 0`. -/
def primeTest (Lin fO fL R : List Bool → List Bool) (y : List Bool) : List Bool :=
  if (fO (pairFst (Lin y))).headD false = true ∧ (fL (Lin y)).headD false = true ∧
      (R (pair y (fL (Lin y)))).headD false = true then
    true :: pair (fO (pairFst (Lin y))).tail (R (pair y (fL (Lin y)))).tail
  else [false]

variable {Lin fO fL R : List Bool → List Bool}

/-- Whether the test retains the prime. -/
theorem primeKept_primeTest (y : List Bool) :
    primeKept (primeTest Lin fO fL R y) ↔ ((fO (pairFst (Lin y))).headD false = true ∧
      (fL (Lin y)).headD false = true ∧ (R (pair y (fL (Lin y)))).headD false = true) := by
  unfold primeKept primeTest
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => by simp at h', fun h' => absurd h' h⟩

/-- The order returned by the test, when the lattice optimizer returns `true :: intEnc d`. -/
theorem primeOrd_primeTest {y : List Bool} {d : ℤ}
    (hd : fO (pairFst (Lin y)) = true :: intEnc d)
    (h : primeKept (primeTest Lin fO fL R y)) : primeOrd (primeTest Lin fO fL R y) = d := by
  rw [primeKept_primeTest] at h
  unfold primeOrd primeTest
  split_ifs
  rw [hd]
  simp only [List.tail_cons, pairFst_pair, intEnc, pairSnd_pair, Nat.fromBitsLE_bits]
  omega

/-- The bits returned by the test are those of the reading. -/
theorem primeNz_primeTest {y : List Bool} (h : primeKept (primeTest Lin fO fL R y)) (t : ℕ) :
    primeNz (primeTest Lin fO fL R y) t ↔
      (R (pair y (fL (Lin y)))).tail.getD t false = true := by
  rw [primeKept_primeTest] at h
  unfold primeNz primeTest
  split_ifs
  simp only [List.tail_cons, pairSnd_pair]

end Counting
