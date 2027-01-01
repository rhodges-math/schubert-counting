module

public import SchubertCounting.Paper.CountingPrimeTestSound

/-!
# The input map at one prime: canonical orders and its two parts

The input of the leading-data test for the data at one prime consists of descriptions (of the
entries of the blocks `B_f` and of the polynomial rows of `E_0`) and of costs (`κ`, `b`, the
exponents of `Σ` and of `E_0`). The two parts share the numbering of the coordinates and of the
incidences. We fix these numberings by explicit keys, so that each part can be computed on its own:
* `Counting.keyRankEquiv`: the numbering of a finite type by the ranks of an injective key;
* `Counting.primeVarEquiv`: the coordinates of `H`, the anchor coordinates first in the column
  order of `M`, then the new coordinates `(g, i)` lexicographically;
* `Counting.primeIncEquiv`: the incidences `(row block, version)` lexicographically;
* `Counting.PrimeDescFP`: the descriptions in polynomial time;
* `Counting.PrimeCostFP`: the costs, with a common width and the bounds of the test at one
  prime, in polynomial time;
* `Counting.primeInputFP_of`: the input map at one prime in polynomial time from the two parts.
-/

@[expose] public section

namespace Counting

open Complexity LinearProgramming BruhatIntervals.TypeA

section Rank

variable {α : Type*} [Fintype α] (key : α → ℕ)

/-- The rank of `x` for a key: the number of elements of smaller key. -/
noncomputable def keyRank (x : α) : ℕ := (Finset.univ.filter fun y => key y < key x).card

/-- The rank increases with the key. -/
theorem keyRank_lt_keyRank {x y : α} (h : key x < key y) : keyRank key x < keyRank key y := by
  refine Finset.card_lt_card ⟨fun b hb => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb.trans h
  · have hx := hs (Finset.mem_filter.2 ⟨Finset.mem_univ x, h⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact lt_irrefl _ hx

/-- The rank is below the number of elements. -/
theorem keyRank_lt (x : α) : keyRank key x < Fintype.card α := by
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hs => ?_⟩
  have hx := hs (Finset.mem_univ x)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact lt_irrefl _ hx

variable {key}

/-- The rank is injective for an injective key. -/
theorem keyRank_injective (hk : Function.Injective key) : Function.Injective (keyRank key) := by
  intro x y h
  apply hk
  rcases lt_trichotomy (key x) (key y) with hl | he | hl
  · exact absurd h (keyRank_lt_keyRank key hl).ne
  · exact he
  · exact absurd h (keyRank_lt_keyRank key hl).ne'

/-- **The numbering by the ranks of an injective key.** -/
noncomputable def keyRankEquiv (hk : Function.Injective key) : α ≃ Fin (Fintype.card α) :=
  Equiv.ofBijective (fun x => ⟨keyRank key x, keyRank_lt key x⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => keyRank_injective hk (Fin.ext_iff.1 h), by simp⟩)

/-- The number of an element is its rank. -/
theorem keyRankEquiv_apply (hk : Function.Injective key) (x : α) :
    (keyRankEquiv hk x : ℕ) = keyRank key x := rfl

end Rank

variable {n : ℕ}

private theorem div_mod_lt {g i g' i' : ℕ} (hi : i < n) (hi' : i' < n)
    (h : g * n + i = g' * n + i') : g = g' ∧ i = i' := by
  have hn : 0 < n := by omega
  have h1 := congrArg (· / n) h
  have h2 := congrArg (· % n) h
  simp only [Nat.add_comm (_ * n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi,
    Nat.div_eq_of_lt hi', Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hi'] at h1 h2
  exact ⟨h1, h2⟩

variable (a' z : Equiv.Perm (Fin n))

/-- **The key of a coordinate of `H`**: the rank of the position of an anchor coordinate, then
`m + g n + i` for the new coordinate `(g, i)`. -/
noncomputable def primeVarKey : PrimeVar a' z → ℕ
  | .inl w => allowedRank (allowedEquiv a' z w)
  | .inr x => Fintype.card (AllowedPos z) + (x.1.1 * n + x.1.2)

/-- The key of a coordinate is injective. -/
theorem primeVarKey_injective : Function.Injective (primeVarKey a' z) := by
  rintro (w | x) (w' | x') h <;> simp only [primeVarKey] at h
  · exact congrArg Sum.inl ((allowedEquiv a' z).injective (allowedRank_inj h))
  · have := allowedRank_lt (allowedEquiv a' z w); omega
  · have := allowedRank_lt (allowedEquiv a' z w'); omega
  · obtain ⟨h1, h2⟩ := div_mod_lt (g := x.1.1) (g' := x'.1.1) x.1.2.isLt x'.1.2.isLt (by omega)
    exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))

/-- The key of a row block: the rank of the position of an anchor block, `m + g` for the update
block of step `g`. -/
noncomputable def rowBlkKey : (chartCols a' z).RowBlk → ℕ
  | .inl w => allowedRank (allowedEquiv a' z w)
  | .inr g => Fintype.card (AllowedPos z) + g

/-- The key of a version: `j` for the initial version of column `j`, `n + g` for the version made
at step `g`. -/
def verKey : ColSystem.Ver n (chartSteps a' z).length → ℕ
  | .inl j => j
  | .inr g => n + g

/-- **The key of an incidence** `(e, v)`: the key of `e` times `n + G`, plus the key of `v`. -/
noncomputable def primeIncKey (f : PrimeInc a' z) : ℕ :=
  rowBlkKey a' z f.1 * (n + (chartSteps a' z).length) + verKey a' z f.2

/-- The keys of the versions are below the number of versions. -/
theorem verKey_lt (v : ColSystem.Ver n (chartSteps a' z).length) :
    verKey a' z v < n + (chartSteps a' z).length := by
  rcases v with j | g <;> simp only [verKey] <;> omega

/-- The key of an incidence is injective. -/
theorem primeIncKey_injective : Function.Injective (primeIncKey a' z) := by
  rintro ⟨e, v⟩ ⟨e', v'⟩ h
  obtain ⟨h1, h2⟩ := div_mod_lt (verKey_lt a' z v) (verKey_lt a' z v') h
  have he : e = e' := by
    rcases e with w | g <;> rcases e' with w' | g' <;> simp only [rowBlkKey] at h1
    · exact congrArg Sum.inl ((allowedEquiv a' z).injective (allowedRank_inj h1))
    · have := allowedRank_lt (allowedEquiv a' z w); omega
    · have := allowedRank_lt (allowedEquiv a' z w'); omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have hv : v = v' := by
    rcases v with j | g <;> rcases v' with j' | g' <;> simp only [verKey] at h2
    · exact congrArg Sum.inl (Fin.ext h2)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  rw [he, hv]

/-- **The numbering of the coordinates of `H`.** -/
noncomputable def primeVarEquiv : PrimeVar a' z ≃ Fin (Fintype.card (PrimeVar a' z)) :=
  keyRankEquiv (primeVarKey_injective a' z)

/-- **The numbering of the incidences.** -/
noncomputable def primeIncEquiv : PrimeInc a' z ≃ Fin (Fintype.card (PrimeInc a' z)) :=
  keyRankEquiv (primeIncKey_injective a' z)

end Counting
