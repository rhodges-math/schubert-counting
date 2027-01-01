module

public import SchubertCounting.Paper.CountingBitStep2Orders
public import SchubertCounting.Paper.CountingBitStepUpdate

/-! # The product readback, Lemma 8.21 and Proposition 8.23 for pencils of size `1 ≤ a ≤ s`

The tuple `T` satisfies the conclusion of Proposition 7.48 for the size bound `s`
(`OutputPreservation`), `𝖦` has size `H > 0`, and `ρ` splits `𝔅`. The proofs use from §7.3 only
the output orders at `𝖦`, `T` and the constant joins (`OutputOrders`, from Proposition 7.48 by
the block triangular form of `A(T(B))`) and Lemma 8.3 (`bit_bound_le`).
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m a n H p s : ℕ}
  {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}
  {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)} {S : Fin m → Matrix (Fin p) (Fin p) K}
  {F J : Type} [Field F] [Fintype J] [DecidableEq J] [Nonempty J]

/-- **Proposition 8.23.** Let `A` have size `1 ≤ a ≤ s`, `A(𝖦)` invertible, `f(𝖦)` integral,
`k` an integer and `b ≥ a`. For each `S ∈ 𝒯` of size `p`, the coefficient matrix of (8.24) is
formed from the table and is integral; the congruence (8.24) has an integral solution `x̃`; and
every integral solution satisfies (8.25) `π^b (Id_p ⊗ η_r R) x̃ ≡ π^{2b} f'(S) (mod π^k)`. -/
theorem bit_update_le (ρ : D →+* Matrix J J F) (hP : OutputPreservation D T s H) (hH : 0 < H)
    (ha : 1 ≤ a) (has : a ≤ s) (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool)
    (ηr ηc : Fin a → Laur D) (hf : IsIntMat (genOut A H ηr ηc)) (hS : TablePoint T e S)
    (b : ℕ) (hb : a ≤ b) (k : ℤ) :
    (bitSystem ε A T S ηr ηc e = rectTensor (fun i => piScale ((ε i).toNat : ℤ)
        (tableRead T e A ηr ηc i)) (optLetter S) ∧ IsIntMat (bitSystem ε A T S ηr ηc e)) ∧
      (∃ x : Matrix (Fin n × Fin p) (Fin p) (Laur D), IsIntMat x ∧
        ModPi k (bitSystem ε A T S ηr ηc e * x) (bitRhs b A T ηr ηc e)) ∧
      ∀ x : Matrix (Fin n × Fin p) (Fin p) (Laur D), IsIntMat x →
        ModPi k (bitSystem ε A T S ηr ηc e * x) (bitRhs b A T ηr ηc e) →
        ModPi k (bitReadout b A T ηr ηc e * x)
          (piScale (2 * (b : ℤ)) (tupOut (bitPencil ε A) S ηr ηc)) :=
  bit_update (outputOrders_of_preservation hP ha has) (bit_bound_le ρ hP hH ha has) hA ε ηr ηc hf
    hS b hb k

end

end Counting.BitStep
