module

public import SchubertCounting.Paper.CountingBitStep2Bound

/-! # Constant joins and the output orders used in §8.1, for pencils of size `a ≤ s`

* `constJoin_isUnit`: `A(T(B))` is block upper triangular with two copies of `A(T)` on the
  diagonal, so invertibility at `T` gives invertibility at `T(B)` for every pencil; hence every
  constant join satisfies the hypothesis on `S` in Proposition 7.48.
* `OutputPreservation D T s H` is the conclusion of Proposition 7.48 for the tuple `T`,
  including the invertibility of `A(T)`. It gives the hypothesis `OutputOrders` of the product
  readback (`bit_products`), Lemma 8.21 and Proposition 8.23 for every size `1 ≤ a ≤ s`
  (`outputOrders_of_preservation`) and the hypothesis `GenericInitial` of Lemma 8.3.
* `bit_bound_le`: **Lemma 8.3** for pencils of size `1 ≤ a ≤ s`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

section Join

variable {K : Type*} [Field K] {E : Type*} [DivisionRing E] [Algebra K E] {m a n : ℕ}

/-- Since `A(T(B))` is block upper triangular with two copies of `A(T)` on the diagonal,
invertibility at `T` implies invertibility at every constant join `T(B)`, for every affine linear
pencil. -/
theorem constJoin_isUnit {A : Option (Fin m) → Matrix (Fin a) (Fin a) E}
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : IsUnit (tensMat A (optLetter T)))
    (B : Fin m → Matrix (Fin n) (Fin n) K) :
    IsUnit (tensMat A (optLetter (constJoin T B))) :=
  join_isUnit hT B

end Join

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m n : ℕ}

variable (D) in
/-- **The conclusion of Proposition 7.48**, including the invertibility of `A(T)` and `A(S)`, for
the tuple `T` of size `n ≥ 1`, the size bound `s` and the generic size `H`: for every tuple `S` of
`p × p` matrices over `K` with `p ≥ 1` such that every affine linear pencil over `𝔅` of size at
most `s` invertible at `T` is invertible at `S`, and every pencil `A` of size `1 ≤ a ≤ s` over
`𝔅(π)` with `A(𝖦)` invertible, `A(T)` and `A(S)` are invertible, and for every row `η_r` and
column `η_c` the outputs at `𝖦`, `T` and `S` have the same minimum entry order, with invertible
initial matrices when `f(𝖦) ≠ 0`. -/
def OutputPreservation (T : Fin m → Matrix (Fin n) (Fin n) K) (s H : ℕ) : Prop :=
  0 < n ∧ ∀ {p : ℕ}, 0 < p → ∀ S : Fin m → Matrix (Fin p) (Fin p) K,
    (∀ b, b ≤ s → ∀ C : Option (Fin m) → Matrix (Fin b) (Fin b) D,
      IsUnit (tensMat C (optLetter T)) → IsUnit (tensMat C (optLetter S))) →
    ∀ {a : ℕ}, 1 ≤ a → a ≤ s → ∀ A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D),
      IsUnit (genEval A H) →
        IsUnit (tensMat A (optLetter T)) ∧ IsUnit (tensMat A (optLetter S)) ∧
          ∀ ηr ηc : Fin a → Laur D,
            minOrd (genOut A H ηr ηc) = minOrd (tupOut A T ηr ηc) ∧
            minOrd (genOut A H ηr ηc) = minOrd (tupOut A S ηr ηc) ∧
            (genOut A H ηr ηc ≠ 0 → IsUnit (initMat (genOut A H ηr ηc)) ∧
              IsUnit (initMat (tupOut A T ηr ηc)) ∧ IsUnit (initMat (tupOut A S ηr ηc)))

/-- Proposition 7.48 at the constant joins: since every constant join satisfies the hypothesis
on `S` by `constJoin_isUnit`, the conclusion of Proposition 7.48 gives `OutputOrders` for every size
`1 ≤ a ≤ s`. -/
theorem outputOrders_of_preservation {T : Fin m → Matrix (Fin n) (Fin n) K} {s H a : ℕ}
    (hP : OutputPreservation D T s H) (ha : 1 ≤ a) (has : a ≤ s) : OutputOrders D T H a :=
  fun A hA => ⟨(hP.2 hP.1 T (fun _ _ _ h => h) ha has A hA).1, fun ηr ηc B => by
    obtain ⟨-, -, h⟩ := hP.2 (by have := hP.1; omega) (constJoin T B)
      (fun _ _ _ h => constJoin_isUnit h B) ha has A hA
    obtain ⟨h₁, h₂, h₃⟩ := h ηr ηc
    obtain ⟨-, -, h₄⟩ := hP.2 hP.1 T (fun _ _ _ h => h) ha has A hA
    exact ⟨h₁, h₂, fun hne => ⟨(h₃ hne).1, ((h₄ ηr ηc).2.2 hne).2.1, (h₃ hne).2.2⟩⟩⟩

/-- The output orders give the invertible initial matrices at `𝖦` used in Lemma 8.3. -/
theorem genericInitial_of_outputOrders {T : Fin m → Matrix (Fin n) (Fin n) K} {H a : ℕ}
    (hO : OutputOrders D T H a) : GenericInitial D m H a := fun A hA ηr ηc hne =>
  (((hO A hA).2 ηr ηc (fun _ => 0)).2.2 hne).1

/-- **Lemma 8.3.** Let `T` satisfy the conclusion of Proposition 7.48 for the size bound `s`
at generic size `H > 0`, let `ρ` split `𝔅`, and let `A` be an affine linear pencil of size
`1 ≤ a ≤ s` over `𝔅(π)` with `A(𝖦)` invertible. For the bit change (8.2), `A'(𝖦)` is
invertible, and for every row `η_r` and column `η_c` the outputs `f(𝖦)` and `f'(𝖦)` are both
zero or have minimum entry orders differing by at most `a`. -/
theorem bit_bound_le {F J : Type} [Field F] [Fintype J] [DecidableEq J] [Nonempty J]
    (ρ : D →+* Matrix J J F) {T : Fin m → Matrix (Fin n) (Fin n) K} {s H a : ℕ}
    (hP : OutputPreservation D T s H) (hH : 0 < H) (ha : 1 ≤ a) (has : a ≤ s) :
    BitBound D m H a :=
  bitBound_of_initial ρ (genericInitial_of_outputOrders (outputOrders_of_preservation hP ha has))
    hH ha

end

end Counting.BitStep
