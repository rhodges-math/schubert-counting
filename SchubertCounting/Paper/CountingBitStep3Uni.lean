module

public import SchubertCounting.Paper.CountingBitStep3Update
public import SchubertCounting.Paper.CountingBitStep2Bridge
public import SchubertCounting.Paper.CountingBitStep3BoundUni

/-! # Lemmas 8.16, 8.21 and Proposition 8.23 for the probe tuple of Construction 7.36

Let `T` be the tuple of Construction 7.36 with inputs `K, s, m_* + 1` (`T = U.tuple`, of size
`h_* = U.size`) and `S = probeTuple T e` the tuple of Construction 8.12, of size
`p = (m_* + 2) h_*`. Under the hypotheses of Proposition 7.40 (`UniSquareData.full_square_test`),
with `𝔅_F` free over `𝔅` on elements commuting with `𝔅` (`HasCentralBasis e₀`) and `𝖦` of size
`h > 0` divisible by `h_*`:

* `probe_products_uni`: the last assertion of Lemma 8.16 (the products (8.11) are integral when
  `f(𝖦)` is);
* `probe_factors_uni`: Lemma 8.21 with (8.22);
* `probe_update_uni`: Proposition 8.23 with (8.24) and (8.25).

Proposition 7.48 enters through `outputPreservation_uni`, and Lemma 8.3 through
`bitBound_uni_at`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] {s l : ℕ}

variable {E : Type} {E₀ E₂ : Type*} [DivisionRing E] [DivisionRing E₀] [DivisionRing E₂]
  [Algebra K E] [Algebra F E₀] [Algebra F E₂] [Algebra L E₂] [Algebra M E₂]
  [IsScalarTower F L E₂] [IsScalarTower L M E₂]

/-- **Lemma 8.16 at the tuple of Construction 7.36**, last assertion: if `A(𝖦)` is invertible
and `f(𝖦)` is integral, then `f(S)` is integral at the probe tuple `S`, and so are `η_r R`,
`C η_c` and every product `C A_i R` of (8.11). -/
theorem probe_products_uni (U : UniSquareData K F L M s l)
    [FiniteDimensional (Subring.center E) E] [FiniteDimensional (Subring.center E₀) E₀]
    (hs : 0 < s) (e₀ : E →+* E₀) (hc : HasCentralBasis e₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin U.d → E =>
      ∑ j, algebraMap M E₂ (U.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂)
    (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (UniSquareData.frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {h : ℕ}
    (hh : 0 < h) (hdiv : U.size ∣ h) {a : ℕ} {A : Option (Fin l) → Matrix (Fin a) (Fin a) (Laur E)}
    (e : Fin U.size) (ha : 1 ≤ a) (has : a ≤ s) (hA : IsUnit (genEval A h))
    {ηr ηc : Fin a → Laur E} (hf : IsIntMat (genOut A h ηr ηc)) :
    IsIntMat (tupOut A (probeTuple U.tuple e) ηr ηc) ∧
      (∀ j, IsIntL ((ηr ᵥ* rowBlock A U.tuple ηc e) j)) ∧
      (∀ i, IsIntL ((colBlock A U.tuple ηr e *ᵥ ηc) i)) ∧
      ∀ i, IsIntMat (colBlock A U.tuple ηr e * A i * rowBlock A U.tuple ηc e) :=
  probe_products_int (outputPreservation_uni U hs e₀ hc g hg he hb ρ hρM hρ hρg hh hdiv) ha has
    hA hf

/-- **Lemma 8.21 at the tuple of Construction 7.36** with **(8.22)**: for `A` of size
`1 ≤ a ≤ s` with `A(𝖦)` invertible, every bit vector `ε` and `b ≥ a`, `A_ε(S)` is invertible at
the probe tuple `S` and there are integral `x_0`, `y` with
`(R ⊗ Id_p) x_0 = π^b A_ε(S)⁻¹ (η_c ⊗ Id_p)` and `y (C ⊗ Id_p) = π^b (η_r ⊗ Id_p) A_ε(S)⁻¹`. -/
theorem probe_factors_uni (U : UniSquareData K F L M s l)
    [FiniteDimensional (Subring.center E) E] [FiniteDimensional (Subring.center E₀) E₀]
    (hs : 0 < s) (e₀ : E →+* E₀) (hc : HasCentralBasis e₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin U.d → E =>
      ∑ j, algebraMap M E₂ (U.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂)
    (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (UniSquareData.frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {h : ℕ}
    (hh : 0 < h) (hdiv : U.size ∣ h) {a : ℕ}
    {A : Option (Fin l) → Matrix (Fin a) (Fin a) (Laur E)} (e : Fin U.size) (ha : 1 ≤ a)
    (has : a ≤ s) (hA : IsUnit (genEval A h)) (ε : Option (Fin l) → Bool)
    (ηr ηc : Fin a → Laur E) (b : ℕ) (hab : a ≤ b) :
    IsUnit (tensMat (bitPencil ε A) (optLetter (probeTuple U.tuple e))) ∧
    (∃ x : Matrix (Fin U.size × Fin ((l + 2) * U.size)) (Fin ((l + 2) * U.size)) (Laur E),
      IsIntMat x ∧ copyDiag (rowBlock A U.tuple ηc e) * x =
        piScale (b : ℤ) (Ring.inverse (tensMat (bitPencil ε A)
          (optLetter (probeTuple U.tuple e))) * repeatCol ηc)) ∧
    (∃ y : Matrix (Fin ((l + 2) * U.size)) (Fin U.size × Fin ((l + 2) * U.size)) (Laur E),
      IsIntMat y ∧ y * copyDiag (colBlock A U.tuple ηr e) =
        piScale (b : ℤ) (repeatRow ηr * Ring.inverse (tensMat (bitPencil ε A)
          (optLetter (probeTuple U.tuple e))))) :=
  probe_factors (outputPreservation_uni U hs e₀ hc g hg he hb ρ hρM hρ hρg hh hdiv)
    (bitBound_uni_at U hs e₀ hc g hg he hb ρ hρM hρ hρg hh hdiv ha has) ha has hA ε ηr ηc b hab

/-- **Proposition 8.23 at the tuple of Construction 7.36**: for `A` of size `1 ≤ a ≤ s` with
`A(𝖦)` invertible and `f(𝖦)` integral, `b ≥ a` and `k` an integer, at the probe tuple `S` the
coefficient matrix of (8.24) is integral and formed from the first block row of `f(S)`, which
determines the products `C A_i R` modulo `π^k`; the congruence (8.24) has an integral solution;
and every integral solution `x` satisfies (8.25)
`π^b (η_r R ⊗ Id_p) x ≡ π^{2b} f_ε(S) (mod π^k)`. -/
theorem probe_update_uni (U : UniSquareData K F L M s l)
    [FiniteDimensional (Subring.center E) E] [FiniteDimensional (Subring.center E₀) E₀]
    (hs : 0 < s) (e₀ : E →+* E₀) (hc : HasCentralBasis e₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin U.d → E =>
      ∑ j, algebraMap M E₂ (U.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂)
    (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (UniSquareData.frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {h : ℕ}
    (hh : 0 < h) (hdiv : U.size ∣ h) {a : ℕ}
    {A : Option (Fin l) → Matrix (Fin a) (Fin a) (Laur E)} (e : Fin U.size) (ha : 1 ≤ a)
    (has : a ≤ s) (hA : IsUnit (genEval A h)) (ε : Option (Fin l) → Bool)
    {ηr ηc : Fin a → Laur E} (hf : IsIntMat (genOut A h ηr ηc)) (b : ℕ) (hab : a ≤ b) (k : ℤ) :
    (bitSystem ε A U.tuple (probeTuple U.tuple e) ηr ηc e = rectTensor
        (fun i => piScale ((ε i).toNat : ℤ) (probeRead e (tupOut A (probeTuple U.tuple e) ηr ηc) i))
        (optLetter (probeTuple U.tuple e)) ∧
      IsIntMat (bitSystem ε A U.tuple (probeTuple U.tuple e) ηr ηc e)) ∧
    (∀ G : Matrix (Fin ((l + 2) * U.size)) (Fin ((l + 2) * U.size)) (Laur E),
      (∀ j, ModPi k (probeBlk (tupOut A (probeTuple U.tuple e) ηr ηc) 0 j) (probeBlk G 0 j)) →
        ∀ i, ModPi k (colBlock A U.tuple ηr e * A i * rowBlock A U.tuple ηc e)
          (probeRead e G i)) ∧
    (∃ x : Matrix (Fin U.size × Fin ((l + 2) * U.size)) (Fin ((l + 2) * U.size)) (Laur E),
      IsIntMat x ∧ ModPi k (bitSystem ε A U.tuple (probeTuple U.tuple e) ηr ηc e * x)
        (bitRhs b A U.tuple ηr ηc e)) ∧
    ∀ x : Matrix (Fin U.size × Fin ((l + 2) * U.size)) (Fin ((l + 2) * U.size)) (Laur E),
      IsIntMat x → ModPi k (bitSystem ε A U.tuple (probeTuple U.tuple e) ηr ηc e * x)
        (bitRhs b A U.tuple ηr ηc e) →
      ModPi k (bitReadout b A U.tuple ηr ηc e * x)
        (piScale (2 * (b : ℤ)) (tupOut (bitPencil ε A) (probeTuple U.tuple e) ηr ηc)) :=
  probe_update (outputPreservation_uni U hs e₀ hc g hg he hb ρ hρM hρ hρg hh hdiv)
    (bitBound_uni_at U hs e₀ hc g hg he hb ρ hρM hρ hρg hh hdiv ha has) ha has hA ε hf b hab k

end

end Counting.BitStep
