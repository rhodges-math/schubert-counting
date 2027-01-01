module

public import SchubertCounting.Paper.CountingProbePairRunInit
public import SchubertCounting.Paper.CountingFixedJoinSignedCosts

/-!
# The digit schedule of the proof of Theorem 6.12

Let `j` be at least the binary length of every `|a_i|`. In an initial iteration take `ε_0 = 1`
and `ε_i = 0` if `a_i < 0`, `ε_i = 1` otherwise; from `α = 0` this sets `α_i = -1` if `a_i < 0`
and `α_i = 0` otherwise. In the next `j` iterations take `ε_0 = 0` and `ε_i` the next binary digit
of `a_i` if `a_i ≥ 0` and of `2^j + a_i` otherwise, starting with the most significant. Since
each iteration replaces `α_i` by `2α_i + ε_i`, after them `α = a`.

The prefixes are `FixedJoin.signedOrderPrefix j t a_i = ⌊a_i / 2^{j-t}⌋`: the value after the
initial iteration is the prefix for `t = 0`, each further digit (`signedOrderBit`) passes from
`t` to `t + 1`, and the prefix for `t = j` is `a_i` (the digits of `⌊a_i / 2^{j-t}⌋` modulo `2`
are those of `2^j + a_i` for negative `a_i`).

* `runSignBits`, `runDigitBits`: the bits of the initial iteration and of digit `t`.
* `iterExp_sign`, `iterExp_digit`: the exponents after these iterations.
* `DigitRun`, `RunRel`: the run of the initial iteration and `j` digit iterations.
* `runRel_correct`: from a table with `6b` coefficients of a block of `A_0(S_X, S_Y)⁻¹`, every run
  ends with a table with `6b` coefficients of the same block of `A_a(S_X, S_Y)⁻¹`, and a run
  exists.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve ScalarBlocks

noncomputable section

section Bits

variable {ι : Type*}

/-- **The bits of the initial iteration**: `ε_0 = 1` and `ε_i = [a_i ≥ 0]`. -/
def runSignBits (a : ι → ℤ) : Option ι → Bool := fun o => o.elim true fun i => decide (0 ≤ a i)

/-- **The bits of digit `t`** of `j`-digit expansions: `ε_0 = 0` and `ε_i` the digit `t` of `a_i`
(of `2^j + a_i` for negative `a_i`), the most significant first. -/
def runDigitBits (j t : ℕ) (a : ι → ℤ) : Option ι → Bool :=
  fun o => o.elim false fun i => signedOrderBit j t (a i)

end Bits

variable {mF mG : ℕ}

/-- **The initial iteration** sets `α_i = -1` for `a_i < 0` and `α_i = 0` otherwise, the prefix
of `a_i` before its `j` digits. -/
theorem iterExp_sign {j : ℕ} (a : Fin mF ⊕ Fin mG → ℤ) (ha : ∀ l, |a l| < (2 : ℤ) ^ j) :
    iterExp 0 (runSignBits (a ∘ Sum.inl)) (runSignBits (a ∘ Sum.inr)) =
      fun l => signedOrderPrefix j 0 (a l) := by
  funext l
  rw [signedOrderPrefix_sign (ha l)]
  rcases l with i | i
  · simp only [iterExp, xExp, yExp, runSignBits, Sum.elim_inl, Pi.zero_apply, mul_zero,
      Option.elim_some, Option.elim_none, Function.comp_apply]
    by_cases h : 0 ≤ a (Sum.inl i)
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]
  · simp only [iterExp, xExp, yExp, runSignBits, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Option.elim_some, Option.elim_none, Function.comp_apply]
    by_cases h : 0 ≤ a (Sum.inr i)
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]

/-- **A digit iteration** passes from the prefix after `t` digits to the prefix after `t + 1`. -/
theorem iterExp_digit {j t : ℕ} (ht : t < j) (a : Fin mF ⊕ Fin mG → ℤ) :
    iterExp (fun l => signedOrderPrefix j t (a l)) (runDigitBits j t (a ∘ Sum.inl))
      (runDigitBits j t (a ∘ Sum.inr)) = fun l => signedOrderPrefix j (t + 1) (a l) := by
  funext l
  rw [signedOrderPrefix_step ht]
  rcases l with i | i
  · simp only [iterExp, xExp, yExp, runDigitBits, Sum.elim_inl, Option.elim_some,
      Option.elim_none, Function.comp_apply]
    cases signedOrderBit j t (a (Sum.inl i)) <;> simp
  · simp only [iterExp, xExp, yExp, runDigitBits, Sum.elim_inr, Option.elim_some,
      Option.elim_none, Function.comp_apply]
    cases signedOrderBit j t (a (Sum.inr i)) <;> simp

variable {K : Type} [Field K] [DecidableEq K] {nX nY t : ℕ}

local notation "PX" => Fin ((mF + 2) * nX)
local notation "PY" => Fin ((mG + 2) * nY)

/-- **The digit iterations**: `DigitRun … j a n T T'` says that `T'` is obtained from `T` by the
iterations for the digits `0, …, n - 1` of the `j`-digit expansions of `a`. -/
def DigitRun (SX : Fin mF → Matrix PX PX K) (SY : Fin mG → Matrix PY PY K) (eX : Fin nX)
    (eY : Fin nY) (b j : ℕ) (a : Fin mF ⊕ Fin mG → ℤ) :
    ℕ → PTable K (PX × PY) → PTable K (PX × PY) → Prop
  | 0, T, T' => T' = T
  | n + 1, T, T' => ∃ T'', DigitRun SX SY eX eY b j a n T T'' ∧
      IterStep SX SY eX eY b (runDigitBits j n (a ∘ Sum.inl)) (runDigitBits j n (a ∘ Sum.inr))
        T'' T'

/-- **The run of the proof of Theorem 6.12**: the initial iteration followed by the `j` digit
iterations. -/
def RunRel (SX : Fin mF → Matrix PX PX K) (SY : Fin mG → Matrix PY PY K) (eX : Fin nX)
    (eY : Fin nY) (b j : ℕ) (a : Fin mF ⊕ Fin mG → ℤ) (T T' : PTable K (PX × PY)) : Prop :=
  ∃ T₁, IterStep SX SY eX eY b (runSignBits (a ∘ Sum.inl)) (runSignBits (a ∘ Sum.inr)) T T₁ ∧
    DigitRun SX SY eX eY b j a j T₁ T'

/-- **Correctness of the run** (proof of Theorem 6.12). Let `b > 0`, let Proposition 8.35 hold
for both lists, let `A_0(S_X, S_Y)` be invertible and let `T` be a table with `6b` coefficients
of its `(r, c)` block. If every `|a_i| < 2^j`, then `A_a(S_X, S_Y)` is invertible, a run from
`T` exists, and every run from `T` ends with a table with `6b` coefficients of the `(r, c)` block
of `A_a(S_X, S_Y)⁻¹`. -/
theorem runRel_correct (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix PX PX K) (SY : Fin mG → Matrix PY PY K) (eX : Fin nX) (eY : Fin nY)
    (b : ℕ) (hY : YUpdates C SX SY eY b) (hX : XUpdates C SX SY eX b) (hb : 0 < b)
    (hP : IsUnit (pairPencil C 0 SX SY)) {r c : Fin t} {T : PTable K (PX × PY)}
    (hT : IsTable (6 * b) T (runBlock C 0 SX SY r c)) {j : ℕ} (a : Fin mF ⊕ Fin mG → ℤ)
    (ha : ∀ l, |a l| < (2 : ℤ) ^ j) :
    IsUnit (pairPencil C a SX SY) ∧ (∃ T', RunRel SX SY eX eY b j a T T') ∧
      ∀ T', RunRel SX SY eX eY b j a T T' → IsTable (6 * b) T' (runBlock C a SX SY r c) := by
  obtain ⟨hP1, ⟨T₁, hT₁⟩, hall₁⟩ := iter_correct C SX SY eX eY b hY hX hb hP hT
    (runSignBits (a ∘ Sum.inl)) (runSignBits (a ∘ Sum.inr))
  rw [iterExp_sign a ha] at hP1 hall₁
  have hloop : ∀ n ≤ j, ∀ T₁', IsTable (6 * b) T₁' (runBlock C
      (fun l => signedOrderPrefix j 0 (a l)) SX SY r c) →
      IsUnit (pairPencil C (fun l => signedOrderPrefix j n (a l)) SX SY) ∧
        (∃ T', DigitRun SX SY eX eY b j a n T₁' T') ∧
        ∀ T', DigitRun SX SY eX eY b j a n T₁' T' →
          IsTable (6 * b) T' (runBlock C (fun l => signedOrderPrefix j n (a l)) SX SY r c) := by
    intro n
    induction n with
    | zero => exact fun _ T₁' h => ⟨hP1, ⟨T₁', rfl⟩, fun T' hT' => hT' ▸ h⟩
    | succ n ih =>
      intro hn T₁' h
      obtain ⟨hPn, ⟨Tn, hTn⟩, hallN⟩ := ih (by omega) T₁' h
      have key := fun T'' (hT'' : IsTable (6 * b) T'' (runBlock C
          (fun l => signedOrderPrefix j n (a l)) SX SY r c)) =>
        iter_correct C SX SY eX eY b hY hX hb hPn hT''
          (runDigitBits j n (a ∘ Sum.inl)) (runDigitBits j n (a ∘ Sum.inr))
      have hd := iterExp_digit (j := j) (t := n) (by omega) a
      obtain ⟨hPn1, ⟨T', hT'⟩, -⟩ := key Tn (hallN Tn hTn)
      rw [hd] at hPn1
      refine ⟨hPn1, ⟨T', Tn, hTn, hT'⟩, ?_⟩
      rintro T' ⟨T'', h1, h2⟩
      have := (key T'' (hallN T'' h1)).2.2 T' h2
      rwa [hd] at this
  have hdone : (fun l => signedOrderPrefix j j (a l)) = a := by
    funext l
    exact signedOrderPrefix_done j (a l)
  obtain ⟨hPj, ⟨T', hT'⟩, -⟩ := hloop j le_rfl T₁ (hall₁ T₁ hT₁)
  rw [hdone] at hPj
  refine ⟨hPj, ⟨T', T₁, hT₁, hT'⟩, ?_⟩
  rintro T' ⟨T₁', h1, h2⟩
  have := (hloop j le_rfl T₁' (hall₁ T₁' h1)).2.2 T' h2
  rwa [hdone] at this

end

end Counting.ProbePair
