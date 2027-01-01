module

public import SchubertCounting.Paper.CountingRecoverDigits
public import SchubertCounting.Paper.CountingLabelPositions
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Control.Applicative

/-!
# Selecting a vertex by digits

Points `(k, χ) ∈ ℤ^ℓ × ℤ^N` with `0 ≤ kᵢ < B` and `χ_e ∈ {0, 1}` (the integer points of the box,
`B = N + 1`) are given the digits `1 − χ_e` for the positions, in a prescribed
priority order `ρ`, followed by the digits `kᵢ`, read in base `B` with the first digit most
significant (`Counting.selKey`). Minimizing the perturbed objective `B^{ℓ+N} (ka − χb) + key` over a
finite set of such points selects the minimizer of `ka − χb` with the least key: the one that
includes the positions in the priority order as far as possible and then has the lexicographically
least `k` (`Counting.pert_lt_iff`). The perturbed objective is again of the form `ka − χb` plus a
constant, and its value decodes, by division with nonnegative remainder, to the minimum and to
every coordinate of the selected point (`Counting.decodeMin`, `Counting.decodePt`).
-/

@[expose] public section

namespace Counting

open Finset

variable {n d : ℕ}

/-- Integer points `(k, χ) ∈ ℤ^ℓ × ℤ^N`. -/
abbrev Pt (n d : ℕ) : Type := (Fin d → ℤ) × (LowerPos n → ℤ)

/-- The objective `k a − χ b` at an integer point. -/
def ptObj (ca : Fin d → ℤ) (cb : LowerPos n → ℤ) (p : Pt n d) : ℤ :=
  ∑ i, p.1 i * ca i - ∑ e, p.2 e * cb e

/-- The integer points of the box: `0 ≤ kᵢ < B`, `χ_e ∈ {0, 1}`. -/
def InBox (B : ℕ) (p : Pt n d) : Prop :=
  (∀ i, 0 ≤ p.1 i ∧ p.1 i < B) ∧ ∀ e, p.2 e = 0 ∨ p.2 e = 1

/-- The exponents of the digits: positions first (by the priority `ρ`), then the coordinates of
`k`. -/
def selExp (n d : ℕ) (ρ : LowerPos n → ℕ) : LowerPos n ⊕ Fin d → ℕ
  | .inl e => d + (numLower n - 1 - ρ e)
  | .inr i => d - 1 - i

/-- The digits `1 − χ_e` and `kᵢ`. -/
def selDigit (p : Pt n d) : LowerPos n ⊕ Fin d → ℕ
  | .inl e => (1 - p.2 e).toNat
  | .inr i => (p.1 i).toNat

/-- **The key** of a point: its digits read in base `B`. -/
def selKey (B : ℕ) (ρ : LowerPos n → ℕ) (p : Pt n d) : ℕ := digitSum B (selExp n d ρ) (selDigit p)

/-- A priority order: an injective rank `ρ` of the positions with values below `N`. -/
def IsPriority (ρ : LowerPos n → ℕ) : Prop := Function.Injective ρ ∧ ∀ e, ρ e < numLower n

variable {ρ : LowerPos n → ℕ}

/-- The exponents are distinct. -/
theorem selExp_injective (hρ : IsPriority ρ) : Function.Injective (selExp n d ρ) := by
  rintro (e | i) (e' | i') h <;> simp only [selExp] at h
  · have := hρ.2 e; have := hρ.2 e'
    exact congrArg Sum.inl (hρ.1 (by omega))
  · have := i'.isLt; omega
  · have := i.isLt; omega
  · exact congrArg Sum.inr (Fin.ext (by have := i.isLt; have := i'.isLt; omega))

/-- The exponents are below `ℓ + N`. -/
theorem selExp_lt (hρ : IsPriority ρ) (j : LowerPos n ⊕ Fin d) :
    selExp n d ρ j < d + numLower n := by
  rcases j with e | i
  · have := hρ.2 e; simp only [selExp]; omega
  · have := i.isLt; simp only [selExp]; omega

variable {B : ℕ}

/-- The digits of a point of the box are below `B ≥ 2`. -/
theorem selDigit_lt (hB : 2 ≤ B) {p : Pt n d} (hp : InBox B p) (j : LowerPos n ⊕ Fin d) :
    selDigit p j < B := by
  rcases j with e | i
  · rcases hp.2 e with h | h <;> simp only [selDigit, h] <;> omega
  · simp only [selDigit]; have := (hp.1 i).2; omega

/-- The key is below `B^{ℓ+N}`. -/
theorem selKey_lt (hB : 2 ≤ B) (hρ : IsPriority ρ) {p : Pt n d} (hp : InBox B p) :
    selKey B ρ p < B ^ (d + numLower n) :=
  digitSum_lt_pow (selExp_injective hρ) (by omega) (selDigit_lt hB hp) (selExp_lt hρ)

/-- A point of the box is determined by its key. -/
theorem selKey_injective (hB : 2 ≤ B) (hρ : IsPriority ρ) {p q : Pt n d} (hp : InBox B p)
    (hq : InBox B q) (h : selKey B ρ p = selKey B ρ q) : p = q := by
  have hd := digitSum_injective (selExp_injective hρ) (by omega) (selDigit_lt hB hp)
    (selDigit_lt hB hq) h
  refine Prod.ext (funext fun i => ?_) (funext fun e => ?_)
  · have := congrFun hd (.inr i)
    simp only [selDigit] at this
    have h1 := (hp.1 i).1; have h2 := (hq.1 i).1
    omega
  · have := congrFun hd (.inl e)
    simp only [selDigit] at this
    rcases hp.2 e with h1 | h1 <;> rcases hq.2 e with h2 | h2 <;> simp_all

/-- **The perturbed objective** `B^{ℓ+N}(ka − χb) + key`. -/
def pert (B : ℕ) (ρ : LowerPos n → ℕ) (ca : Fin d → ℤ) (cb : LowerPos n → ℤ) (p : Pt n d) : ℤ :=
  (B : ℤ) ^ (d + numLower n) * ptObj ca cb p + selKey B ρ p

/-- **The perturbed objective orders points by the objective, then by the key.** -/
theorem pert_lt_iff (hB : 2 ≤ B) (hρ : IsPriority ρ) {ca : Fin d → ℤ} {cb : LowerPos n → ℤ}
    {p q : Pt n d} (hp : InBox B p) (hq : InBox B q) :
    pert B ρ ca cb p < pert B ρ ca cb q ↔ ptObj ca cb p < ptObj ca cb q ∨
      (ptObj ca cb p = ptObj ca cb q ∧ selKey B ρ p < selKey B ρ q) := by
  have kp := selKey_lt hB hρ hp
  have kq := selKey_lt hB hρ hq
  set M : ℤ := (B : ℤ) ^ (d + numLower n)
  have hM : ((B ^ (d + numLower n) : ℕ) : ℤ) = M := by push_cast; rfl
  have kp' : (selKey B ρ p : ℤ) < M := by rw [← hM]; exact_mod_cast kp
  have kq' : (selKey B ρ q : ℤ) < M := by rw [← hM]; exact_mod_cast kq
  have k0 : (0 : ℤ) ≤ selKey B ρ p := Int.natCast_nonneg _
  have k0' : (0 : ℤ) ≤ selKey B ρ q := Int.natCast_nonneg _
  unfold pert
  constructor
  · intro h
    rcases lt_trichotomy (ptObj ca cb p) (ptObj ca cb q) with hl | he | hg
    · exact Or.inl hl
    · rw [he] at h; exact Or.inr ⟨he, by exact_mod_cast (add_lt_add_iff_left _).1 h⟩
    · exfalso
      have : M * ptObj ca cb q + M ≤ M * ptObj ca cb p := by
        have := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 hg) (by positivity : (0:ℤ) ≤ M)
        linarith
      linarith
  · rintro (h | ⟨he, hk⟩)
    · have : M * ptObj ca cb p + M ≤ M * ptObj ca cb q := by
        have := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 h) (by positivity : (0:ℤ) ≤ M)
        linarith
      linarith
    · rw [he]; exact_mod_cast (add_lt_add_iff_left _).2 (by exact_mod_cast hk)

/-- The weight `B^{exp}` of a digit. -/
def selW (B : ℕ) (ρ : LowerPos n → ℕ) (j : LowerPos n ⊕ Fin d) : ℤ := (B : ℤ) ^ selExp n d ρ j

/-- **Decoding**: the coordinates read from a perturbed value, by division with nonnegative
remainder: `kᵢ` is the digit at `exp kᵢ`, `χ_e` is `1` minus the digit at `exp χ_e`. -/
def decodePt (B : ℕ) (ρ : LowerPos n → ℕ) (v : ℤ) : Pt n d :=
  (fun i => ((v % (B : ℤ) ^ (d + numLower n)).toNat / B ^ selExp n d ρ (.inr i) % B : ℕ),
   fun e => 1 - ((v % (B : ℤ) ^ (d + numLower n)).toNat / B ^ selExp n d ρ (.inl e) % B : ℕ))

/-- The minimum of `ka − χb` read from a perturbed value: the quotient by `B^{ℓ+N}`. -/
def decodeMin (B : ℕ) (v : ℤ) : ℤ := v / (B : ℤ) ^ (d + numLower n)

/-- **Priority of positions.** Between points of the box with the same objective, the key of `p`
is smaller if `p` includes a position `e₀` that `q` omits and the two agree at every position of
higher priority. -/
theorem selKey_lt_of_first (hB : 2 ≤ B) (hρ : IsPriority ρ) {p q : Pt n d} (hp : InBox B p)
    {e₀ : LowerPos n} (hpe : p.2 e₀ = 1) (hqe : q.2 e₀ = 0)
    (hhi : ∀ e, ρ e < ρ e₀ → p.2 e = q.2 e) : selKey B ρ p < selKey B ρ q := by
  refine digitSum_lt_of_first (selExp_injective hρ) (d' := selDigit q) (by omega)
    (selDigit_lt hB hp) (j := .inl e₀) (by simp [selDigit, hpe, hqe]) ?_
  rintro (e | i) h
  · simp only [selExp] at h
    have := hρ.2 e; have := hρ.2 e₀
    simp only [selDigit, hhi e (by omega)]
  · simp only [selExp] at h; omega

end Counting
