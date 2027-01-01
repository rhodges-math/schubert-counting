module

public import SchubertCounting.LinearProgramming.Vectors.Loop
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.GeomSum
public import Complexitylib.Classes.Containments.Internal.BinArith
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Tactic.ComputeDegree

/-!
# Powers modulo a polynomial by repeated squaring

For `q`, `b` over a field and an exponent given by its binary digits `E` (least significant
first, `Complexity.binValLE`), repeated squaring reads the digits from the most significant one:
`acc ↦ acc² % q`, then `acc ↦ acc b % q` if the digit is `1` (`FPPolynomials.pmStep`). After
`k` steps `acc = b^v % q` for the value `v` of the top `k` digits, so the run returns
`b^(binValLE E) % q` (`FPPolynomials.pmRun_eq`).

## Main results

* `FPPolynomials.mod_mul_mod`, `FPPolynomials.pow_mod_mod`: reduction modulo `q` commutes with
  products and powers.
* `FPPolynomials.pmRun_eq`: **repeated squaring computes `b^e % q`.**
-/

@[expose] public section

namespace FPPolynomials

open Polynomial LinearProgramming Complexity

variable {K : Type*} [Field K]

/-- Reducing a factor modulo `q` does not change the product modulo `q`. -/
theorem mod_mul_mod (x y q : K[X]) : x % q * y % q = x * y % q :=
  mod_eq_of_dvd_sub ⟨-(x / q) * y, by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩

/-- Reducing a factor modulo `q` does not change the product modulo `q`. -/
theorem mul_mod_mod (x y q : K[X]) : x * (y % q) % q = x * y % q := by
  rw [mul_comm, mod_mul_mod, mul_comm]

/-- Reducing the base modulo `q` does not change a power modulo `q`. -/
theorem pow_mod_mod (b q : K[X]) (n : ℕ) : (b % q) ^ n % q = b ^ n % q :=
  mod_eq_of_dvd_sub (dvd_trans ⟨-(b / q), by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩
    (sub_dvd_pow_sub_pow _ _ n))

/-- The digit read at step `k` of repeated squaring: digit `|E| - 1 - k` of `E`. -/
def pmBit (E : List Bool) (k : ℕ) : Bool := E[E.length - 1 - k]?.getD false

/-- **One step of repeated squaring**: square modulo `q`, then multiply by `b` modulo `q` if
the digit is `1`. -/
noncomputable def pmStep (q b : K[X]) (bit : Bool) (acc : K[X]) : K[X] :=
  if bit then acc * acc % q * b % q else acc * acc % q

/-- **Repeated squaring** over the digits of `E`, from `1 % q`. -/
noncomputable def pmRun (q b : K[X]) (E : List Bool) : K[X] :=
  loopN (fun k acc => pmStep q b (pmBit E k) acc) E.length (1 % q)

/-- After `k` steps the state is `b^v % q`, `v` the value of the top `k` digits. -/
theorem pmRun_inv (q b : K[X]) (E : List Bool) :
    ∀ k ≤ E.length, loopN (fun k acc => pmStep q b (pmBit E k) acc) k (1 % q) =
      b ^ binValLE (E.drop (E.length - k)) % q
  | 0, _ => by simp [binValLE]
  | k + 1, hk => by
    rw [loopN_succ, pmRun_inv q b E k (by omega)]
    have hlt : E.length - (k + 1) < E.length := by omega
    have hbit : pmBit E k = E[E.length - (k + 1)] := by
      rw [pmBit, show E.length - 1 - k = E.length - (k + 1) by omega,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [List.drop_eq_getElem_cons hlt, show E.length - (k + 1) + 1 = E.length - k by omega,
      binValLE_cons, hbit]
    set v := binValLE (E.drop (E.length - k))
    have hsq : b ^ v % q * (b ^ v % q) % q = b ^ (2 * v) % q := by
      rw [mod_mul_mod, mul_mod_mod, ← pow_add, two_mul]
    unfold pmStep
    cases E[E.length - (k + 1)]
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_add]
      exact hsq
    · simp only [↓reduceIte, Bool.toNat_true]
      rw [hsq, mod_mul_mod, ← pow_succ, Nat.add_comm]

/-- **Repeated squaring computes `b^e % q`**, `e = binValLE E`. -/
theorem pmRun_eq (q b : K[X]) (E : List Bool) : pmRun q b E = b ^ binValLE E % q := by
  rw [pmRun, pmRun_inv q b E E.length le_rfl, Nat.sub_self, List.drop_zero]

end FPPolynomials
