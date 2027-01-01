module

public import SchubertCounting.FPPolynomials.Gcd

/-!
# The extended Euclidean algorithm

The extended Euclidean algorithm keeps, next to Euclid's pair `(a, b)`, the pairs `(sa, sb)` and
`(ta, tb)` with `a = sa f + ta g` and `b = sb f + tb g`. With `q = b / a`, one step applies
`FPPolynomials.mq q : (x, y) ↦ (y - q x, x)` to the three pairs (`FPPolynomials.xStep`); on
`(a, b)` this is Euclid's step, since `b - q a = b % a`. So after `N` steps from
`((f, g), (1, 0), (0, 1))` with `deg f, deg g < N`, the second entries are `gcd f g`, `s`, `t`
with `gcd f g = s f + t g` (`FPPolynomials.xRun_spec`).

All entries keep degree `< N`: for each coefficient pair `(x, y)` the degrees of `x a`, `x b`,
`y a`, `y b` stay `< N` (`FPPolynomials.XInv`; the classical bounds `deg s_i + deg r_{i-1} ≤
deg g`), because `deg q + deg a = deg b` when `q ≠ 0`.

## Main results

* `FPPolynomials.xRun_spec`: **Bezout coefficients of degree `< N`** from `N` steps.
-/

@[expose] public section

namespace FPPolynomials

open Polynomial LinearProgramming

variable {K : Type*} [Field K]

/-- The map `(x, y) ↦ (y - q x, x)` of one step of the extended Euclidean algorithm. -/
noncomputable def mq (q : K[X]) (p : K[X] × K[X]) : K[X] × K[X] := (p.2 - q * p.1, p.1)

/-- **The degree invariant** for a coefficient pair `(x, y)` next to Euclid's pair `(a, b)`. -/
def XInv (N : ℕ) (a b x y : K[X]) : Prop :=
  (x * a).degree < N ∧ (x * b).degree < N ∧ (y * a).degree < N ∧ (y * b).degree < N ∧
    x.degree < N ∧ y.degree < N

/-- Multiplying by a polynomial of smaller degree gives a smaller degree. -/
theorem degree_mul_le_mul {p r a : K[X]} (h : r.degree ≤ a.degree) :
    (p * r).degree ≤ (p * a).degree := by
  rw [degree_mul, degree_mul]
  exact add_le_add le_rfl h

/-- Multiplying by a nonzero polynomial does not lower the degree. -/
theorem degree_le_mul {p a : K[X]} (ha : a ≠ 0) : p.degree ≤ (p * a).degree := by
  rw [degree_mul]
  exact le_add_of_nonneg_right (zero_le_degree_iff.mpr ha)

/-- `deg (b / a) + deg a ≤ deg b`, in the form used by the invariant. -/
theorem degree_div_mul_le {a b : K[X]} (ha : a ≠ 0) (x : K[X]) :
    (b / a * (x * a)).degree ≤ (x * b).degree := by
  by_cases hq : b / a = 0
  · rw [hq, zero_mul, degree_zero]
    exact bot_le
  · have hab : a.degree ≤ b.degree := not_lt.mp fun h => hq ((Polynomial.div_eq_zero_iff ha).mpr h)
    rw [show b / a * (x * a) = x * (a * (b / a)) by ring, degree_mul, degree_mul,
      degree_add_div ha hab, degree_mul]

/-- **One step keeps the degree invariant.** -/
theorem xInv_mq {N : ℕ} {a b x y : K[X]} (ha : a ≠ 0) (h : XInv N a b x y) :
    XInv N (b - b / a * a) a (y - b / a * x) x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hr : (b - b / a * a).degree ≤ a.degree := by
    rw [mul_comm, ← EuclideanDomain.mod_eq_sub_mul_div]
    exact (degree_mod_lt b ha).le
  have hya : ((y - b / a * x) * a).degree < N := by
    rw [show (y - b / a * x) * a = y * a - b / a * (x * a) by ring]
    exact (degree_sub_le _ _).trans_lt (max_lt h3 ((degree_div_mul_le ha x).trans_lt h2))
  refine ⟨(degree_mul_le_mul hr).trans_lt hya, hya, (degree_mul_le_mul hr).trans_lt h1, h1,
    (degree_sub_le _ _).trans_lt (max_lt h6 ?_), h5⟩
  exact (degree_le_mul ha).trans_lt
    (by rw [mul_assoc]; exact (degree_div_mul_le ha x).trans_lt h2)

variable [DecidableEq K]

/-- **One step of the extended Euclidean algorithm** on `((a, b), (sa, sb), (ta, tb))`. -/
noncomputable def xStep (s : (K[X] × K[X]) × (K[X] × K[X]) × (K[X] × K[X])) :
    (K[X] × K[X]) × (K[X] × K[X]) × (K[X] × K[X]) :=
  if s.1.1 = 0 then s else (mq (s.1.2 / s.1.1) s.1, mq (s.1.2 / s.1.1) s.2.1,
    mq (s.1.2 / s.1.1) s.2.2)

/-- The run of `k` steps from `((f, g), (1, 0), (0, 1))`. -/
noncomputable def xRun (f g : K[X]) (k : ℕ) : (K[X] × K[X]) × (K[X] × K[X]) × (K[X] × K[X]) :=
  loopN (fun _ s => xStep s) k ((f, g), (1, 0), (0, 1))

/-- On `(a, b)` the extended algorithm is Euclid's algorithm. -/
theorem xRun_fst (f g : K[X]) (k : ℕ) :
    (xRun f g k).1 = loopN (fun _ s => gcdStep s) k (f, g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xRun, loopN_succ, ← xRun, loopN_succ, ← ih]
    unfold xStep gcdStep
    split_ifs with h
    · rfl
    · simp only [mq, EuclideanDomain.mod_eq_sub_mul_div, mul_comm]

/-- **The Bezout relations** `a = sa f + ta g`, `b = sb f + tb g` along the run. -/
theorem xRun_bezout (f g : K[X]) (k : ℕ) :
    (xRun f g k).1.1 = (xRun f g k).2.1.1 * f + (xRun f g k).2.2.1 * g ∧
      (xRun f g k).1.2 = (xRun f g k).2.1.2 * f + (xRun f g k).2.2.2 * g := by
  induction k with
  | zero => simp [xRun]
  | succ k ih =>
    rw [xRun, loopN_succ, ← xRun]
    obtain ⟨h1, h2⟩ := ih
    unfold xStep
    split_ifs with h
    · exact ⟨h1, h2⟩
    · simp only [mq]
      exact ⟨by rw [h1, h2]; ring, h1⟩

/-- **The degree invariant along the run**, for both coefficient pairs. -/
theorem xRun_inv {N : ℕ} (hN : 0 < N) {f g : K[X]} (hf : f.degree < N) (hg : g.degree < N)
    (k : ℕ) :
    XInv N (xRun f g k).1.1 (xRun f g k).1.2 (xRun f g k).2.1.1 (xRun f g k).2.1.2 ∧
      XInv N (xRun f g k).1.1 (xRun f g k).1.2 (xRun f g k).2.2.1 (xRun f g k).2.2.2 := by
  have h0 : (0 : WithBot ℕ) < N := by exact_mod_cast hN
  have hb : (⊥ : WithBot ℕ) < N := WithBot.bot_lt_coe N
  induction k with
  | zero =>
    simp only [xRun, loopN_zero, XInv, one_mul, zero_mul, degree_zero, degree_one]
    exact ⟨⟨hf, hg, hb, hb, h0, hb⟩, ⟨hb, hb, hf, hg, hb, h0⟩⟩
  | succ k ih =>
    rw [xRun, loopN_succ, ← xRun]
    unfold xStep
    split_ifs with h
    · exact ih
    · simp only [mq]
      exact ⟨xInv_mq h ih.1, xInv_mq h ih.2⟩

/-- **The extended Euclidean algorithm**: after `N` steps from `((f, g), (1, 0), (0, 1))`, with
`deg f, deg g < N`, the second entries are `gcd f g`, `s`, `t` with `gcd f g = s f + t g` and
`deg s, deg t < N`. -/
theorem xRun_spec {N : ℕ} (hN : 0 < N) {f g : K[X]} (hf : f.degree < N) (hg : g.degree < N) :
    (xRun f g N).1.2 = EuclideanDomain.gcd f g ∧
      EuclideanDomain.gcd f g = (xRun f g N).2.1.2 * f + (xRun f g N).2.2.2 * g ∧
      (xRun f g N).2.1.2.degree < N ∧ (xRun f g N).2.2.2.degree < N := by
  have h1 : (xRun f g N).1.2 = EuclideanDomain.gcd f g := by rw [xRun_fst, gcdRun_snd hf hg]
  obtain ⟨hs, ht⟩ := xRun_inv hN hf hg N
  refine ⟨h1, ?_, hs.2.2.2.2.2, ht.2.2.2.2.2⟩
  rw [← h1]
  exact (xRun_bezout f g N).2

end FPPolynomials
