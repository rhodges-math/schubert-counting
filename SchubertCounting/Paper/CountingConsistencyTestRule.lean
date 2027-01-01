module

public import SchubertCounting.Paper.CountingPrimeSpec
public import SchubertCounting.Paper.CountingPrimeBound
public import SchubertCounting.Paper.CountingPrimePrefix

/-!
# The acceptance rule of Theorem 6.16

The test of Theorem 6.16 runs a test `g` at one prime on consecutive primes, starting
at two and stopping when their product exceeds `2B₀²`. It applies the acceptance rule
(`SelRule`): some prime `q` is retained with the least order `δ` among the retained primes, the
retained primes of order `δ` have product above `2B₀` (`B₀ = coeffBound N``= s! M₀^s`), and for
each position `e` (index `t < N`) one of them has `C_{e, j(e)} ≠ 0`.

`selRule_iff`: **the rule accepts exactly the consistent labels**, given the specification of the
test at every prime (proof of Theorem 6.16 assuming a test at one prime).
-/

@[expose] public section

namespace Counting

open Complexity Finset

/-- The output of the test at one prime `p`, in unary. -/
def primeOut (g : List Bool → List Bool) (y : List Bool) (p : ℕ) : List Bool :=
  g (pair y (List.replicate p true))

/-- The bound on the binary length of `2B₀²`. -/
def bitBound (N : ℕ) : ℕ := 4 * (N + 1) ^ 2 + 2

/-- The polynomial search cap for the consecutive primes of §6. -/
def primeCap (N : ℕ) : ℕ := primeLimit (bitBound N)

/-- The exclusive bound of the shortest consecutive-prime prefix in §6. -/
def primeCutoff (N : ℕ) : ℕ := primePrefix (2 * coeffBound N ^ 2) (primeCap N)

/-- Retention at a prime is decidable. -/
instance (o : List Bool) : Decidable (primeKept o) := inferInstanceAs (Decidable (_ = _))

/-- Nonvanishing at a position is decidable. -/
instance (o : List Bool) (t : ℕ) : Decidable (primeNz o t) := inferInstanceAs (Decidable (_ = _))

/-- **The acceptance rule** on the outputs at the primes below `primeCutoff N`. -/
def SelRule (g : List Bool → List Bool) (y : List Bool) (N : ℕ) : Prop :=
  ∃ q < primeCutoff N, q.Prime ∧ primeKept (primeOut g y q) ∧
    (∀ p < primeCutoff N, p.Prime → primeKept (primeOut g y p) →
      primeOrd (primeOut g y q) ≤ primeOrd (primeOut g y p)) ∧
    2 * (coeffBound N : ℤ) < ∏ p ∈ range (primeCutoff N),
      (if p.Prime ∧ primeKept (primeOut g y p) ∧
          primeOrd (primeOut g y p) = primeOrd (primeOut g y q) then (p : ℤ) else 1) ∧
    ∀ t < N, ∃ p < primeCutoff N, p.Prime ∧ primeKept (primeOut g y p) ∧
      primeOrd (primeOut g y p) = primeOrd (primeOut g y q) ∧ primeNz (primeOut g y p) t

/-- `2B₀² < 2^K`. -/
theorem two_mul_sq_lt (N : ℕ) : 2 * coeffBound N ^ 2 < 2 ^ bitBound N := by
  have hf : (N + 1).factorial ≤ 2 ^ ((N + 1) * (N + 1)) := by
    refine (Nat.factorial_le_pow _).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have hB : coeffBound N ≤ 2 ^ ((N + 1) * (N + 1) + N * (N + 1)) := by
    rw [coeffBound, ← pow_mul, pow_add]
    exact Nat.mul_le_mul_right _ hf
  calc 2 * coeffBound N ^ 2 ≤ 2 * (2 ^ ((N + 1) * (N + 1) + N * (N + 1))) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _)
    _ = 2 ^ (2 * ((N + 1) * (N + 1) + N * (N + 1)) + 1) := by rw [← pow_mul]; ring
    _ < 2 ^ bitBound N := Nat.pow_lt_pow_right (by norm_num) (by unfold bitBound; nlinarith)

private theorem primeCap_suffices (N : ℕ) : 2 * coeffBound N ^ 2 < primeProduct (primeCap N) :=
  lt_prod_primesBelow (two_mul_sq_lt N)

/-- The §6 prime product exceeds `2B₀²`. -/
theorem primeCutoff_prod_gt (N : ℕ) : 2 * coeffBound N ^ 2 < primeProduct (primeCutoff N) :=
  lt_primeProduct_prefix (primeCap_suffices N)

private theorem primeThreshold_pos (N : ℕ) : 0 < 2 * coeffBound N ^ 2 := by
  unfold coeffBound
  positivity

attribute [local irreducible] primeCutoff

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)}
  (hL : L.IsLabel z) (hn : 0 < n) (g : List Bool → List Bool) (y : List Bool)

/-- The specification of the test at one prime, at all primes, for one input. -/
def PrimeFacts : Prop :=
  ∀ p, p.Prime → (primeKept (primeOut g y p) → PrimeSound hL p (primeOut g y p)) ∧
    (IsConsistent a a' z stdWeight L → ∀ δ, IsLowOrd (primeDelta a a' z L) δ →
      ¬ (p : ℤ) ∣ primeDelta a a' z L δ → primeKept (primeOut g y p))

variable {hL g y}

open Classical in
/-- The matrices `C^{(p)}` returned at the retained primes. -/
noncomputable def primeMat (h : PrimeFacts hL g y) (p : ℕ) : LowerPos n × AllowedPos z → ZMod p :=
  if hp : p.Prime ∧ primeKept (primeOut g y p) then Classical.choose ((h p hp.1).1 hp.2) else 0

/-- The coefficients chosen at a retained prime satisfy the soundness part of the specification of
the test at one prime. -/
theorem primeMat_spec (h : PrimeFacts hL g y) {p : ℕ} (hp : p.Prime)
    (hk : primeKept (primeOut g y p)) :
    PrimeSoundAbs p (primeDelta a a' z L) (primeNum a a' z L) (primeCols a a' z L)
        (primeOrd (primeOut g y p)) (primeMat h p) ∧
      ∀ e, (primeNz (primeOut g y p) (posIdx n e) ↔ primeMat h p (e, labelCol hL e) ≠ 0) := by
  have hs := Classical.choose_spec ((h p hp).1 hk)
  simp only [primeMat, hp, hk, and_self, ↓reduceDIte]
  exact ⟨hs.1, hs.2.2⟩

include hn in
/-- **The rule accepts exactly the consistent labels** (proof of Theorem 6.16 assuming
a test at one prime). -/
theorem selRule_iff (h : PrimeFacts hL g y) :
    SelRule g y (numLower n) ↔ IsConsistent a a' z stdWeight L := by
  classical
  set N := numLower n
  set P := primesBelow (primeCutoff N)
  have hP : ∀ p ∈ P, p.Prime := fun p hp => prime_of_mem_primesBelow hp
  have hmemP : ∀ {p}, p ∈ P ↔ p < primeCutoff N ∧ p.Prime := by
    intro p; simp [P, primesBelow]
  have hprod : 2 * (coeffBound N : ℤ) ^ 2 < ∏ p ∈ P, (p : ℤ) := by
    have h1 := primeCutoff_prod_gt N
    have h2 : ((2 * coeffBound N ^ 2 : ℕ) : ℤ) < ((∏ p ∈ P, p : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h2
    exact h2
  have hsound : ∀ p ∈ P, primeKept (primeOut g y p) →
      PrimeSoundAbs p (primeDelta a a' z L) (primeNum a a' z L) (primeCols a a' z L)
        (primeOrd (primeOut g y p)) (primeMat h p) :=
    fun p hp hk => (primeMat_spec h (hP p hp) hk).1
  have hcomp : AbsConsistent (primeDelta a a' z L) (primeNum a a' z L) (primeCols a a' z L) →
      ∀ δ, IsLowOrd (primeDelta a a' z L) δ → ∀ p ∈ P,
        ¬ (p : ℤ) ∣ primeDelta a a' z L δ → primeKept (primeOut g y p) :=
    fun hc δ hδ p hp hnd =>
      (h p (hP p hp)).2 ((isConsistent_iff_absConsistent hL hn).2 hc) δ hδ hnd
  have key := selAccept_iff P (fun p => primeKept (primeOut g y p))
    (fun p => primeOrd (primeOut g y p)) (primeMat h) (primeCols a a' z L) (coeffBound N)
    (primeDelta a a' z L) (primeNum a a' z L) hP (Int.natCast_nonneg _)
    (fun k => abs_scalarDelta_le hL _ k) (fun i k => abs_scaledNum_le hL _ _ i.1 i.2 k)
    hprod hsound hcomp
  rw [isConsistent_iff_absConsistent hL hn, ← key]
  have hfilt : ∀ δ : ℤ, ∏ p ∈ P.filter (fun p => primeKept (primeOut g y p) ∧
      primeOrd (primeOut g y p) = δ), (p : ℤ) = ∏ p ∈ range (primeCutoff N),
        (if p.Prime ∧ primeKept (primeOut g y p) ∧ primeOrd (primeOut g y p) = δ
          then (p : ℤ) else 1) := fun δ => by
    rw [show P = (range (primeCutoff N)).filter Nat.Prime from rfl, Finset.filter_filter,
      Finset.prod_filter]
  have hcol : ∀ e f, primeCols a a' z L (e, f) ↔ f = labelCol hL e := fun e f => by
    refine ⟨fun hA => anchorRows_injective hL.card_anchor ?_, fun hf => ?_⟩
    · rw [anchorRows_labelCol]; exact hA
    · rw [hf]; exact anchorRows_labelCol hL e
  constructor
  · rintro ⟨q, hq, hqp, hqk, hmin, hpr, hcov⟩
    refine ⟨primeOrd (primeOut g y q), ⟨q, hmemP.2 ⟨hq, hqp⟩, hqk, rfl⟩,
      fun p hp hk => hmin p (hmemP.1 hp).1 (hmemP.1 hp).2 hk, by rw [hfilt]; exact hpr, ?_⟩
    rintro ⟨e, f⟩ hA
    rw [hcol] at hA
    subst hA
    obtain ⟨p, hp, hpp, hpk, hpo, hnz⟩ := hcov _ (posIdx n e).2
    exact ⟨p, hmemP.2 ⟨hp, hpp⟩, hpk, hpo, ((primeMat_spec h hpp hpk).2 e).1 hnz⟩
  · rintro ⟨δ, ⟨q, hqP, hqk, hqδ⟩, hmin, hpr, hcov⟩
    subst hqδ
    refine ⟨q, (hmemP.1 hqP).1, (hmemP.1 hqP).2, hqk,
      fun p hp hpp hk => hmin p (hmemP.2 ⟨hp, hpp⟩) hk, by rw [← hfilt]; exact hpr,
      fun t ht => ?_⟩
    set e := (posIdx n).symm ⟨t, ht⟩
    obtain ⟨p, hpP, hpk, hpo, hC⟩ := hcov (e, labelCol hL e) ((hcol e _).2 rfl)
    refine ⟨p, (hmemP.1 hpP).1, (hmemP.1 hpP).2, hpk, hpo, ?_⟩
    have := ((primeMat_spec h (hmemP.1 hpP).2 hpk).2 e).2 hC
    simpa [e] using this

end Counting
