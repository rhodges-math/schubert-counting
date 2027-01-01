module

public import SchubertCounting.Paper.CountingPrimeScalar
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.ZMod.Basic

/-!
# Selecting primes: deciding consistency from the tests at single primes

The arithmetic of the selection of primes, for a scalar Laurent polynomial `Δ` and numerators
`𝒩_i` over `ℤ` (`i` ranging over a finite set, `A i` marking the prescribed columns) whose
coefficients are bounded by `B`, and a finite set `P` of primes with `∏ P > 2 B²`. At each prime
the test either discards it or returns an order `δ_p` and a matrix `C^{(p)}` over `𝔽_p`.
* `redMod p F`: the reduction of the coefficients modulo `p`;
* `AbsConsistent Δ 𝒩 A`: `Δ ≠ 0`, every `𝒩_i` vanishes below `δ = ord Δ`, and its coefficient at
  `δ` is nonzero exactly when `A i` (the form of `CostConsistent`);
* `SelAccept`: the acceptance rule: some prime is retained; among the retained primes those of
  smallest order `δ` are selected; their product exceeds `2B`, and for each prescribed `i` some
  selected prime has `C^{(p)}_i ≠ 0`;
* `selAccept_iff`: **acceptance is equivalent to `AbsConsistent`**, given the soundness of the
  test at every retained prime and its completeness.
-/

@[expose] public section

namespace Counting

/-- The reduction modulo `p` of an integer Laurent polynomial. -/
noncomputable def redMod (p : ℕ) (F : ℤ →₀ ℤ) : ℤ →₀ ZMod p :=
  Finsupp.mapRange (Int.cast : ℤ → ZMod p) Int.cast_zero F

/-- Reduction modulo `p`, coefficientwise. -/
@[simp] theorem redMod_apply (p : ℕ) (F : ℤ →₀ ℤ) (k : ℤ) : redMod p F k = (F k : ZMod p) := rfl

variable {ι : Type*}

/-- `Δ ≠ 0`, every `𝒩_i` vanishes below `δ = ord Δ`, and its coefficient at `δ` is nonzero
exactly when `A i`. -/
def AbsConsistent (Δ : ℤ →₀ ℤ) (𝒩 : ι → ℤ →₀ ℤ) (A : ι → Prop) : Prop :=
  ∃ δ, IsLowOrd Δ δ ∧ ∀ i, (∀ k < δ, 𝒩 i k = 0) ∧ (𝒩 i δ ≠ 0 ↔ A i)

/-- **The acceptance rule** of the selection of primes: the least order `δ` among the retained
primes is attained, the selected primes (retained, of order `δ`) have product above `2B`, and
for each prescribed `i` some selected prime has `C^{(p)}_i ≠ 0`. -/
def SelAccept (P : Finset ℕ) (ret : ℕ → Prop) [DecidablePred ret] (dlt : ℕ → ℤ)
    (C : (p : ℕ) → ι → ZMod p) (A : ι → Prop) (B : ℤ) : Prop :=
  ∃ δ, (∃ p ∈ P, ret p ∧ dlt p = δ) ∧ (∀ p ∈ P, ret p → δ ≤ dlt p) ∧
    2 * B < ∏ p ∈ P.filter (fun p => ret p ∧ dlt p = δ), (p : ℤ) ∧
    ∀ i, A i → ∃ p ∈ P, ret p ∧ dlt p = δ ∧ C p i ≠ 0

/-- **Soundness of the test at one prime** at a retained prime, in the abstract form: `Δ ≢ 0` with
order `δ_p`, every numerator vanishes below `δ_p`, its coefficient at `δ_p` is `([π^{δ_p}] Δ) C_i`,
and `C_i = 0` off the prescribed columns. -/
def PrimeSoundAbs (p : ℕ) (Δ : ℤ →₀ ℤ) (𝒩 : ι → ℤ →₀ ℤ) (A : ι → Prop) (δ : ℤ)
    (C : ι → ZMod p) : Prop :=
  IsLowOrd (redMod p Δ) δ ∧ ∀ i, (∀ k < δ, redMod p (𝒩 i) k = 0) ∧
    redMod p (𝒩 i) δ = redMod p Δ δ * C i ∧ (¬ A i → C i = 0)

/-- An integer divisible by the primes of `S`, of absolute value below their product, is zero. -/
theorem eq_zero_of_primes_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {x : ℤ}
    (hdvd : ∀ p ∈ S, (p : ℤ) ∣ x) (hlt : |x| < ∏ p ∈ S, (p : ℤ)) : x = 0 := by
  refine Int.eq_zero_of_abs_lt_dvd (Finset.prod_dvd_of_coprime ?_ hdvd) hlt
  intro p hp q hq hpq
  exact Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq)

/-- The product of the primes dividing a nonzero integer is at most its absolute value. -/
theorem prod_primes_dvd_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {x : ℤ} (hx : x ≠ 0)
    (hdvd : ∀ p ∈ S, (p : ℤ) ∣ x) : ∏ p ∈ S, (p : ℤ) ≤ |x| := by
  have hd : (∏ p ∈ S, (p : ℤ)) ∣ x := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd
    intro p hp q hq hpq
    exact Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq)
  have hpos : 0 < ∏ p ∈ S, (p : ℤ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hS p hp).pos
  rw [← abs_of_pos hpos]
  exact Int.le_of_dvd (abs_pos.2 hx) ((abs_dvd_abs _ _).2 hd)

/-- A coefficient vanishing modulo `p`. -/
theorem dvd_of_redMod {p : ℕ} {F : ℤ →₀ ℤ} {k : ℤ} (h : redMod p F k = 0) : (p : ℤ) ∣ F k :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h

/-- A coefficient not vanishing modulo `p`. -/
theorem redMod_ne_zero {p : ℕ} {F : ℤ →₀ ℤ} {k : ℤ} (h : ¬ (p : ℤ) ∣ F k) : redMod p F k ≠ 0 :=
  fun h0 => h (dvd_of_redMod h0)

/-- Products of primes are positive. -/
theorem prod_primes_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < ∏ p ∈ S, (p : ℤ) :=
  Finset.prod_pos fun p hp => by exact_mod_cast (hS p hp).pos

/-- A product over a smaller set of primes is smaller. -/
theorem prod_primes_le_of_subset {S T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (hST : S ⊆ T) :
    ∏ p ∈ S, (p : ℤ) ≤ ∏ p ∈ T, (p : ℤ) :=
  Int.le_of_dvd (prod_primes_pos hT) (Finset.prod_dvd_prod_of_subset _ _ _ hST)

variable (P : Finset ℕ) (ret : ℕ → Prop) [DecidablePred ret] (dlt : ℕ → ℤ)
  (C : (p : ℕ) → ι → ZMod p) (A : ι → Prop) (B : ℤ) (Δ : ℤ →₀ ℤ) (𝒩 : ι → ℤ →₀ ℤ)

/-- **Acceptance implies consistency**: at the selected primes all coefficients below `δ`
vanish modulo every selected prime, hence over `ℤ`; the coefficient of `Δ` at `δ` is nonzero;
the prescribed numerators are nonzero by the support test and the others vanish. -/
theorem absConsistent_of_selAccept (hP : ∀ p ∈ P, p.Prime) (hB0 : 0 ≤ B)
    (hBΔ : ∀ k, |Δ k| ≤ B) (hB𝒩 : ∀ i k, |𝒩 i k| ≤ B)
    (hsound : ∀ p ∈ P, ret p → PrimeSoundAbs p Δ 𝒩 A (dlt p) (C p))
    (hacc : SelAccept P ret dlt C A B) : AbsConsistent Δ 𝒩 A := by
  obtain ⟨δ, ⟨p₀, hp₀, hr₀, hd₀⟩, -, hprod, hcov⟩ := hacc
  set S := P.filter fun p => ret p ∧ dlt p = δ
  have hS : ∀ p ∈ S, p.Prime := fun p hp => hP p (Finset.mem_filter.1 hp).1
  have hsS : ∀ p ∈ S, PrimeSoundAbs p Δ 𝒩 A δ (C p) := fun p hp => by
    obtain ⟨hpP, hr, hd⟩ := Finset.mem_filter.1 hp
    rw [← hd]; exact hsound p hpP hr
  have hzero : ∀ x : ℤ, |x| ≤ B → (∀ p ∈ S, (p : ℤ) ∣ x) → x = 0 := fun x hx hd =>
    eq_zero_of_primes_dvd hS hd (by linarith)
  have hs₀ := hsound p₀ hp₀ hr₀
  rw [hd₀] at hs₀
  refine ⟨δ, ⟨fun h => hs₀.1.1 (by simp [h]), fun k hk => hzero _ (hBΔ k) fun p hp =>
    dvd_of_redMod ((hsS p hp).1.2 k hk)⟩, fun i => ⟨fun k hk => hzero _ (hB𝒩 i k) fun p hp =>
    dvd_of_redMod (((hsS p hp).2 i).1 k hk), ⟨fun hne => ?_, fun hA => ?_⟩⟩⟩
  · by_contra hA
    apply hne
    refine hzero _ (hB𝒩 i δ) fun p hp => dvd_of_redMod ?_
    obtain ⟨-, h2, h3⟩ := (hsS p hp).2 i
    rw [h2, h3 hA, mul_zero]
  · obtain ⟨p, hpP, hr, hd, hC⟩ := hcov i hA
    have hsp := hsound p hpP hr
    rw [hd] at hsp
    have : Fact p.Prime := ⟨hP p hpP⟩
    intro h0
    have h2 := ((hsp.2 i).2.1)
    rw [redMod_apply, h0, Int.cast_zero] at h2
    exact mul_ne_zero hsp.1.1 hC h2.symm

/-- **Consistency implies acceptance**: the primes dividing the leading coefficient of `Δ` have
product at most `B`; all others are retained and return the true order, which no retained prime
undercuts; so the selected product exceeds `2B`, and no prescribed numerator coefficient can
vanish modulo every selected prime. -/
theorem selAccept_of_absConsistent (hP : ∀ p ∈ P, p.Prime)
    (hBΔ : ∀ k, |Δ k| ≤ B) (hB𝒩 : ∀ i k, |𝒩 i k| ≤ B) (hprod : 2 * B ^ 2 < ∏ p ∈ P, (p : ℤ))
    (hsound : ∀ p ∈ P, ret p → PrimeSoundAbs p Δ 𝒩 A (dlt p) (C p))
    (hcomp : AbsConsistent Δ 𝒩 A → ∀ δ, IsLowOrd Δ δ → ∀ p ∈ P, ¬ (p : ℤ) ∣ Δ δ → ret p)
    (hcons : AbsConsistent Δ 𝒩 A) : SelAccept P ret dlt C A B := by
  have hcomp := hcomp hcons
  obtain ⟨δ, hlo, hnum⟩ := hcons
  have hB1 : 1 ≤ B := (Int.one_le_abs hlo.1).trans (hBΔ δ)
  set G := P.filter fun p : ℕ => ¬ (p : ℤ) ∣ Δ δ
  set Bad := P.filter fun p : ℕ => (p : ℤ) ∣ Δ δ
  have hBad : ∏ p ∈ Bad, (p : ℤ) ≤ B :=
    (prod_primes_dvd_le (fun p hp => hP p (Finset.mem_filter.1 hp).1) hlo.1
      fun p hp => (Finset.mem_filter.1 hp).2).trans (hBΔ δ)
  have hsplit : (∏ p ∈ G, (p : ℤ)) * ∏ p ∈ Bad, (p : ℤ) = ∏ p ∈ P, (p : ℤ) := by
    rw [mul_comm]
    exact Finset.prod_filter_mul_prod_filter_not P _ _
  have hBadpos := prod_primes_pos (S := Bad) fun p hp => hP p (Finset.mem_filter.1 hp).1
  have hG : 2 * B < ∏ p ∈ G, (p : ℤ) := by
    by_contra hle
    push Not at hle
    have : ∏ p ∈ P, (p : ℤ) ≤ 2 * B * B := by
      rw [← hsplit]
      exact mul_le_mul hle hBad hBadpos.le (by linarith)
    nlinarith
  -- every retained prime has order at least `δ`, the good ones exactly `δ`
  have hge : ∀ p ∈ P, ret p → δ ≤ dlt p := fun p hp hr => by
    by_contra hlt
    exact (hsound p hp hr).1.1 (by rw [redMod_apply, hlo.2 _ (not_le.1 hlt), Int.cast_zero])
  have hgood : ∀ p ∈ G, ret p ∧ dlt p = δ := fun p hp => by
    obtain ⟨hpP, hnd⟩ := Finset.mem_filter.1 hp
    have hr := hcomp δ hlo p hpP hnd
    refine ⟨hr, le_antisymm ?_ (hge p hpP hr)⟩
    by_contra hlt
    exact redMod_ne_zero hnd ((hsound p hpP hr).1.2 δ (not_le.1 hlt))
  set S := P.filter fun p => ret p ∧ dlt p = δ
  have hGS : G ⊆ S := fun p hp => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, hgood p hp⟩
  have hS : ∀ p ∈ S, p.Prime := fun p hp => hP p (Finset.mem_filter.1 hp).1
  have hSprod : 2 * B < ∏ p ∈ S, (p : ℤ) := hG.trans_le (prod_primes_le_of_subset hS hGS)
  have hGne : G.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.prod_empty] at hG
    linarith
  obtain ⟨g, hg⟩ := hGne
  refine ⟨δ, ⟨g, (Finset.mem_filter.1 hg).1, hgood g hg⟩, hge, hSprod, fun i hA => ?_⟩
  by_contra hno
  push Not at hno
  apply (hnum i).2.2 hA
  refine eq_zero_of_primes_dvd hS (fun p hp => ?_) (by linarith [hB𝒩 i δ])
  obtain ⟨hpP, hr, hd⟩ := Finset.mem_filter.1 hp
  have hsp := hsound p hpP hr
  rw [hd] at hsp
  refine dvd_of_redMod ?_
  rw [(hsp.2 i).2.1, hno p hpP hr hd, mul_zero]

/-- **The selection decides consistency**, given the soundness and completeness of the test at
one prime. -/
theorem selAccept_iff (hP : ∀ p ∈ P, p.Prime) (hB0 : 0 ≤ B)
    (hBΔ : ∀ k, |Δ k| ≤ B) (hB𝒩 : ∀ i k, |𝒩 i k| ≤ B) (hprod : 2 * B ^ 2 < ∏ p ∈ P, (p : ℤ))
    (hsound : ∀ p ∈ P, ret p → PrimeSoundAbs p Δ 𝒩 A (dlt p) (C p))
    (hcomp : AbsConsistent Δ 𝒩 A → ∀ δ, IsLowOrd Δ δ → ∀ p ∈ P, ¬ (p : ℤ) ∣ Δ δ → ret p) :
    SelAccept P ret dlt C A B ↔ AbsConsistent Δ 𝒩 A :=
  ⟨absConsistent_of_selAccept P ret dlt C A B Δ 𝒩 hP hB0 hBΔ hB𝒩 hsound,
    selAccept_of_absConsistent P ret dlt C A B Δ 𝒩 hP hBΔ hB𝒩 hprod hsound hcomp⟩

end Counting
