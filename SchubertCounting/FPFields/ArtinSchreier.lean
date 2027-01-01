module

public import SchubertCounting.FPFields.FactorMath

/-!
# Extensions of degree `p₀`: the mathematics

Let `K` be a finite field with `|K| = p^D` over `𝔽_p`. The trace of `c ∈ K` to `𝔽_p` is
`tr c = Σ_{j<D} c^{p^j}` (`FPFields.trK`). We choose `c` of nonzero trace by testing a
basis over the prime field (`FPFields.exists_trK_ne`: the trace polynomial is nonzero of degree less
than `|K|`); on the roots of `z^p - z - c` the `|K|`-th power map is translation by `tr c`, so
every root has degree `p` over `K` and `z^p - z - c` is irreducible
(`FPFields.asPoly_irreducible`).
-/

@[expose] public section

namespace FPFields

open Polynomial Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- The trace to `𝔽_p` for a field with `p^D` elements: `Σ_{j<D} c^{p^j}`. -/
def trK {R : Type*} [CommRing R] (p D : ℕ) (c : R) : R := ∑ j ∈ range D, c ^ p ^ j

/-- The polynomial `z^p - z - c`. -/
noncomputable def asPoly {R : Type*} [CommRing R] (c : R) : R[X] := X ^ p - (X + C c)

/-- Iterated `p`-th powers of a root of `z^p - z - γ`. -/
theorem pow_pow_of_as {R : Type*} [CommRing R] [CharP R p] {α γ : R}
    (h : α ^ p = α + γ) (k : ℕ) : α ^ p ^ k = α + ∑ j ∈ range k, γ ^ p ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, h, sum_pow_char, sum_range_succ', pow_zero,
      pow_one, add_assoc, add_comm γ]
    simp only [← pow_mul, ← pow_succ]

variable {K : Type*} [Field K] [Algebra (ZMod p) K] [Fintype K] {D : ℕ}
  (hcard : Fintype.card K = p ^ D)

omit [Fintype K] in
/-- A field over `𝔽_p` has characteristic `p`. -/
theorem charP_of_zmod : CharP K p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p

include hcard

omit [Fintype K] hcard in
/-- The trace is additive. -/
theorem trK_add (x y : K) : trK p D (x + y) = trK p D x + trK p D y := by
  have := charP_of_zmod (p := p) (K := K)
  simp only [trK, add_pow_char_pow, sum_add_distrib]

omit [Fintype K] hcard in
/-- The trace is `𝔽_p`-linear. -/
theorem trK_smul (s : ZMod p) (x : K) : trK p D (s • x) = s • trK p D x := by
  simp only [trK, smul_sum, smul_pow, ZMod.pow_card_pow]

/-- **Some basis vector has nonzero trace**: the trace polynomial is nonzero of degree less than
`|K|`. -/
theorem exists_trK_ne (b : Module.Basis (Fin D) (ZMod p) K) :
    ∃ i : Fin D, trK p D (b i) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | h
    · rw [pow_zero] at hcard; exact absurd hcard (Fintype.one_lt_card).ne'
    · exact h
  have hzero : ∀ x : K, trK p D x = 0 := fun x => by
    rw [← b.sum_repr x]
    induction (univ : Finset (Fin D)) using Finset.induction_on with
    | empty => simp [trK, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
    | insert i s hi ih => rw [sum_insert hi, trK_add, ih, trK_smul, hall, smul_zero,
        add_zero]
  set q : K[X] := ∑ j ∈ range D, X ^ p ^ j
  have hq : q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero q (f := id) Function.injective_id
      (fun x => ?_) ?_
    · simp only [q, eval_finsetSum, eval_pow, eval_X, id]; exact hzero x
    · rw [hcard]
      refine (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_).trans_lt
        (Nat.pow_lt_pow_right hp.out.one_lt (Nat.sub_lt hD one_pos))
      rw [natDegree_X_pow]
      exact Nat.pow_le_pow_right hp.out.pos (by have := mem_range.mp hj; omega)
  have h1 : q.coeff 1 = 1 := by
    simp only [q, finsetSum_coeff, coeff_X_pow]
    rw [sum_eq_single 0 (fun j _ hj => ite_eq_right fun h => hj ?_) (fun h => absurd
      (mem_range.mpr hD) h), pow_zero, ite_eq_left rfl]
    exact (Nat.pow_eq_one.mp h.symm).resolve_left hp.out.one_lt.ne'
  rw [hq, coeff_zero] at h1
  exact zero_ne_one h1

omit [Algebra (ZMod p) K] [Fintype K] hcard in
/-- `z + c` has degree at most `1`. -/
theorem natDegree_X_add_C_le (c : K) : (X + C c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (by rw [natDegree_X, natDegree_C]; omega)

omit [Algebra (ZMod p) K] [Fintype K] hcard in
/-- The polynomial `z^p - z - c` has degree `p`. -/
theorem asPoly_natDegree (c : K) : (asPoly (p := p) c).natDegree = p := by
  rw [asPoly, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact (natDegree_X_add_C_le c).trans_lt hp.out.one_lt

omit [Algebra (ZMod p) K] [Fintype K] hcard in
/-- The polynomial `z^p - z - c` is monic. -/
theorem asPoly_monic (c : K) : (asPoly (p := p) c).Monic :=
  monic_X_pow_sub (calc (X + C c).degree ≤ ((X + C c).natDegree : WithBot ℕ) := degree_le_natDegree
    _ < (p : WithBot ℕ) := by exact_mod_cast (natDegree_X_add_C_le c).trans_lt hp.out.one_lt)

/-- **`z^p - z - c` is irreducible when `tr c ≠ 0`**: for a root `α`, `α^{|K|^k} = α + k tr c`,
and `α^{|K|^d} = α` for `d` the degree of the factor of `α`; so `p ∣ d ≤ p`. -/
theorem asPoly_irreducible (c : K) (htr : trK p D c ≠ 0) : Irreducible (asPoly (p := p) c) := by
  classical
  set f := asPoly (p := p) c
  have hfm := asPoly_monic (p := p) c
  have hfd := asPoly_natDegree (p := p) c
  have hnu : ¬ IsUnit f := fun h => hp.out.ne_zero (hfd ▸ natDegree_eq_zero_of_isUnit h)
  obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hnu hfm.ne_zero
  have : Fact (Irreducible g) := ⟨hg⟩
  have hgpos := hg.natDegree_pos
  have : CharP (AdjoinRoot g) p := charP_adjoin hgpos
  set α := AdjoinRoot.root g
  have hα : α ^ p = α + algebraMap K (AdjoinRoot g) c := by
    have h0 : aeval α f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]; exact hgf
    simp only [f, asPoly, map_sub, map_add, map_pow, aeval_X, aeval_C] at h0
    exact sub_eq_zero.mp h0
  set t := algebraMap K (AdjoinRoot g) (trK p D c)
  have hQ : α ^ p ^ D = α + t := by
    rw [pow_pow_of_as hα D]; simp only [t, trK, map_sum, map_pow]
  have ht : t ^ p ^ D = t := by rw [← map_pow, ← hcard, FiniteField.pow_card]
  have hk : ∀ k : ℕ, α ^ (p ^ D) ^ k = α + k * t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : ((k : AdjoinRoot g)) ^ p ^ D = k := by
        rw [← map_natCast (algebraMap (ZMod p) (AdjoinRoot g)), ← map_pow, ZMod.pow_card_pow]
      rw [pow_succ, pow_mul, ih, add_pow_char_pow, hQ, mul_pow, ht, hc]
      push_cast
      ring
  have : Module.Finite K (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite K
  let := Fintype.ofFinite (AdjoinRoot g)
  have hcardA : Fintype.card (AdjoinRoot g) = (p ^ D) ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := K) (V := AdjoinRoot g), hcard,
      (AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hfix := FiniteField.pow_card α
  rw [hcardA, hk] at hfix
  have hd0 : (g.natDegree : AdjoinRoot g) * t = 0 := by linear_combination hfix
  have htne : t ≠ 0 := fun h => htr ((map_eq_zero (algebraMap K (AdjoinRoot g))).mp h)
  have hdz : (g.natDegree : AdjoinRoot g) = 0 := (mul_eq_zero.mp hd0).resolve_right htne
  have hpd : p ∣ g.natDegree := (CharP.cast_eq_zero_iff (AdjoinRoot g) p _).mp hdz
  have hle : g.natDegree ≤ p := hfd ▸ natDegree_le_of_dvd hgf hfm.ne_zero
  have hdeq : g.natDegree = p := le_antisymm hle (Nat.le_of_dvd hgpos hpd)
  obtain ⟨q, hq⟩ := hgf
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hfm.ne_zero hq
  have hqd : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul hg.ne_zero hq0, hfd, hdeq] at this
    omega
  have hqu : IsUnit q :=
    isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0, hqd]; rfl)
  rw [hq]
  exact (irreducible_mul_isUnit hqu).mpr hg

end FPFields
