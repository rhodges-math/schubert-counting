module

public import SchubertCounting.Paper.CountingPrimeLexGraph
public import SchubertCounting.Paper.CountingCharTwoGraph
public import SchubertCounting.Paper.CountingAdmissible
public import Mathlib.Algebra.Field.ZMod

/-! # The anchor valuation test over a field of constants

Proposition 5.5 and the definition after it express consistency over a field `𝕜` through the
anchor morphism `Ψ_𝒜`. By Cramer's rule `Ψ_𝒜(q,t)_p = N_p(q,t)/Δ(q)` with integer polynomials
`N_p` and `Δ = det Inc_𝒜(q)`, so the test only reads the monomials of `N_p` and `Δ` that survive
in `𝕜`.

* `fieldLexGraphTest`: the test `ν(N_p) - ν(Δ) = ω_p` over a field `𝕜`.
* `fieldLexGraphTest_congr`: the test depends only on which coefficients the characteristic
  divides.
* `IsConsistentOver`: consistency of a label over `𝕜`.
-/

@[expose] public section

namespace Counting.GaussSeries

open MvPolynomial BruhatIntervals.TypeA

noncomputable section

section Supports

variable {σ ι α : Type*} {b : ℕ}

/-- The lexicographically least cost on a nonempty finite set. -/
def lexLeastCost (s : Finset α) (hs : s.Nonempty) (cost : α → Fin b → ℚ) : Fin b → ℚ :=
  ofLex (s.inf' hs (toLex ∘ cost))

/-- The anchor valuation test read from supports: both supports are nonempty and the least
monomial cost of `N_p` minus that of `Δ` is the target value. -/
def supportLexGraphTest (w : σ → Fin b → ℚ) (SN : ι → Finset (σ →₀ ℕ))
    (SD : Finset (σ →₀ ℕ)) (values : ι → Fin b → ℚ) : Prop :=
  ∃ hd : SD.Nonempty, ∃ hn : ∀ i, (SN i).Nonempty,
    ∀ i, lexLeastCost (SN i) (hn i) (gaussCosts w) - lexLeastCost SD hd (gaussCosts w) = values i

/-- The anchor valuation test over a field `𝕜`: the Gauss valuation is trivial on `𝕜`, so
`ν(f)` is the least cost of a monomial of `f` whose coefficient is nonzero in `𝕜`. -/
def fieldLexGraphTest (𝕜 : Type*) [Field 𝕜] (w : σ → Fin b → ℚ) (N : ι → MvPolynomial σ ℤ)
    (D : MvPolynomial σ ℤ) (values : ι → Fin b → ℚ) : Prop :=
  supportLexGraphTest w (fun i => ((N i).map (Int.castRingHom 𝕜)).support)
    (D.map (Int.castRingHom 𝕜)).support values

/-- The monomials of an integer polynomial surviving in `𝕜` are those whose coefficient is not
divisible by the characteristic of `𝕜`. -/
theorem support_map_intCast (𝕜 : Type*) [Field 𝕜] (f : MvPolynomial σ ℤ) :
    (f.map (Int.castRingHom 𝕜)).support =
      f.support.filter fun m => ¬ (ringChar 𝕜 : ℤ) ∣ f.coeff m := by
  ext m
  rw [mem_support_iff, coeff_map, Finset.mem_filter, mem_support_iff, eq_intCast,
    Ne, CharP.intCast_eq_zero_iff 𝕜 (ringChar 𝕜)]
  constructor
  · intro h
    exact ⟨fun h0 => h (h0 ▸ dvd_zero _), h⟩
  · exact fun h => h.2

/-- Two fields give the same test when every supported coefficient is divisible by the
characteristic of one exactly when it is divisible by the characteristic of the other. -/
theorem fieldLexGraphTest_congr (𝕜 𝕜' : Type*) [Field 𝕜] [Field 𝕜'] (w : σ → Fin b → ℚ)
    (N : ι → MvPolynomial σ ℤ) (D : MvPolynomial σ ℤ) (values : ι → Fin b → ℚ)
    (h : ∀ f : MvPolynomial σ ℤ, (f = D ∨ ∃ i, f = N i) → ∀ m ∈ f.support,
      ((ringChar 𝕜 : ℤ) ∣ f.coeff m ↔ (ringChar 𝕜' : ℤ) ∣ f.coeff m)) :
    fieldLexGraphTest 𝕜 w N D values ↔ fieldLexGraphTest 𝕜' w N D values := by
  have hs (f : MvPolynomial σ ℤ) (hf : f = D ∨ ∃ i, f = N i) :
      (f.map (Int.castRingHom 𝕜)).support = (f.map (Int.castRingHom 𝕜')).support := by
    rw [support_map_intCast, support_map_intCast]
    exact Finset.filter_congr fun m hm => not_congr (h f hf m hm)
  unfold fieldLexGraphTest
  rw [hs D (Or.inl rfl), show (fun i => ((N i).map (Int.castRingHom 𝕜)).support) =
    fun i => ((N i).map (Int.castRingHom 𝕜')).support from
      funext fun i => hs (N i) (Or.inr ⟨i, rfl⟩)]

private theorem natAbs_le_sum (f : MvPolynomial σ ℤ) {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    (f.coeff m).natAbs ≤ ∑ m' ∈ f.support, (f.coeff m').natAbs :=
  Finset.single_le_sum (f := fun m' => (f.coeff m').natAbs) (fun _ _ => Nat.zero_le _) hm

end Supports

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "a₁" => Fin.revPerm * u
local notation "a₂" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Lbl" => Label n (numParams a₁ a₂ ζ)

/-- **Consistency over a field `𝕜`** (the definition after Proposition 5.5): the anchor
determinant `Δ = det Inc_𝒜(q)` is nonzero over `𝕜` and `ν(Ψ_𝒜(q,t)_p) = ω_p` for every
position `p` ((5.6)), where `Ψ_𝒜(q,t)_p = N_p/Δ` by Cramer's rule and `ν` is the Gauss valuation
on `𝕜(q,t)` trivial on `𝕜` with `ν(q) = Val_ω(L)` and `ν(t_a) = ω_a`. -/
def IsConsistentOver (𝕜 : Type*) [Field 𝕜] (ω : LowerPos n → Fin b → ℚ) (L : Lbl) : Prop :=
  fieldLexGraphTest 𝕜 (Sum.elim (L.values ω) (ω ∘ anchorRows ζ L))
    (scalarGraphNum a₁ a₂ ζ L) (scalarGraphDen a₁ a₂ ζ L) ω

end

end Counting.GaussSeries
