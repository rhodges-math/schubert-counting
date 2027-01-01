module

public import SchubertCounting.Paper.CountingAdmissible
public import SchubertCounting.Paper.CountingVectorsLead
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Order.Module.Synonym

/-!
# The minors of the chart matrix

* `rowMinor a a' z r`: the maximal minor `Δ_r = det M_r(q)` of `M(q)` on the rows `r f`, the row
  `r f` matched with the column `f`. A set `I` of `m` rows taken in position order is one such
  row map; reordering the rows changes `Δ_I` by a sign only, so the terms `q^k` of `Δ_I` are those
  of `Δ_r` for every row map `r` with image `I`.
* `minorPoints`: the integer points `(k, 1_I)` with `[q^k] Δ_I ≠ 0`, and `minorHull`, their convex
  hull `𝓟 ⊆ ℝ^{ℓ(w)} × ℝ^N`. Every coordinate of `k` lies in `[0, m]`, `m = N − ℓ(w)`
  (`minorPoints_bound`), since the entries of `M` are multiaffine.
* `pointVal W ω (k, χ) = kW − χω` in `ℚ^N`, and `hullVal W ω`, the same linear form on real
  points, with values in the lexicographically ordered `ℝ^N` (`hullVal_toReal`).
-/

@[expose] public section

namespace Counting

open MvPolynomial

variable {n b : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- **The maximal minor** `Δ_r = det M_r(q)` of `M(q)` on the rows `r f` (row `r f` in the place
of the column `f`). -/
noncomputable def rowMinor (r : AllowedPos z → LowerPos n) :
    MvPolynomial (Fin (numParams a a' z)) ℂ :=
  ((formalMatrix a a' z).submatrix r id).det

/-- The indicator row `1_I ∈ ℤ^N` of a set of positions. -/
def indicator (s : Finset (LowerPos n)) : LowerPos n → ℤ := fun e => if e ∈ s then 1 else 0

/-- An exponent of a monomial as an integer row. -/
def expRow {d : ℕ} (k : Fin d →₀ ℕ) : Fin d → ℤ := fun i => k i

open Classical in
/-- **The generating points of `𝓟`**: the pairs `(k, 1_I)` with `q^k` a term of `Δ_I`, for
every set `I` of `m` rows. -/
noncomputable def minorPoints : Finset ((Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)) :=
  (Finset.univ.filter fun r : AllowedPos z → LowerPos n => Function.Injective r).biUnion fun r =>
    (rowMinor a a' z r).support.image fun k => (expRow k, indicator (Finset.univ.image r))

/-- Membership in the generating points. -/
theorem mem_minorPoints {p : (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)} :
    p ∈ minorPoints a a' z ↔ ∃ r : AllowedPos z → LowerPos n, Function.Injective r ∧
      ∃ k ∈ (rowMinor a a' z r).support, (expRow k, indicator (Finset.univ.image r)) = p := by
  classical
  simp only [minorPoints, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]

/-- The points of an injective row map. -/
theorem mem_minorPoints_of {r : AllowedPos z → LowerPos n} (hr : Function.Injective r)
    {k : Fin (numParams a a' z) →₀ ℕ} (hk : k ∈ (rowMinor a a' z r).support) :
    (expRow k, indicator (Finset.univ.image r)) ∈ minorPoints a a' z :=
  (mem_minorPoints a a' z).2 ⟨r, hr, k, hk, rfl⟩

/-- **Generating points, coordinate bounds**: every coordinate of `k` lies between `0` and `m`. -/
theorem minorPoints_bound {p : (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)}
    (hp : p ∈ minorPoints a a' z) (i : Fin (numParams a a' z)) :
    0 ≤ p.1 i ∧ p.1 i ≤ Fintype.card (AllowedPos z) := by
  obtain ⟨r, -, k, hk, rfl⟩ := (mem_minorPoints a a' z).1 hp
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have := (monomial_le_degreeOf i hk).trans (degreeOf_det_rows_le a a' z r i)
  show ((k i : ℕ) : ℤ) ≤ _
  exact_mod_cast this

/-- The entries of an indicator row are `0` or `1`. -/
theorem indicator_mem (s : Finset (LowerPos n)) (e : LowerPos n) :
    indicator s e = 0 ∨ indicator s e = 1 := by
  unfold indicator
  split_ifs <;> simp

/-- An indicator row determines its set. -/
theorem indicator_injective : Function.Injective (indicator (n := n)) := by
  intro s t h
  ext e
  have := congrFun h e
  unfold indicator at this
  split_ifs at this <;> simp_all

/-- `χ ω = ∑_{e ∈ I} ω_e` for `χ = 1_I`. -/
theorem sum_indicator_smul (s : Finset (LowerPos n)) (ω : LowerPos n → Fin b → ℚ) :
    ∑ e, ((indicator s e : ℤ) : ℚ) • ω e = ∑ e ∈ s, ω e := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
  have h1 : ∑ e ∈ Finset.univ.filter (· ∈ s), ((indicator s e : ℤ) : ℚ) • ω e =
      ∑ e ∈ s, ω e := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun e he => by simp [indicator, he]
  have h2 : ∑ e ∈ Finset.univ.filter (· ∉ s), ((indicator s e : ℤ) : ℚ) • ω e = 0 :=
    Finset.sum_eq_zero fun e he => by simp [indicator, (Finset.mem_filter.1 he).2]
  rw [h1, h2, add_zero]

variable {d : ℕ}

/-- **The objective** `kW − χω ∈ ℚ^N` at an integer point `(k, χ)`. -/
def pointVal (W : Fin d → Fin b → ℚ) (ω : LowerPos n → Fin b → ℚ)
    (p : (Fin d → ℤ) × (LowerPos n → ℤ)) : Fin b → ℚ :=
  rowVal W p.1 - ∑ e, (p.2 e : ℚ) • ω e

/-- An integer point as a real point. -/
def toReal (p : (Fin d → ℤ) × (LowerPos n → ℤ)) : (Fin d → ℝ) × (LowerPos n → ℝ) :=
  (fun i => p.1 i, fun e => p.2 e)

/-- Integer points are determined by their real points. -/
theorem toReal_injective : Function.Injective (toReal (d := d) (n := n)) := by
  intro p q h
  simp only [toReal, Prod.mk.injEq] at h
  exact Prod.ext (funext fun i => by exact_mod_cast congrFun h.1 i)
    (funext fun e => by exact_mod_cast congrFun h.2 e)

/-- **The objective `kW − χω` on real points**, a linear map to `ℝ^N` with the lexicographic
order. -/
noncomputable def hullVal (W : Fin d → Fin b → ℚ) (ω : LowerPos n → Fin b → ℚ) :
    ((Fin d → ℝ) × (LowerPos n → ℝ)) →ₗ[ℝ] Lex (Fin b → ℝ) where
  toFun x := toLex (∑ i, x.1 i • (fun t => (W i t : ℝ)) - ∑ e, x.2 e • (fun t => (ω e t : ℝ)))
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [show ∀ A B C D : Fin b → ℝ, A + B - (C + D) = (A - C) + (B - D) from fun _ _ _ _ => by
      abel]
    rfl
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, ← smul_sub, RingHom.id_apply]
    rfl

/-- The real objective at an integer point is the rational objective. -/
theorem hullVal_toReal (W : Fin d → Fin b → ℚ) (ω : LowerPos n → Fin b → ℚ)
    (p : (Fin d → ℤ) × (LowerPos n → ℤ)) :
    hullVal W ω (toReal p) = toLex fun t => (pointVal W ω p t : ℝ) := by
  simp only [hullVal, LinearMap.coe_mk, AddHom.coe_mk, toReal, pointVal, rowVal]
  congr 1
  funext t
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rfl

/-- Coordinatewise casting `ℚ^N → ℝ^N` is strictly monotone for the lexicographic orders. -/
theorem castLex_strictMono :
    StrictMono fun u : Lex (Fin b → ℚ) => toLex fun t => ((ofLex u t : ℚ) : ℝ) := by
  rintro u v ⟨i, hi, hlt⟩
  refine ⟨i, fun j hj => ?_, ?_⟩
  · show ((ofLex u j : ℚ) : ℝ) = ((ofLex v j : ℚ) : ℝ)
    exact congrArg (fun x : ℚ => (x : ℝ)) (hi j hj)
  · show ((ofLex u i : ℚ) : ℝ) < ((ofLex v i : ℚ) : ℝ)
    exact_mod_cast hlt

/-- Casting to `ℝ^N` preserves the lexicographic order. -/
theorem castLex_le_iff (u v : Fin b → ℚ) :
    (toLex fun t => (u t : ℝ)) ≤ toLex (fun t => (v t : ℝ)) ↔ toLex u ≤ toLex v :=
  (castLex_strictMono (b := b)).le_iff_le (a := toLex u) (b := toLex v)

/-- **The polytope `𝓟`**: the convex hull of the generating points. -/
noncomputable def minorHull : Set ((Fin (numParams a a' z) → ℝ) × (LowerPos n → ℝ)) :=
  convexHull ℝ (toReal '' (minorPoints a a' z : Set _))

end Counting
