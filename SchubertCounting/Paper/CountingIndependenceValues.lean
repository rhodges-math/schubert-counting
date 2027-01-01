module

public import SchubertCounting.Paper.CountingWeights
public import SchubertCounting.SeriesFields.Main

/-!
# Values in the proof of independence at every solution

Facts about the valuation `ν` of `𝔽 = IterPuiseux m` used in the proof of independence at every
solution, in the form "integral" (`0 ≤ ν`) and "reduces to zero" (`0 < ν`).
* `val_pos_of_residue_eq_zero`: an integral element with residue `0` has positive value;
  `eq_zero_of_val_algebraMap_pos`: a constant of positive value is `0`.
* `val_sum_pos`, `val_mul_pos`: positive values are stable under sums and integral multiples.
* `monge_le`: the relative coefficients `ρ = g_{jl} g_{ki} / (g_{ji} g_{kl})` of the terms of the
  target form `R_g` with nonzero coefficient have nonnegative value, by (2.46).
* `exists_integral_inv`: an integral matrix whose reduction is a rational matrix with
  independent rows is a unit (a square matrix is a unit if it is integral with invertible
  reduction).
-/

@[expose] public section

namespace Counting

open SeriesFields SeriesFields.IterPuiseux Matrix

variable {m : ℕ}

/-- **An integral element with residue `0` has positive value**: an element of value `0` is a
unit of the valuation ring, so its residue is invertible. -/
theorem val_pos_of_residue_eq_zero (x : integers m) (hx : residue m x = 0) :
    0 < val m (x : IterPuiseux m) := by
  have h0 : 0 ≤ val m (x : IterPuiseux m) := (mem_integers_iff m x).1 x.2
  refine lt_of_le_of_ne h0 fun he => ?_
  have hx0 : (x : IterPuiseux m) ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at he; exact WithTop.top_ne_zero he.symm
  have hinv : (x : IterPuiseux m)⁻¹ ∈ integers m := by
    rw [mem_integers_iff]
    have e := (val m).map_mul (x : IterPuiseux m) (x : IterPuiseux m)⁻¹
    rw [mul_inv_cancel₀ hx0, AddValuation.map_one, ← he, zero_add] at e
    exact e.le
  have e := congrArg (residue m) (show x * ⟨_, hinv⟩ = 1 from Subtype.ext (mul_inv_cancel₀ hx0))
  rw [map_mul, hx, zero_mul, map_one] at e
  exact zero_ne_one e

/-- A constant of positive value is `0` (the valuation is trivial on `ℂ`). -/
theorem eq_zero_of_val_algebraMap_pos {c : ℂ} (h : 0 < val m (algebraMap ℂ (IterPuiseux m) c)) :
    c = 0 := by
  by_contra hc
  have e := val_eq_zero_of_residue_ne_zero m ⟨_, algebraMap_mem_integers m c⟩
    (by rw [residue_algebraMap]; exact hc)
  exact h.ne' e

/-- A finite sum of elements of positive value has positive value. -/
theorem val_sum_pos {ι : Type*} (s : Finset ι) (f : ι → IterPuiseux m)
    (h : ∀ i ∈ s, 0 < val m (f i)) : 0 < val m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, AddValuation.map_zero]; exact WithTop.coe_lt_top 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_lt_of_le (lt_min (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))) ((val m).map_add _ _)

/-- An integral multiple of an element of positive value has positive value. -/
theorem val_mul_pos {x y : IterPuiseux m} (hx : 0 < val m x) (hy : y ∈ integers m) :
    0 < val m (x * y) := by
  rw [(val m).map_mul]
  exact add_pos_of_pos_of_nonneg hx ((mem_integers_iff m y).1 hy)

/-- If `t X = Y` and `ν X < ν Y`, then `t` has positive value. -/
theorem val_pos_of_mul_eq {t X Y : IterPuiseux m} (h : t * X = Y) (hlt : val m X < val m Y) :
    0 < val m t := by
  by_contra hle
  rw [not_lt] at hle
  have e := (val m).map_mul t X
  rw [h] at e
  have : val m Y ≤ val m X := by
    rw [e]
    calc val m t + val m X ≤ 0 + val m X := add_le_add_left hle _
      _ = val m X := zero_add _
  exact absurd hlt (not_lt.2 this)

/-- Adding a positive value to a finite value increases it. -/
theorem lt_add_of_val_pos {A : WithTop (Lex (Fin m → ℚ))} (hA : 0 < A) (z : Lex (Fin m → ℚ)) :
    (z : WithTop (Lex (Fin m → ℚ))) < A + z := by
  induction A using WithTop.recTopCoe with
  | top => rw [top_add]; exact WithTop.coe_lt_top z
  | coe a =>
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    exact lt_add_of_pos_left z (WithTop.coe_pos.1 hA)

variable {n : ℕ}

/-- **The relative coefficients are integral** (by (2.46)): for an output position `(j, i)`, a
covector position `(k, l)` and the matrix positions `(j, l)`, `(k, i)` of a term of the target
form `R_g` with nonzero coefficient `[j ≤ k] - [l < i]`, the values satisfy
`ω_{ji} + ω_{kl} ≤ ω_{jl} + ω_{ki}`. -/
theorem monge_le {b : ℕ} {ω : LowerPos n → Fin b → ℚ} (hM : IsStrictMonge ω) {i j k l : Fin n}
    (hij : i ≤ j) (hlk : l ≤ k) (hlj : l ≤ j) (hik : i ≤ k)
    (hc : (j ≤ k ∧ i ≤ l) ∨ (k < j ∧ l < i)) :
    toLex (ω (LowerPos.mk j i hij) + ω (LowerPos.mk k l hlk)) ≤
      toLex (ω (LowerPos.mk j l hlj) + ω (LowerPos.mk k i hik)) := by
  rcases hc with ⟨hjk, hil⟩ | ⟨hkj, hli⟩
  · rcases hjk.lt_or_eq with hjk | rfl
    · rcases hil.lt_or_eq with hil | rfl
      · exact (hM j i k l hil hlj hjk).le
      · exact le_of_eq (by rw [add_comm])
    · exact le_of_eq (by rw [add_comm])
  · have := hM k l j i hli hik hkj
    rw [add_comm (ω (LowerPos.mk j i hij)), add_comm (ω (LowerPos.mk j l hlj))]
    exact this.le

/-- **An integral matrix with invertible rational reduction is a unit**: if `L` has
integral entries whose residues form a rational matrix with linearly independent rows, then `L`
has a right inverse with integral entries. -/
theorem exists_integral_inv {d : ℕ} (L : Matrix (Fin d) (Fin d) (IterPuiseux m))
    (hL : ∀ k i, L k i ∈ integers m) (Ω : Matrix (Fin d) (Fin d) ℚ)
    (hres : ∀ k i, residue m ⟨L k i, hL k i⟩ = (Ω k i : ℂ))
    (hΩ : LinearIndependent ℚ fun k => Ω k) :
    ∃ Linv : Matrix (Fin d) (Fin d) (IterPuiseux m), (∀ i k, Linv i k ∈ integers m) ∧
      L * Linv = 1 := by
  set Lo : Matrix (Fin d) (Fin d) (integers m) := fun k i => ⟨L k i, hL k i⟩
  have hmap : Lo.map (integers m).subtype = L := by ext k i; rfl
  have hΩd : Ω.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det Ω).1 (linearIndependent_row_iff_isUnit.1 hΩ)).ne_zero
  have hres' : residue m Lo.det ≠ 0 := by
    rw [RingHom.map_det]
    have : (residue m).mapMatrix Lo = (Rat.castHom ℂ).mapMatrix Ω := by
      ext k i; exact hres k i
    rw [this, ← RingHom.map_det]
    simpa using hΩd
  have hne : (Lo.det : IterPuiseux m) ≠ 0 := fun h0 => by
    have e := val_eq_zero_of_residue_ne_zero m _ hres'
    rw [h0, AddValuation.map_zero] at e
    exact WithTop.top_ne_zero e
  have hunit : IsUnit Lo.det := IsUnit.of_mul_eq_one
    ⟨_, inv_mem_integers m _ hres'⟩ (Subtype.ext (mul_inv_cancel₀ hne))
  refine ⟨Lo⁻¹.map (integers m).subtype, fun i k => (Lo⁻¹ i k).2, ?_⟩
  rw [← hmap]
  change (integers m).subtype.mapMatrix Lo * (integers m).subtype.mapMatrix Lo⁻¹ = 1
  rw [← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]

end Counting
