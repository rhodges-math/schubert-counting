module

public import SchubertCounting.Paper.CountingRankDigitRegrade
public import SchubertCounting.Paper.CountingCompletionProdSeries

/-!
# The regrading embedding

Over a field `K`, a Laurent series `∑_d π^d f_d` over the Magnus-ordered series ring `K((F))` is
sent to `∑_d ∑_w f_d(w) [w] z^{d - ρ(w)}` in `ℳ = K((F × ℤ))`. The group element
`[w] z^{d - ρ(w)}` has total value `d`, so the first comparison on the right is exactly `d`, and
`(d, w) ↦ [w] z^{d - ρ(w)}` is a bijection `ℤ × F ≃ F × ℤ` (`regradeIdx`). Hence the map is
injective; additivity of `ρ` makes it multiplicative.

* `regradeEmb a : Laur (SeriesField K ι 0) →+* MNSeries (ExtGroup ι a) K` the regrading, with
  `coeff_regradeEmb` and `regradeEmb_injective`;
* `regradeEmb_piPow`: `π ↦ z`; `regradeEmb_C`: constants are fixed;
* `regradeEmb_regrade`: composed with the regrading `CostChange.regrade a` (series at costs `a` to
  `K((F))((π))`, `U_i ↦ π^{a_i} U_i`) it is the inclusion `constEmb` (`w ↦ [w] z⁰`); in particular
  `regradeEmb_letter`: `π^{a_i} U_i` maps to the group generator `U_i` with central exponent zero;
* `regradeDK a`: the restriction to `𝔻_K((π))`, injective.
-/

@[expose] public section

namespace Counting

open SkewFields Function Set

variable {K : Type*} [Field K] {ι : Type*} (a : ι → ℤ)

/-- `ρ_a(1) = 0`. -/
private theorem rho_one' : rho a (1 : FreeGroup ι) = 0 := by
  have := rho_mul a 1 1
  rw [mul_one] at this
  omega

/-- The total value is additive under inverses. -/
private theorem val_inv' (g : ExtGroup ι a) : ExtGroup.val (g⁻¹) = -ExtGroup.val g := by
  have h := ExtGroup.val_mul g⁻¹ g
  rw [inv_mul_cancel] at h
  have h1 : ExtGroup.val (1 : ExtGroup ι a) = 0 := by
    change rho a 1 + 0 = 0
    rw [rho_one']; rfl
  omega

@[simp] private theorem val_mk' (w : FreeGroup ι) (j : ℤ) :
    ExtGroup.val (ExtGroup.mk a w j) = rho a w + j := rfl

/-- The bijection `(d, w) ↦ [w] z^{d - ρ(w)}` of `ℤ × F` with `F × ℤ`; the total value of the
image is `d`. -/
def regradeIdx : Multiplicative ℤ × CostGroup ι 0 ≃ ExtGroup ι a where
  toFun p := ExtGroup.mk a (CostGroup.toFreeGroup p.2)
    (Multiplicative.toAdd p.1 - rho a (CostGroup.toFreeGroup p.2))
  invFun g := (Multiplicative.ofAdd (ExtGroup.val g), CostGroup.ofFreeGroup 0 (ExtGroup.word g))
  left_inv p := by
    refine Prod.ext ?_ rfl
    simp only [val_mk', add_sub_cancel, ofAdd_toAdd]
  right_inv g := ExtGroup.ext_iff'.mpr ⟨rfl, by
    simp only [ExtGroup.zexp_mk, toAdd_ofAdd, ExtGroup.val]
    change rho a (ExtGroup.word g) + ExtGroup.zexp g - rho a (ExtGroup.word g) = _
    omega⟩

/-- The value of `regradeIdx`. -/
theorem regradeIdx_apply (d : Multiplicative ℤ) (u : CostGroup ι 0) :
    regradeIdx a (d, u) = ExtGroup.mk a (CostGroup.toFreeGroup u)
      (Multiplicative.toAdd d - rho a (CostGroup.toFreeGroup u)) := rfl

variable [LinearOrder ι] [WellFoundedLT ι]

/-- The coefficient function of the regrading: at `g = [w] z^j` it is the coefficient at `w` of the
coefficient of `π^{ρ(w) + j}`. -/
def regradeCoeff (x : Laur (SeriesField K ι 0)) (g : ExtGroup ι a) : K :=
  (x.coeff (Multiplicative.ofAdd (ExtGroup.val g))).coeff
    (CostGroup.ofFreeGroup 0 (ExtGroup.word g))

/-- The coefficient function of the regrading at `[w] z^{d - ρ(w)}` is `f_d(w)`. -/
theorem regradeCoeff_idx (x : Laur (SeriesField K ι 0)) (d : Multiplicative ℤ)
    (u : CostGroup ι 0) : regradeCoeff a x (regradeIdx a (d, u)) = (x.coeff d).coeff u := by
  simp only [regradeCoeff, regradeIdx_apply, val_mk', add_sub_cancel, ofAdd_toAdd,
    ExtGroup.word_mk]
  rfl

/-- Equal total values and comparable free coordinates give comparable group elements. -/
private theorem le_of_val_eq {g h : ExtGroup ι a} (hv : ExtGroup.val g = ExtGroup.val h)
    (hw : CostGroup.ofFreeGroup (0 : ι → ℤ) (ExtGroup.word g) ≤
      CostGroup.ofFreeGroup 0 (ExtGroup.word h)) : g ≤ h := by
  rcases hw.lt_or_eq with hlt | heq
  · rw [CostGroup.lt_iff, CostChange.rho_zero_costs, CostChange.rho_zero_costs] at hlt
    refine (ExtGroup.lt_iff g h |>.mpr (Or.inr ⟨hv, ?_⟩)).le
    rcases hlt with h1 | ⟨-, h2⟩
    · exact absurd h1 (lt_irrefl 0)
    · exact h2
  · have hw' : ExtGroup.word g = ExtGroup.word h := heq
    refine (ExtGroup.ext_iff'.mpr ⟨hw', ?_⟩).le
    have : rho a (ExtGroup.word g) + ExtGroup.zexp g = rho a (ExtGroup.word h) + ExtGroup.zexp h :=
      hv
    rw [hw'] at this
    omega

/-- The support of the coefficient function of the regrading is well ordered. -/
theorem isPWO_regradeCoeff (x : Laur (SeriesField K ι 0)) :
    (support (regradeCoeff a x)).IsPWO := by
  rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt]
  intro s hs
  have hv : ∀ n, Multiplicative.ofAdd (ExtGroup.val (s n)) ∈ support x.coeff := fun n h => by
    apply hs n
    simp only [regradeCoeff, h, MNSeries.coeff_zero]
  obtain ⟨φ, hφ⟩ := x.isPWO_support.exists_monotone_subseq hv
  by_cases hex : ∃ n, Multiplicative.ofAdd (ExtGroup.val (s (φ 0))) <
      Multiplicative.ofAdd (ExtGroup.val (s (φ n)))
  · obtain ⟨n, hn⟩ := hex
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd hn (lt_irrefl _)
      · exact h
    refine ⟨φ 0, φ n, φ.strictMono hn0, (ExtGroup.lt_iff _ _ |>.mpr (Or.inl ?_)).le⟩
    exact Multiplicative.ofAdd_lt.mp hn
  · push Not at hex
    have heq : ∀ n, ExtGroup.val (s (φ n)) = ExtGroup.val (s (φ 0)) := fun n =>
      Multiplicative.ofAdd.injective (le_antisymm (hex n) (hφ (Nat.zero_le n)))
    have hw : ∀ n, CostGroup.ofFreeGroup 0 (ExtGroup.word (s (φ n))) ∈
        support (x.coeff (Multiplicative.ofAdd (ExtGroup.val (s (φ 0))))).coeff := fun n h => by
      apply hs (φ n)
      simp only [regradeCoeff, heq n, h]
    obtain ⟨m, n, hmn, hle⟩ := Set.partiallyWellOrderedOn_iff_exists_lt.mp
      (x.coeff _).isPWO_support _ hw
    exact ⟨φ m, φ n, φ.strictMono hmn, le_of_val_eq a ((heq m).trans (heq n).symm) hle⟩

/-- The series of the regrading. -/
noncomputable def regradeSer (x : Laur (SeriesField K ι 0)) : MNSeries (ExtGroup ι a) K :=
  ⟨regradeCoeff a x, isPWO_regradeCoeff a x⟩

/-- The coefficients of the series of the regrading. -/
theorem coeff_regradeSer_idx (x : Laur (SeriesField K ι 0)) (d : Multiplicative ℤ)
    (u : CostGroup ι 0) : (regradeSer a x).coeff (regradeIdx a (d, u)) = (x.coeff d).coeff u :=
  regradeCoeff_idx a x d u

/-- Two series of `ℳ` agree if they agree at every `[w] z^{d - ρ(w)}`. -/
theorem ext_regradeIdx {A B : MNSeries (ExtGroup ι a) K}
    (h : ∀ d u, A.coeff (regradeIdx a (d, u)) = B.coeff (regradeIdx a (d, u))) : A = B := by
  refine MNSeries.ext (funext fun g => ?_)
  obtain ⟨⟨d, u⟩, rfl⟩ := (regradeIdx a).surjective g
  exact h d u

/-- Multiplicativity of the regrading. -/
theorem regradeSer_mul (x y : Laur (SeriesField K ι 0)) :
    regradeSer a (x * y) = regradeSer a x * regradeSer a y := by
  refine ext_regradeIdx a fun d w => ?_
  set g := regradeIdx a (d, w)
  rw [coeff_regradeSer_idx, MNSeries.coeff_mul x y d,
    CostChange.coeff_finsum _ (MNSeries.finite_mulTerms x y d)]
  simp only [MNSeries.coeff_mul]
  rw [← finsum_comp_equiv (regradeIdx a)]
  have hterm : ∀ q : Multiplicative ℤ × CostGroup ι 0,
      (regradeSer a x).coeff (regradeIdx a q) *
        (regradeSer a y).coeff ((regradeIdx a q)⁻¹ * g) =
      (x.coeff q.1).coeff q.2 * (y.coeff (q.1⁻¹ * d)).coeff (q.2⁻¹ * w) := by
    rintro ⟨i, u⟩
    rw [coeff_regradeSer_idx]
    congr 1
    have hinv : (regradeIdx a (i, u))⁻¹ * g = regradeIdx a (i⁻¹ * d, u⁻¹ * w) := by
      refine ExtGroup.ext_iff'.mpr ⟨rfl, ?_⟩
      have h1 := ExtGroup.zexp_mul (regradeIdx a (i, u))⁻¹ g
      have h2 : ExtGroup.zexp ((regradeIdx a (i, u))⁻¹) = -ExtGroup.zexp (regradeIdx a (i, u)) :=
        rfl
      rw [h1, h2]
      simp only [g, regradeIdx_apply, ExtGroup.zexp_mk, toAdd_mul, toAdd_inv]
      have h3 := rho_mul a (CostGroup.toFreeGroup u)⁻¹ (CostGroup.toFreeGroup w)
      have h4 := rho_mul a (CostGroup.toFreeGroup u)⁻¹ (CostGroup.toFreeGroup u)
      rw [inv_mul_cancel, rho_one'] at h4
      change _ = _ - rho a ((CostGroup.toFreeGroup u)⁻¹ * CostGroup.toFreeGroup w)
      rw [h3]
      omega
    rw [hinv, coeff_regradeSer_idx]
  rw [finsum_congr hterm]
  have hfin : (support fun q : Multiplicative ℤ × CostGroup ι 0 =>
      (x.coeff q.1).coeff q.2 * (y.coeff (q.1⁻¹ * d)).coeff (q.2⁻¹ * w)).Finite := by
    refine ((MNSeries.finite_mulTerms (regradeSer a x) (regradeSer a y) g).preimage
      (regradeIdx a).injective.injOn).subset fun q hq => ?_
    simp only [mem_preimage, mem_support]
    rw [hterm q]
    exact hq
  exact (finsum_curry _ hfin).symm

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- `regradeIdx a (1, 1) = 1`. -/
theorem regradeIdx_one : regradeIdx a ((1 : Multiplicative ℤ), (1 : CostGroup ι 0)) = 1 :=
  ExtGroup.ext_iff'.mpr ⟨rfl, by
    change Multiplicative.toAdd (1 : Multiplicative ℤ) - rho a 1 = 0
    rw [rho_one']; rfl⟩

/-- **The regrading embedding** `K((F))((π)) → K((F × ℤ))`,
`∑_d π^d f_d ↦ ∑_d ∑_w f_d(w) [w] z^{d - ρ(w)}`. -/
noncomputable def regradeEmb : Laur (SeriesField K ι 0) →+* MNSeries (ExtGroup ι a) K where
  toFun := regradeSer a
  map_one' := by
    refine ext_regradeIdx a fun d u => ?_
    have he : regradeIdx a (d, u) = 1 ↔ d = 1 ∧ u = 1 := by
      rw [← regradeIdx_one a, (regradeIdx a).injective.eq_iff, Prod.mk.injEq]
    rw [coeff_regradeSer_idx]
    simp only [MNSeries.coeff_one, he]
    by_cases hd : d = 1 <;> by_cases hu : u = 1 <;> simp [hd, hu, MNSeries.coeff_one]
  map_mul' := regradeSer_mul a
  map_zero' := by
    refine ext_regradeIdx a fun d u => ?_
    rw [coeff_regradeSer_idx]
    rfl
  map_add' x y := by
    refine ext_regradeIdx a fun d u => ?_
    rw [coeff_regradeSer_idx, MNSeries.coeff_add, MNSeries.coeff_add, MNSeries.coeff_add,
      coeff_regradeSer_idx, coeff_regradeSer_idx]

/-- Coefficients of the regrading: the coefficient at `[w] z^{d - ρ(w)}` is `f_d(w)`. -/
theorem coeff_regradeEmb (x : Laur (SeriesField K ι 0)) (d : Multiplicative ℤ)
    (u : CostGroup ι 0) : (regradeEmb a x).coeff (regradeIdx a (d, u)) = (x.coeff d).coeff u :=
  regradeCoeff_idx a x d u

/-- **The regrading is injective**: the word and the central exponent recover `d`. -/
theorem regradeEmb_injective : Injective (regradeEmb (K := K) a) := fun x y h => by
  refine MNSeries.ext (funext fun d => MNSeries.ext (funext fun u => ?_))
  rw [← coeff_regradeEmb, ← coeff_regradeEmb, h]

/-- `π^j ↦ z^j`. -/
theorem regradeEmb_piPow (j : ℤ) :
    regradeEmb a (piPow j : Laur (SeriesField K ι 0)) = MNSeries.of (ExtGroup.mk a 1 j) := by
  refine ext_regradeIdx a fun d u => ?_
  rw [coeff_regradeEmb, piPow, MNSeries.of_apply, MNSeries.coeff_single, MNSeries.coeff_single]
  by_cases hd : d = Multiplicative.ofAdd j
  · rw [ite_eq_left hd, MNSeries.coeff_one]
    by_cases hu : u = 1
    · rw [ite_eq_left hu, ite_eq_left]
      rw [hu, hd]
      refine ExtGroup.ext_iff'.mpr ⟨rfl, ?_⟩
      change Multiplicative.toAdd (Multiplicative.ofAdd j) - rho a 1 = j
      rw [rho_one', sub_zero]
      rfl
    · rw [ite_eq_right hu, ite_eq_right]
      intro h
      exact hu (congrArg ExtGroup.word h)
  · rw [ite_eq_right hd, ite_eq_right, MNSeries.coeff_zero]
    intro h
    apply hd
    have h1 : CostGroup.toFreeGroup u = 1 := congrArg ExtGroup.word h
    have h2 := congrArg ExtGroup.zexp h
    simp only [regradeIdx_apply, ExtGroup.zexp_mk, h1, rho_one', sub_zero] at h2
    rw [← h2, ofAdd_toAdd]

/-- Constants are fixed by the regrading. -/
theorem regradeEmb_C (c : K) :
    regradeEmb a (MNSeries.C (algebraMap K (SeriesField K ι 0) c)) = MNSeries.C c := by
  refine ext_regradeIdx a fun d u => ?_
  have he : regradeIdx a (d, u) = 1 ↔ d = 1 ∧ u = 1 := by
    rw [← regradeIdx_one a, (regradeIdx a).injective.eq_iff, Prod.mk.injEq]
  rw [coeff_regradeEmb, MNSeries.C_apply, MNSeries.C_apply, MNSeries.algebraMap_apply]
  simp only [MNSeries.coeff_single, he]
  by_cases hd : d = 1 <;> by_cases hu : u = 1 <;> simp [hd, hu, MNSeries.coeff_single]

/-- **The regrading of a series at costs `a` lands in the inclusion `w ↦ [w] z⁰`**: the regrading
composed with `CostChange.regrade a` (`U_i ↦ π^{a_i} U_i`) is `constEmb`. -/
theorem regradeEmb_regrade (f : SeriesField K ι a) :
    regradeEmb a (CostChange.regrade a f) = constEmb a K f := by
  refine ext_regradeIdx a fun d u => ?_
  rw [coeff_regradeEmb, CostChange.regrade_apply, CostChange.coeff_coeff_regradeFun,
    regradeIdx_apply, coeff_constEmb]
  by_cases h : rho a (CostGroup.toFreeGroup u) = Multiplicative.toAdd d
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **`π^{a_i} U_i` maps to the group generator `U_i` with central exponent zero.** -/
theorem regradeEmb_letter (i : ι) :
    regradeEmb a (piPow (a i) * MNSeries.C (SeriesField.U (k := K) 0 i)) =
      MNSeries.of (ExtGroup.mk a (FreeGroup.of i) 0) := by
  rw [← CostChange.regrade_U, regradeEmb_regrade]
  refine MNSeries.ext (funext fun g => ?_)
  have he : ExtGroup.mk a (ExtGroup.word g) (ExtGroup.zexp g) = ExtGroup.mk a (FreeGroup.of i) 0 ↔
      ExtGroup.word g = FreeGroup.of i ∧ ExtGroup.zexp g = 0 := by
    rw [ExtGroup.ext_iff']
    simp only [ExtGroup.word_mk, ExtGroup.zexp_mk]
  rw [← ExtGroup.mk_word_zexp g, coeff_constEmb, SeriesField.U, MNSeries.of_apply,
    MNSeries.of_apply, MNSeries.coeff_single, MNSeries.coeff_single]
  simp only [he]
  by_cases hz : ExtGroup.zexp g = 0 <;> by_cases hw : ExtGroup.word g = FreeGroup.of i <;>
    simp [hz, hw]

/-- **The regrading on `𝔻_K((π))`**: the restriction to the free field `𝔻_K ⊆ K((F))`. -/
noncomputable def regradeDK : Laur (FreeSkewField K ι) →+* MNSeries (ExtGroup ι a) K :=
  (regradeEmb a).comp (mapL (rationalClosure K ι 0).subtype)

/-- The regrading on `𝔻_K((π))` through the inclusion `𝔻_K ⊆ K((F))`. -/
theorem regradeDK_apply (x : Laur (FreeSkewField K ι)) :
    regradeDK a x = regradeEmb a (mapL (rationalClosure K ι 0).subtype x) := rfl

end Counting
