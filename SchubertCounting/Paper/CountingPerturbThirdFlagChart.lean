module

public import SchubertCounting.Paper.CountingPerturbThirdFlagCenter
public import SchubertCounting.Paper.CountingPerturbLinkConj
public import SchubertCounting.Paper.CountingChartsRecoverMain
public import SchubertCounting.Paper.CountingIndependenceValues
public import SchubertCounting.Paper.CountingChartsUniform

/-! # The parameters of the third chart

The parameters `ζ_j` of the third chart are read from the representative `𝓗 = U⁻¹ X` of the
third flag by the prefix solves for the pair `(a, w₀ a')`: `ζ_j = O₁(𝓗)⁻¹ O₂(𝓗)`
(`thirdParam`, `thirdParam_eq`). Along the family `g(b)`
this defines the blocks `ζ_j(b)` (`zetaFam`) and their scalars `ζ_j(0)` at the center
(`zetaCenter`). **The bound for `ζ`** (`zetaFam_rel_mem`): if all prefix fractions `f_{ℓ,I}` have
integral Taylor coefficients and the center lies on the third chart, then every relative block
`ζ_j(b)/ζ_j(0)` has integral Taylor coefficients. The valuation of `𝔽` has residue field `ℂ`
(`complexResidue_val`).
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

/-- **The valuation of `𝔽` has residue field `ℂ`.** -/
theorem complexResidue_val (b : ℕ) : ComplexResidue (val b) where
  val_const c hc := by
    have h := val_eq_zero_of_residue_ne_zero b ⟨_, algebraMap_mem_integers b c⟩
      (by rw [residue_algebraMap]; exact hc)
    exact h
  exists_const x hx := by
    set xi : integers b := ⟨x, (mem_integers_iff b x).2 hx⟩
    refine ⟨residue b xi, ?_⟩
    have h := val_pos_of_residue_eq_zero (xi - ⟨_, algebraMap_mem_integers b (residue b xi)⟩)
      (by rw [map_sub, residue_algebraMap, sub_self])
    exact h

section Recover

variable {Q : Type*} [Ring Q] {n : ℕ}

end Recover

section Param

universe u

variable {n : ℕ}

/-- Observations `O = (O₁, O₂)` reading the parameter `ζ_j` of the chart for `(a, v)` over every
ring of blocks in the universe of `_K` (the prefix solves with uniform data,
`chartMatrix_reads_uniform`).
-/
def IsParamObs (a v : Equiv.Perm (Fin n)) (_K : Type u) (j : ℕ) (O : ObsData n × ObsData n) :
    Prop :=
  ∀ (Q : Type u) [Ring Q] (q : ℕ → Q), (∀ i, IsUnit (q i)) →
    ∀ b : Matrix (Fin n) (Fin n) Q, InUpperBorel b → ReadsParam O (chartMatrix a v q * b) (q j)

/-- The prefix solves give observations reading `ζ_j` for every `j < ℓ(a) - ℓ(v)`. -/
theorem exists_isParamObs {a v : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE v a) (K : Type u) {j : ℕ}
    (hj : j < paramCount a v) : ∃ O, IsParamObs a v K j O := by
  obtain ⟨O, hO⟩ := chartMatrix_reads_uniform.{u} hz
  exact ⟨O ⟨j, hj⟩, fun Q _ q hq b hb => hO Q q hq b hb ⟨j, hj⟩⟩

open Classical in
/-- **The parameter `ζ_j` of the chart for `(a, v)` of the third flag** of a pair `(g, X)`:
`O₁(𝓗)⁻¹ O₂(𝓗)` for `𝓗 = U(g)⁻¹ X`, with the observations of the prefix solves over `K`. -/
noncomputable def thirdParam (a v : Equiv.Perm (Fin n)) (K : Type u) (j : ℕ)
    {Q : Type*} [Ring Q] (g X : Matrix (Fin n) (Fin n) Q) : Q :=
  if hO : ∃ O, IsParamObs a v K j O then
    Ring.inverse (obsH hO.choose.1 g X) * obsH hO.choose.2 g X
  else 0

/-- `thirdParam` is the quotient of the observations chosen for the prefix solves. -/
theorem thirdParam_eq {a v : Equiv.Perm (Fin n)} {K : Type u} {j : ℕ}
    (hO : ∃ O, IsParamObs a v K j O) {Q : Type*} [Ring Q] (g X : Matrix (Fin n) (Fin n) Q) :
    thirdParam a v K j g X = Ring.inverse (obsH hO.choose.1 g X) * obsH hO.choose.2 g X := by
  rw [thirdParam]
  split_ifs
  rfl

/-- Past the number of parameters no observations read `ζ_j`, and `thirdParam` is `0`. -/
theorem thirdParam_of_le {a v : Equiv.Perm (Fin n)} {K : Type u} [Field K] [Algebra ℂ K] {j : ℕ}
    (hj : paramCount a v ≤ j) {Q : Type*} [Ring Q] (g X : Matrix (Fin n) (Fin n) Q) :
    thirdParam a v K j g X = 0 := by
  have hno : ¬ ∃ O, IsParamObs a v K j O := by
    rintro ⟨O, hO⟩
    have hinj := (algebraMap ℂ K).injective
    have hq : ∀ i : ℕ, IsUnit ((fun _ : ℕ => (1 : K)) i) := fun _ => isUnit_one
    have hq' : ∀ i : ℕ, IsUnit (Function.update (fun _ : ℕ => (1 : K)) j (algebraMap ℂ K 2) i) :=
      fun i => by
        rcases eq_or_ne i j with rfl | hi
        · rw [Function.update_self]
          refine isUnit_iff_ne_zero.2 fun h0 => ?_
          rw [← map_zero (algebraMap ℂ K)] at h0
          exact two_ne_zero (hinj h0)
        · rw [Function.update_of_ne hi]; exact isUnit_one
    have e : chartMatrix a v (fun _ : ℕ => (1 : K)) =
        chartMatrix a v (Function.update (fun _ : ℕ => (1 : K)) j (algebraMap ℂ K 2)) := by
      unfold chartMatrix
      exact factorProd_congr _ _ fun i hi => by
          have hij : i ≠ j := by rw [omitCount_chart] at hi; omega
          rw [Function.update_of_ne hij]
    have h1 := (hO K _ hq 1 inUpperBorel_one).2
    have h2 := (hO K _ hq' 1 inUpperBorel_one).2
    rw [← e] at h2
    have h12 : (1 : K) = algebraMap ℂ K 2 := by
      have := h1.trans h2.symm
      rwa [Function.update_self] at this
    rw [← map_one (algebraMap ℂ K)] at h12
    exact absurd (hinj h12) (by norm_num)
  simp [thirdParam, hno]

end Param

variable {K Γ₀ J : Type*} [Field K] [Algebra ℂ K] [LinearOrderedAddCommGroupWithTop Γ₀]
  [Fintype J] {v : AddValuation K Γ₀} {n h : ℕ}

/-- **The bound for the third chart**: if all prefix fractions `f_{ℓ,I}` have integral Taylor
coefficients and `𝓗(0) = X(ζ₀) P_v c₀` lies on the chart for `(a, v)`, then every relative
block `ζ_j(b) / ζ_j(0)` has integral Taylor coefficients. -/
theorem thirdParam_rel_mem (hv : ComplexResidue v) [NeZero h] {T : Matrix (Fin n) (Fin n) K}
    (hT : IsMongeTarget v T)
    {Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h) K)}
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1)
    (hBc : ∀ (u : (Matrix (Fin h) (Fin h) K)ˣ) r c, (Bp r c).map (conjPoly u) =
      (u : Matrix (Fin h) (Fin h) K).map MvPolynomial.C * Bp r c *
        (↑u⁻¹ : Matrix (Fin h) (Fin h) K).map MvPolynomial.C)
    (Xs : Matrix (Fin n) (Fin n) K)
    (hpre : ∀ ℓ (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n),
      constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I) ≠ 0 →
      C (constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I))⁻¹ *
        prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I ∈
          intSeries v (J × Fin h × Fin h))
    {a w : Equiv.Perm (Fin n)} (hz : (permutationCoxeterSystem n).BruhatLE w a) (j : ℕ)
    (hj : j < paramCount a w)
    (hthird : ∃ (ζc : ℕ → K) (c₀ : Matrix (Fin n) (Fin n) K), (∀ k, IsUnit (ζc k)) ∧
      InUpperBorel c₀ ∧ reprH T Xs = chartMatrix a w ζc * c₀)
    (i l : Fin h) :
    C (thirdParam a w K j T Xs)⁻¹ *
      thirdParam a w K j (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk) i l ∈
        intSeries v (J × Fin h × Fin h) := by
  have hex : ∃ O, IsParamObs a w K j O := exists_isParamObs hz K hj
  obtain ⟨ζc, c₀, hζ, hc₀, hH⟩ := hthird
  obtain ⟨⟨sq1, sq2, u1⟩, e⟩ := hex.choose_spec K ζc hζ c₀ hc₀
  rw [← hH] at sq1 sq2 u1 e
  have ho₁ : obsH hex.choose.1 T Xs ≠ 0 := u1.ne_zero
  have ho₂ : obsH hex.choose.2 T Xs ≠ 0 := by
    intro h0
    change ζc j = Ring.inverse (obsH hex.choose.1 T Xs) * obsH hex.choose.2 T Xs at e
    rw [h0, mul_zero] at e
    exact (hζ j).ne_zero e
  rw [thirdParam_eq hex, thirdParam_eq hex, Ring.inverse_eq_inv']
  exact obsRatio_rel_mem hv hT hBi hB0 hBc Xs hpre _ _ sq1 sq2 ho₁ ho₂ i l

end Counting
