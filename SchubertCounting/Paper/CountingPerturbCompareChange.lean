module

public import SchubertCounting.Paper.CountingPerturbCompareInt
public import SchubertCounting.Paper.CountingPerturbThirdFlagZeta
public import SchubertCounting.Paper.CountingChartsUniform
public import SchubertCounting.Paper.CountingPerturbCyclicChange

/-! # The change of chart of a common flag

To read the new chart in the old one, use the prefix solves that recover the parameters of a
chart from its flag. Each relative observation then has integral Taylor coefficients and
constant term `I_h`, and this remains true for the products and inverses reading the parameters.

The old chart for `(a₁, z₁)` is varied by `q_j ↦ q_j (I_h + ξ_j)` (`relVar`); the common flag is
`D P_π X(q̃) P_{z₁}` with the diagonal multipliers held at their scalar centers, and its scalar
center lies on the new chart for `(a₂, z₂)` with parameters `q'`. The new parameters are read by
the prefix solves (`chartObs`, `readPar`), and **`flagChange`** is the relative variation
`q'_j⁻¹ q̂_j - I_h`. **`flagChange_mem`**: it has integral Taylor coefficients and no constant
term.
-/

@[expose] public section

universe u

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {K : Type u} {Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

/-- **The varied parameters of a chart** relative to the scalar center: `I_h + ξ_j` for
`j < p`, with the entries of `ξ_j` the variables `(j, i, l)`. -/
noncomputable def relVar (p h : ℕ) (j : ℕ) :
    Matrix (Fin h) (Fin h) (MvPowerSeries (Fin p × Fin h × Fin h) K) :=
  1 + Matrix.of fun i l => if hj : j < p then X (⟨j, hj⟩, i, l) else 0

/-- The varied parameters are integral. -/
theorem relVar_mem (p h j : ℕ) (i l : Fin h) :
    (relVar p h j : Matrix (Fin h) (Fin h) (MvPowerSeries _ K)) i l ∈ intSeries v _ := by
  rw [relVar, Matrix.add_apply, Matrix.of_apply]
  refine Subring.add_mem _ ?_ ?_
  · rw [Matrix.one_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  · split_ifs
    · exact X_mem_intSeries_of _
    · exact zero_mem _

/-- The varied parameters have constant term `I_h`. -/
theorem relVar_const (p h j : ℕ) :
    (relVar p h j : Matrix (Fin h) (Fin h) (MvPowerSeries _ K)).map constantCoeff = 1 := by
  ext i l
  rw [relVar, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add]
  split_ifs
  · rw [constantCoeff_X, add_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · rw [map_zero, add_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp

/-- **The prefix solves reading the chart for `(a, z)`**, uniform over the rings of blocks of the
universe of `K`. -/
noncomputable def chartObs (_K : Type u) {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    Fin (paramCount a z) → ObsData n × ObsData n :=
  (chartMatrix_reads_uniform.{u} hz).choose

omit [Field K] in
/-- `chartObs` reads every parameter at every representative of the chart. -/
theorem chartObs_spec {a z : Equiv.Perm (Fin n)} (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (Q : Type u) [Ring Q] (q : ℕ → Q) (hq : ∀ i, IsUnit (q i)) (b : Matrix (Fin n) (Fin n) Q)
    (hb : InUpperBorel b) (j : Fin (paramCount a z)) :
    ReadsParam (chartObs K hz j) (chartMatrix a z q * b) (q j) :=
  (chartMatrix_reads_uniform.{u} hz).choose_spec Q q hq b hb j

/-- **The parameters read by the prefix solves**: `O₁⁻¹ O₂` with the data `chartObs`. -/
noncomputable def readPar (K : Type u) {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) {Q : Type*} [Ring Q]
    (g : Matrix (Fin n) (Fin n) Q) (j : Fin (paramCount a z)) : Q :=
  Ring.inverse (observation (chartObs K hz j).1 g) * observation (chartObs K hz j).2 g

/-- **The change of chart of a common flag**: the relative variation `q'_j⁻¹ q̂_j - I_h` of the
parameters `q̂` of the chart for `(a₂, z₂)` read at `D P_π X(q̃) P_{z₁}`, as a formal map of the
relative variations `ξ` of the chart for `(a₁, z₁)`. -/
noncomputable def flagChange {a₂ z₂ : Equiv.Perm (Fin n)}
    (hz₂ : (permutationCoxeterSystem n).BruhatLE z₂ a₂) (d : Fin n → K)
    (π a₁ z₁ : Equiv.Perm (Fin n)) (q q' : ℕ → K) (h : ℕ)
    (p : Fin (paramCount a₂ z₂) × Fin h × Fin h) :
    MvPowerSeries (Fin (paramCount a₁ z₁) × Fin h × Fin h) K :=
  C (q' p.1)⁻¹ * readPar K hz₂ (rotRep d π a₁ z₁ q (relVar _ h)) p.1 p.2.1 p.2.2 -
    (1 : Matrix (Fin h) (Fin h) (MvPowerSeries _ K)) p.2.1 p.2.2

variable {σ : Type*}

/-- The rotated representative reduces to the scalar center. -/
theorem rotRep_map_const {d : Fin n → K} {π a z : Equiv.Perm (Fin n)} {q : ℕ → K}
    {B : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB0 : ∀ j, (B j).map constantCoeff = 1) :
    (rotRep d π a z q B).map (constantCoeff : MvPowerSeries σ K →+* K).mapMatrix =
      (diagonal d * permBlock π * chartMatrix a z q).map
        (algebraMap K (Matrix (Fin h) (Fin h) K)) := by
  set f := (constantCoeff : MvPowerSeries σ K →+* K).mapMatrix (m := Fin h)
  set φ := algebraMap K (Matrix (Fin h) (Fin h) K)
  rw [rotRep, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
    chartMatrix_map_hom f, chartMatrix_map_hom φ, permBlock_map_hom f, permBlock_map_hom φ,
    diagonal_map (map_zero f), diagonal_map (map_zero φ)]
  have e : ∀ c : K, ∀ B' : Matrix (Fin h) (Fin h) (MvPowerSeries σ K),
      B'.map constantCoeff = 1 → f ((C c : MvPowerSeries σ K) • B') = φ c := by
    intro c B' hB'
    rw [Algebra.algebraMap_eq_smul_one, ← hB']
    ext i l
    simp [f]
  congr 2
  · exact congrArg diagonal (funext fun r => e _ _ (Matrix.map_one _ (map_zero _) (map_one _)))
  · exact funext fun j => e _ _ (hB0 j)

/-- A block whose constant term is a nonzero scalar is a unit. -/
theorem isUnit_of_const_smul {P : Matrix (Fin h) (Fin h) (MvPowerSeries σ K)} {o : K}
    (ho : o ≠ 0) (hP : P.map constantCoeff = o • 1) : IsUnit P := by
  rw [Matrix.isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
    RingHom.mapMatrix_apply, hP, Matrix.det_smul, Matrix.det_one, mul_one]
  exact (IsUnit.mk0 _ ho).pow _

/-- The scalar block `o I_h` has ring inverse `o⁻¹ I_h`. -/
theorem ringInverse_smul_one {o : K} (ho : o ≠ 0) :
    Ring.inverse (o • (1 : Matrix (Fin h) (Fin h) K)) = o⁻¹ • 1 :=
  ring_inverse_eq (by rw [smul_mul_smul, Matrix.one_mul, mul_inv_cancel₀ ho, one_smul])
    (by rw [smul_mul_smul, Matrix.one_mul, inv_mul_cancel₀ ho, one_smul])

/-- **The change of chart of a common flag is integral.** Let the parameter values of the chart
for `(a₁, z₁)` at `q` be independent, hold the diagonal multipliers `d` at their scalar centers,
and let the scalar center `D P_π X(q) P_{z₁}` lie on the chart for `(a₂, z₂)` with parameters
`q'`. Then every coordinate of the change of chart has integral Taylor coefficients and no
constant term. -/
theorem flagChange_mem [NeZero h] {a₁ z₁ a₂ z₂ π : Equiv.Perm (Fin n)}
    (hz₁ : (permutationCoxeterSystem n).BruhatLE z₁ a₁)
    (hz₂ : (permutationCoxeterSystem n).BruhatLE z₂ a₂) {d : Fin n → K} (hd : ∀ r, d r ≠ 0)
    {q q' : ℕ → K} (hw : IndepVals fun j : Fin (paramCount a₁ z₁) => v (q j))
    (hq' : ∀ i, q' i ≠ 0) {b₀ : Matrix (Fin n) (Fin n) K} (hb₀ : InUpperBorel b₀)
    (hc : diagonal d * permBlock π * chartMatrix a₁ z₁ q = chartMatrix a₂ z₂ q' * b₀)
    (p : Fin (paramCount a₂ z₂) × Fin h × Fin h) :
    flagChange hz₂ d π a₁ z₁ q q' h p ∈ intSeries v _ ∧
      constantCoeff (flagChange hz₂ d π a₁ z₁ q q' h p) = 0 := by
  obtain ⟨j, i, l⟩ := p
  set O := chartObs K hz₂ j
  set g := diagonal d * permBlock π * chartMatrix a₁ z₁ q
  set B := (relVar (K := K) (paramCount a₁ z₁) h)
  set G := rotRep d π a₁ z₁ q B
  have hread := chartObs_spec (K := K) hz₂ K q' (fun i => isUnit_iff_ne_zero.2 (hq' i)) b₀ hb₀ j
  rw [← hc] at hread
  obtain ⟨⟨s1, s2, u1⟩, e⟩ := hread
  obtain ⟨t1, o₁, hc1, hi1⟩ := obs_rot_rel hz₁ hd hw O.1 s1 (relVar_mem _ h) (relVar_const _ h)
  obtain ⟨t2, o₂, hc2, hi2⟩ := obs_rot_rel hz₁ hd hw O.2 s2 (relVar_mem _ h) (relVar_const _ h)
  have hmap : ∀ (O' : ObsData n), IsUnit (prefixSquare g O'.l O'.hl O'.R) →
      IsUnit (prefixSquare G O'.l O'.hl O'.R) →
        (observation O' G).map constantCoeff = observation O' g • 1 := by
    intro O' hs ht
    have e1 := observation_map (constantCoeff : MvPowerSeries _ K →+* K).mapMatrix O' ht
    have e2 := observation_map (algebraMap K (Matrix (Fin h) (Fin h) K)) O' hs
    rw [rotRep_map_const (relVar_const _ h), ← e2, Algebra.algebraMap_eq_smul_one] at e1
    exact e1
  have hsc : ∀ {x y : K}, x • (1 : Matrix (Fin h) (Fin h) K) = y • 1 → x = y := by
    intro x y hxy
    have := congrFun (congrFun hxy 0) 0
    simpa using this
  have ho₁ : o₁ = observation O.1 g := hsc (hc1.symm.trans (hmap O.1 s1 t1))
  have ho₂ : o₂ = observation O.2 g := hsc (hc2.symm.trans (hmap O.2 s2 t2))
  have ho₁0 : o₁ ≠ 0 := by rw [ho₁]; exact u1.ne_zero
  have ho₂0 : o₂ ≠ 0 := by
    intro h0
    rw [← ho₂, h0, mul_zero] at e
    exact hq' j e
  have hqe : q' j = o₁⁻¹ * o₂ := by rw [e, ho₁, ho₂, Ring.inverse_eq_inv']
  have hr := ratio_rel_mem ho₁0 ho₂0 (hi1 ho₁0) (hi2 ho₂0) hc1 i l
  have hP₁ : IsUnit (observation O.1 G) := isUnit_of_const_smul ho₁0 hc1
  simp only [flagChange, readPar]
  rw [hqe]
  refine ⟨Subring.sub_mem _ hr (UpdSystem.one_mem_intSeries i l), ?_⟩
  rw [map_sub, map_mul, constantCoeff_C]
  have hcc : constantCoeff ((Ring.inverse (observation O.1 G) * observation O.2 G) i l) =
      ((Ring.inverse (o₁ • (1 : Matrix (Fin h) (Fin h) K))) * (o₂ • 1)) i l := by
    rw [← hc1, ← hc2]
    have := map_ringInverse (constantCoeff : MvPowerSeries _ K →+* K).mapMatrix hP₁
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    rw [← this, ← Matrix.map_mul]
    rfl
  rw [hcc, ringInverse_smul_one ho₁0, smul_mul_smul, Matrix.one_mul, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · field_simp
    simp
  · simp

end Counting
