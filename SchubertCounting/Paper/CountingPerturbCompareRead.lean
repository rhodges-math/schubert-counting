module

public import SchubertCounting.Paper.CountingPerturbCompareChange

/-! # Readability of the varied charts

Blocks of power series are invertible exactly when their constant terms are. Hence data readable
at the scalar center of a flag are readable at its variations (`isReadable_of_const`,
`isReadable_rotRep`), and the reading of the parameters commutes with ring homomorphisms of
blocks, for instance substitutions (`readPar_map`).
-/

@[expose] public section

universe u

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {K : Type u} [Field K] {n h : ℕ} {σ : Type*}

local notation "Blk" => Matrix (Fin h) (Fin h) (MvPowerSeries σ K)

variable (σ K h) in
/-- The constant term of blocks of power series. -/
noncomputable abbrev ccMat :
    Matrix (Fin h) (Fin h) (MvPowerSeries σ K) →+* Matrix (Fin h) (Fin h) K :=
  (constantCoeff : MvPowerSeries σ K →+* K).mapMatrix

/-- A block whose constant term is invertible is invertible. -/
theorem isUnit_blk_of_map_const {P : Blk} (hP : IsUnit (P.map constantCoeff)) : IsUnit P := by
  rw [Matrix.isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  exact (Matrix.isUnit_iff_isUnit_det _).1 hP

/-- Flattening carries units to units. -/
theorem isUnit_flatBlk {R α : Type*} [CommRing R] [Fintype α] [DecidableEq α]
    {A : Matrix α α (Matrix (Fin h) (Fin h) R)} (hA : IsUnit A) : IsUnit (flatBlk A) := by
  obtain ⟨u, rfl⟩ := hA
  exact ⟨⟨flatBlk (u : Matrix α α _), flatBlk (↑u⁻¹ : Matrix α α _),
    by rw [← flatBlk_mul, u.mul_inv, flatBlk_one],
    by rw [← flatBlk_mul, u.inv_mul, flatBlk_one]⟩, rfl⟩

/-- A square of blocks whose constant term is invertible is invertible. -/
theorem isUnit_of_map_const {l : ℕ} {A : Matrix (Fin l) (Fin l) Blk}
    (hA : IsUnit (A.map (ccMat K h σ))) :
    IsUnit A := by
  refine isUnit_of_flatBlk _ ?_
  rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_flatBlk hA)

/-- **Readability is decided at the constant term.** -/
theorem isReadable_of_const {O : ObsData n × ObsData n} {G : Matrix (Fin n) (Fin n) Blk}
    (hO : IsReadable O (G.map (ccMat K h σ))) : IsReadable O G := by
  obtain ⟨s1, s2, u1⟩ := hO
  have s1' : IsUnit (prefixSquare G O.1.l O.1.hl O.1.R) := isUnit_of_map_const s1
  refine ⟨s1', isUnit_of_map_const s2, isUnit_blk_of_map_const ?_⟩
  rw [← RingHom.mapMatrix_apply, observation_map _ O.1 s1']
  exact u1

/-- Readability is carried by ring homomorphisms. -/
theorem isReadable_map {Q Q' : Type*} [Ring Q] [Ring Q'] (f : Q →+* Q')
    {O : ObsData n × ObsData n} {g : Matrix (Fin n) (Fin n) Q} (hO : IsReadable O g) :
    IsReadable O (g.map f) := by
  obtain ⟨s1, s2, u1⟩ := hO
  exact ⟨isUnit_prefixSquare_map f s1, isUnit_prefixSquare_map f s2,
    observation_map f O.1 s1 ▸ u1.map f⟩

/-- Readability at one matrix of blocks gives readability at every matrix with the same constant
term. -/
theorem isReadable_of_map_eq {O : ObsData n × ObsData n} {G G₁ : Matrix (Fin n) (Fin n) Blk}
    (hG : G.map (ccMat K h σ) = G₁.map (ccMat K h σ)) (hO : IsReadable O G₁) : IsReadable O G :=
  isReadable_of_const (hG ▸ isReadable_map (ccMat K h σ) hO)

/-- **The data of the new chart are readable at the varied flag.** -/
theorem isReadable_rotRep {a₁ z₁ a₂ z₂ π : Equiv.Perm (Fin n)}
    (hz₂ : (permutationCoxeterSystem n).BruhatLE z₂ a₂) {d : Fin n → K} {q q' : ℕ → K}
    (hq' : ∀ i, q' i ≠ 0) {b₀ : Matrix (Fin n) (Fin n) K} (hb₀ : InUpperBorel b₀)
    (hc : diagonal d * permBlock π * chartMatrix a₁ z₁ q = chartMatrix a₂ z₂ q' * b₀)
    {B : ℕ → Blk} (hB0 : ∀ j, (B j).map constantCoeff = 1) (j : Fin (paramCount a₂ z₂)) :
    IsReadable (chartObs K hz₂ j) (rotRep d π a₁ z₁ q B) := by
  refine isReadable_of_const ?_
  rw [rotRep_map_const hB0, hc]
  exact isReadable_map _
    (chartObs_spec (K := K) hz₂ K q' (fun i => isUnit_iff_ne_zero.2 (hq' i)) b₀ hb₀ j).1

omit [Field K] in
/-- **The reading of the parameters commutes with ring homomorphisms.** -/
theorem readPar_map {Q Q' : Type*} [Ring Q] [Ring Q'] (f : Q →+* Q') {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) {g : Matrix (Fin n) (Fin n) Q}
    {j : Fin (paramCount a z)} (hO : IsReadable (chartObs K hz j) g) :
    f (readPar K hz g j) = readPar K hz (g.map f) j := by
  obtain ⟨s1, s2, u1⟩ := hO
  rw [readPar, readPar, map_mul, map_ringInverse f u1, observation_map f _ s1,
    observation_map f _ s2]

omit [Field K] in
/-- `readPar` returns the parameters of a representative of the chart. -/
theorem readPar_chart {a z : Equiv.Perm (Fin n)} (hz : (permutationCoxeterSystem n).BruhatLE z a)
    {Q : Type u} [Ring Q] {q : ℕ → Q} (hq : ∀ i, IsUnit (q i)) {b : Matrix (Fin n) (Fin n) Q}
    (hb : InUpperBorel b) (j : Fin (paramCount a z)) :
    readPar K hz (chartMatrix a z q * b) j = q j :=
  ((chartObs_spec (K := K) hz Q q hq b hb j).2).symm

/-- The chart depends only on its first `paramCount a z` parameters. -/
theorem chartMatrix_congr' {Q : Type*} [Ring Q] {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) {q q' : ℕ → Q}
    (hqq : ∀ j, j < paramCount a z → q j = q' j) : chartMatrix a z q = chartMatrix a z q' := by
  rw [chartMatrix_eq hz, chartMatrix_eq hz, shearX_congr a z hqq]

/-- The scalar block `c I_h` is the image of `c`. -/
theorem C_smul_one_eq (c : K) : (C c : MvPowerSeries σ K) • (1 : Blk) = algebraMap K Blk c := by
  ext i l
  rw [Matrix.smul_apply, Matrix.algebraMap_matrix_apply, Matrix.one_apply]
  split_ifs <;> simp [MvPowerSeries.algebraMap_apply]

/-- The rotated representative is the image of the scalar rotation times the varied chart. -/
theorem rotRep_eq_map (d : Fin n → K) (π a z : Equiv.Perm (Fin n)) (q : ℕ → K) (B : ℕ → Blk) :
    rotRep d π a z q B = (diagonal d * permBlock π).map (algebraMap K Blk) *
      chartMatrix a z fun j => (C (q j) : MvPowerSeries σ K) • B j := by
  rw [rotRep, Matrix.map_mul, permBlock_map_hom, diagonal_map (map_zero _)]
  simp only [C_smul_one_eq]

end Counting
