module

public import SchubertCounting.Paper.CountingCyclicFlagRotation
public import SchubertCounting.Paper.CountingPerturbCompareRead
public import SchubertCounting.Paper.CountingGenericTransfer

/-! # Reading the rotated flag coordinates over an embedded field -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA

universe u

variable {n : ℕ} {K K' : Type u} [Field K] [Field K']

/-- The `x`-part of a parameter list commutes with ring homomorphisms. -/
theorem xPart_map_hom (f : K →+* K') (dx : ℕ) {d : ℕ} (q : Fin d → K) :
    (fun j => f (xPart dx q j)) = xPart dx (f ∘ q) := by
  funext j
  unfold xPart
  split_ifs <;> simp [Function.comp_apply]

/-- The `y`-part of a parameter list commutes with ring homomorphisms. -/
theorem yPart_map_hom (f : K →+* K') (dx : ℕ) {d : ℕ} (q : Fin d → K) :
    (fun j => f (yPart dx q j)) = yPart dx (f ∘ q) := by
  funext j
  unfold yPart
  split_ifs <;> simp [Function.comp_apply]

/-- Chart solutions are carried forward by a field embedding. -/
theorem ChartSolution.map (f : K →+* K') {a a' z : Equiv.Perm (Fin n)}
    {g : Matrix (Fin n) (Fin n) K} {q : Fin (numParams a a' z) → K}
    (hq : ChartSolution a a' z g q) : ChartSolution a a' z (g.map f) (f ∘ q) := by
  obtain ⟨hNZ, c, hc, he⟩ := hq
  refine ⟨fun i => (map_ne_zero f).mpr (hNZ i), c.map f, hc.map f, ?_⟩
  have h := congrArg (fun M => M.map f) he
  simpa only [Matrix.map_mul, chartMatrix_map_hom, xPart_map_hom, yPart_map_hom] using h

/-- The flag rotation is compatible with field embeddings. -/
theorem rotatedFlagPair_map (f : K →+* K') {g U F : Matrix (Fin n) (Fin n) K}
    (hU : IsUpperUni U) :
    (rotatedFlagPair g U F).1.map f = (rotatedFlagPair (g.map f) (U.map f) (F.map f)).1 ∧
      (rotatedFlagPair g U F).2.map f = (rotatedFlagPair (g.map f) (U.map f) (F.map f)).2 := by
  constructor
  · simp only [rotatedFlagPair, Matrix.map_mul, permBlock_map_hom, ringInverse_map f hU.isUnit]
  · simp only [rotatedFlagPair, Matrix.map_mul, permBlock_map_hom, diagonal_map (map_zero f),
      Matrix.map_apply, map_inv₀]

private theorem isUnit_matrix_of_map (f : K →+* K') {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} (hA : IsUnit (A.map f)) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det] at hA
  change IsUnit (f.mapMatrix A).det at hA
  rw [← RingHom.map_det, isUnit_iff_ne_zero] at hA
  exact (Matrix.isUnit_iff_isUnit_det _).mpr ((map_ne_zero f).mp hA).isUnit

/-- A field embedding reflects readability of both observation matrices. -/
theorem isReadable_of_field_map (f : K →+* K') {O : ObsData n × ObsData n}
    {g : Matrix (Fin n) (Fin n) K} (h : IsReadable O (g.map f)) : IsReadable O g := by
  have h₁ : IsUnit (prefixSquare g O.1.l O.1.hl O.1.R) := isUnit_matrix_of_map f h.1
  have h₂ : IsUnit (prefixSquare g O.2.l O.2.hl O.2.R) := isUnit_matrix_of_map f h.2.1
  have hMap := observation_map f O.1 h₁
  refine ⟨h₁, h₂, isUnit_iff_ne_zero.mpr ((map_ne_zero f).mp ?_)⟩
  rw [hMap]
  exact h.2.2.ne_zero

/-- If the image of a representative lies on a chart, its chart parameters are the
images of the rational observations of the original matrix. -/
theorem readPar_of_field_map (f : K →+* K') {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    {g : Matrix (Fin n) (Fin n) K} {q : ℕ → K'} (hq : ∀ j, IsUnit (q j))
    {c : Matrix (Fin n) (Fin n) K'} (hc : InUpperBorel c)
    (he : g.map f = chartMatrix a z q * c) (j : Fin (paramCount a z)) :
    f (readPar K hz g j) = q j := by
  have hRead := (chartObs_spec (K := K) hz K' q hq c hc j).1
  have h := readPar_map f hz (isReadable_of_field_map f (he.symm ▸ hRead))
  rw [h, he, readPar_chart hz hq hc]

end Counting
