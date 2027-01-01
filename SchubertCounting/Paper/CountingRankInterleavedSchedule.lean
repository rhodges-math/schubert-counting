module

public import SchubertCounting.Paper.CountingRankChart
public import SchubertCounting.Paper.CountingIncidenceRealize

/-! # The interleaved update order in the rank-fourteen example -/

@[expose] public section

namespace Counting.Incidence

open Matrix MulOpposite BruhatIntervals.TypeA

variable {n : ℕ} {R : Type*} [CommRing R]

private theorem columnSteps_lower (L : List (Fin n × Fin n × ℕ))
    (hL : ∀ s ∈ L, s.2.1 < s.1) (y : ℕ → R) :
    IsLowerUni ((L.map fun s => shear s.1 s.2.1 (-y s.2.2)).prod) := by
  induction L with
  | nil => exact isLowerUni_one
  | cons s L ih =>
    exact (isLowerUni_shear (hL s List.mem_cons_self) _).mul
      (ih fun t ht => hL t (List.mem_cons_of_mem _ ht))

private theorem rowSteps_lower (L : List (Fin n × Fin n × ℕ))
    (hL : ∀ s ∈ L, s.2.1 < s.1) (x : ℕ → R) :
    IsLowerUni ((L.map fun s => shear s.1 s.2.1 (x s.2.2)).reverse.prod) := by
  induction L with
  | nil => exact isLowerUni_one
  | cons s L ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact (ih fun t ht => hL t (List.mem_cons_of_mem _ ht)).mul
      (isLowerUni_shear (hL s List.mem_cons_self) _)

private theorem apply_columnSteps_comm (L : List (Fin n × Fin n × ℕ))
    (hL : ∀ s ∈ L, s.2.1 < s.1) (x y : ℕ → R)
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, i < j → A i j = 0) :
    applyChanges (L.flatMap columnChanges) x y (lowerEntries A) =
      lowerEntries (A * (L.map fun s => shear s.1 s.2.1 (-y s.2.2)).prod) := by
  let u := (RingEquiv.toOpposite R).symm.toRingHom
  have hAop : ∀ i j, i < j → A.map op i j = 0 := by
    intro i j hij
    rw [Matrix.map_apply, hA i j hij, op_zero]
  have hEval := apply_columnSteps L hL x y (A.map op) hAop
  have hProd (L' : List (Fin n × Fin n × ℕ)) :
      ((L'.map fun s => shear s.1 s.2.1 (op (-y s.2.2))).prod).map u =
        (L'.map fun s => shear s.1 s.2.1 (-y s.2.2)).prod := by
    induction L' with
    | nil => exact Matrix.map_one _ (map_zero u) (map_one u)
    | cons s L' ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.map_mul, ih, shear_map]
      rfl
  change applyChanges (L.flatMap columnChanges) x y (lowerEntries A) =
    lowerEntries (((A.map op) * (L.map fun s => shear s.1 s.2.1 (op (-y s.2.2))).prod).map u)
    at hEval
  rw [Matrix.map_mul, hProd] at hEval
  exact hEval

/-- Executing the row factors between two segments of the column schedule
gives the same incidence output as executing all column factors first. -/
theorem apply_interleaved_chart_schedule {a a' z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (cut : ℕ) (x y : ℕ → R)
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, i < j → A i j = 0) :
    let left := chartSteps a z
    let right := chartSteps a' z
    applyChanges ((right.take cut).flatMap columnChanges ++
      left.flatMap rowChanges ++ (right.drop cut).flatMap columnChanges) x y (lowerEntries A) =
      applyChanges (schedule a a' z) x y (lowerEntries A) := by
  intro L R'
  let P := ((R'.take cut).map fun s => shear s.1 s.2.1 (-y s.2.2)).prod
  let Q := ((R'.drop cut).map fun s => shear s.1 s.2.1 (-y s.2.2)).prod
  let X := ((L.map fun s => shear s.1 s.2.1 (x s.2.2)).reverse).prod
  have hP : ∀ s ∈ R'.take cut, s.2.1 < s.1 := fun s hs =>
    chartSteps_lt hz' s (List.mem_of_mem_take hs)
  have hQ : ∀ s ∈ R'.drop cut, s.2.1 < s.1 := fun s hs =>
    chartSteps_lt hz' s (List.mem_of_mem_drop hs)
  have hL : ∀ s ∈ L, s.2.1 < s.1 := chartSteps_lt hz
  have hAP := lower_mul hA (columnSteps_lower _ hP y).1
  have hAPQ := lower_mul hAP (columnSteps_lower _ hQ y).1
  have hXAP := lower_mul (rowSteps_lower _ hL x).1 hAP
  have hFull : R'.flatMap columnChanges = (R'.take cut).flatMap columnChanges ++
      (R'.drop cut).flatMap columnChanges := by rw [← List.flatMap_append, List.take_append_drop]
  simp only [applyChanges_append]
  rw [apply_columnSteps_comm _ hP x y A hA, apply_rowSteps _ hL x y (A * P) hAP,
    apply_columnSteps_comm _ hQ x y (X * (A * P)) hXAP]
  change lowerEntries ((X * (A * P)) * Q) =
    applyChanges (R'.flatMap columnChanges ++ L.flatMap rowChanges) x y (lowerEntries A)
  rw [hFull]
  simp only [applyChanges_append]
  rw [apply_columnSteps_comm _ hP x y A hA, apply_columnSteps_comm _ hQ x y (A * P) hAP,
    apply_rowSteps _ hL x y ((A * P) * Q) hAPQ, Matrix.mul_assoc]

end Counting.Incidence
