module

public import SchubertCounting.Paper.CountingPerturbCompareShear
public import SchubertCounting.Paper.CountingChartsSolve

/-! # Prefix solves of a rotated chart in the update square

The new chart is read in the old one by prefix solves of `D P_π X(q) P_z`. Reversal just permutes
the rows used for their inputs and observations, and a fixed diagonal rescales each observed block
by the row multiplier on the left and the inverse pivot row multiplier on the right. For an
observation `O` the update system `obsSys a z π O` has the shears of the chart for `(a, z)`, the
inputs in rows `z(0), …, z(l - 1)`, the pivot rows `π⁻¹(R)` and the observed row `π⁻¹(row)`, and
**`observation_rot`** expresses the observation through it.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- **The update system of an observation** `O` of `D P_π X(q) P_z`. -/
def obsSys (a z π : Equiv.Perm (Fin n)) (O : ObsData n) :
    UpdSystem n (chartPairs a z).length O.l 1 :=
  UpdSystem.ofPairs (chartPairs a z) (shearPairs_ne _ _ _) (fun j => z (Fin.castLE O.hl j))
    (z.injective.comp (Fin.castLE_injective O.hl)) (fun i => π.symm (O.R i))
    fun _ => π.symm O.row

/-- The inputs of `obsSys` are placed in the rows `z(0), …, z(l - 1)`. -/
@[simp] theorem obsSys_place (a z π : Equiv.Perm (Fin n)) (O : ObsData n) (j : Fin O.l) :
    (obsSys a z π O).place j = z (Fin.castLE O.hl j) := rfl

/-- The pivot rows of `obsSys` are `π⁻¹(R)`. -/
@[simp] theorem obsSys_piv (a z π : Equiv.Perm (Fin n)) (O : ObsData n) (i : Fin O.l) :
    (obsSys a z π O).piv i = π.symm (O.R i) := rfl

/-- The observed row of `obsSys` is `π⁻¹(row)`. -/
@[simp] theorem obsSys_obs (a z π : Equiv.Perm (Fin n)) (O : ObsData n) (o : Fin 1) :
    (obsSys a z π O).obs o = π.symm O.row := rfl

/-- The parameters of a chart in order of application. -/
def revPar {m : ℕ} (q : ℕ → Q) : Fin m → Q := fun t => q (m - 1 - t)

/-- The state after all steps is the first `l` columns of `X(q) P_z`. -/
theorem state_obsSys {a z : Equiv.Perm (Fin n)} (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (π : Equiv.Perm (Fin n)) (O : ObsData n) (q : ℕ → Q) (r : Fin n) (j : Fin O.l) :
    (obsSys a z π O).state (revPar q) (chartPairs a z).length r j =
      chartMatrix a z q r (Fin.castLE O.hl j) := by
  have e : (obsSys a z π O).prodTo (revPar q) (chartPairs a z).length = shearX a z q :=
    (UpdSystem.prodTo_ofPairs (chartPairs a z) (shearPairs_ne _ _ _) _
      (z.injective.comp (Fin.castLE_injective O.hl)) _ _ q).trans
        (shearX_eq_shearProd a z q).symm
  rw [UpdSystem.state, e, chartMatrix_eq hz, mul_permBlock_apply, Matrix.mul_apply,
    Finset.sum_eq_single (z (Fin.castLE O.hl j))]
  · simp [UpdSystem.placeMat]
  · intro y _ hy
    simp [UpdSystem.placeMat, Ne.symm hy]
  · simp

variable {a z π : Equiv.Perm (Fin n)} {d : Fin n → Q}

/-- The prefix square of `D P_π X(q) P_z` is the pivot minor scaled by the pivot multipliers. -/
theorem prefixSquare_rot (hz : (permutationCoxeterSystem n).BruhatLE z a) (O : ObsData n)
    (q : ℕ → Q) :
    prefixSquare (diagonal d * permBlock π * chartMatrix a z q) O.l O.hl O.R =
      diagonal (fun i => d (O.R i)) * (obsSys a z π O).pivMinor (revPar q) := by
  ext i j
  rw [prefixSquare, submatrix_apply, Matrix.mul_assoc, diagonal_mul, permBlock_mul_apply,
    diagonal_mul, UpdSystem.pivMinor, state_obsSys hz]
  rfl

/-- **The observation of a rotated chart through the update square**: the observed block of
`D P_π X(q) P_z` is the row multiplier times the observed rows times the inverse pivot minor of
`obsSys a z π O`, times the inverse multiplier of the pivot row. -/
theorem observation_rot (hz : (permutationCoxeterSystem n).BruhatLE z a) (hd : ∀ r, IsUnit (d r))
    (O : ObsData n) (q : ℕ → Q)
    (hsq : IsUnit (prefixSquare (diagonal d * permBlock π * chartMatrix a z q) O.l O.hl O.R)) :
    IsUnit ((obsSys a z π O).pivMinor (revPar q)) ∧
      observation O (diagonal d * permBlock π * chartMatrix a z q) =
        d O.row * ((obsSys a z π O).obsRows (revPar q) *
          Ring.inverse ((obsSys a z π O).pivMinor (revPar q))) 0 O.col *
            Ring.inverse (d (O.R O.col)) := by
  set P := (obsSys a z π O).pivMinor (revPar q)
  set D : Matrix (Fin O.l) (Fin O.l) Q := diagonal fun i => d (O.R i)
  set Di : Matrix (Fin O.l) (Fin O.l) Q := diagonal fun i => Ring.inverse (d (O.R i))
  have hDDi : D * Di = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => Ring.mul_inverse_cancel _ (hd _))
  have hDiD : Di * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => Ring.inverse_mul_cancel _ (hd _))
  rw [prefixSquare_rot hz] at hsq
  have hP : IsUnit P := by
    have e : P = Di * (D * P) := by rw [← Matrix.mul_assoc, hDiD, Matrix.one_mul]
    rw [e]
    exact (show IsUnit Di from ⟨⟨Di, D, hDiD, hDDi⟩, rfl⟩).mul hsq
  refine ⟨hP, ?_⟩
  have hinv : Ring.inverse (D * P) = Ring.inverse P * Di := by
    refine ring_inverse_eq ?_ ?_
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, Ring.mul_inverse_cancel _ hP, Matrix.one_mul,
        hDDi]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Di, hDiD, Matrix.one_mul,
        Ring.inverse_mul_cancel _ hP]
  rw [observation, prefixSolve, prefixSquare_rot hz, hinv, ← Matrix.mul_assoc, mul_diagonal]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [prefixCols, submatrix_apply, id, UpdSystem.obsRows]
  rw [Matrix.mul_assoc, diagonal_mul, permBlock_mul_apply, ← state_obsSys hz π O q, mul_assoc]
  rfl

end Counting
