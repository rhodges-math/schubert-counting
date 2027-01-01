module

public import SchubertCounting.Paper.CountingPerturbCompareLin
public import SchubertCounting.Paper.CountingTangentDiagonal
public import SchubertCounting.Paper.CountingPerturbCyclicLin

/-! # The diagonal subspace of a chart

A block diagonal with entries `L_i` sends a chart parameter `q` at `(p, c)` to `L_c q L_p⁻¹`. In
relative coordinates the multipliers vary by units with constant term `I_h`. Hence the changes
remain integral, and the additional first variations are the differences `l_c - l_p`.

The relative multipliers are `Λ_r = I_h + λ_r` (`multBlk`) and the relative chart parameters
`Ξ_j = I_h + ξ_j` (`chartBlk`). The relative diagonal action on the chart for `(a, z)` is
`Ξ_j ↦ Λ_{c_j} Ξ_j Λ_{p_j}⁻¹` at the roots `(p_j, c_j)` of its shears (`diagRelBlk`, coordinates
`diagRel`). **`diagonal_mul_chartMatrix`**: `diag(L) X(q) P_z = X(L_c q L_p⁻¹) P_z diag(L ∘ z)`
(`conjChart`); for the relative multipliers this is the relative action (`conjChart_chartBlk`).
-/

@[expose] public section

universe u

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {K : Type u} [Field K] {Γ₀ : Type*} [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

/-- The conjugated parameters at the roots of the shears, in closed form. -/
theorem conjParams_eq {Q : Type*} [Ring Q] (σ : Equiv.Perm (Fin n)) (w : List (Fin (n - 1)))
    (ch : List Bool) (L L' : Fin n → Q) (q : ℕ → Q) (j : ℕ) :
    conjParams σ w ch L L' q j = if hj : j < (shearPairs σ w ch).length then
      L (shearPairs σ w ch)[j].1 * q j * L' (shearPairs σ w ch)[j].2 else q j := by
  induction w generalizing σ ch q j with
  | nil => simp [conjParams, shearPairs]
  | cons i w ih =>
    cases ch with
    | nil => simp [conjParams, shearPairs]
    | cons b ch =>
      cases b with
      | true => simp only [conjParams, shearPairs]; exact ih _ _ _ _
      | false =>
        cases j with
        | zero => simp [conjParams, shearPairs]
        | succ j =>
          simp only [conjParams, shearPairs, consSeq]
          rw [ih]
          simp only [List.length_cons, List.getElem_cons_succ]
          exact dite_congr (propext Nat.add_lt_add_iff_right).symm (fun _ => rfl) fun _ => rfl

variable {σ τ : Type*}

/-- **The relative multipliers** `Λ_r = I_h + λ_r`, with the entries of `λ_r` the variables
`inr (r, i, l)`. -/
noncomputable def multBlk (n h : ℕ) (r : Fin n) :
    Matrix (Fin h) (Fin h) (MvPowerSeries (σ ⊕ (Fin n × Fin h × Fin h)) K) :=
  1 + Matrix.of fun i l => X (Sum.inr (r, i, l))

/-- **The relative chart parameters** `Ξ_j = I_h + ξ_j`, `j < p`, with the entries of `ξ_j` the
variables `inl (j, i, l)`. -/
noncomputable def chartBlk (p h : ℕ) (j : ℕ) :
    Matrix (Fin h) (Fin h) (MvPowerSeries ((Fin p × Fin h × Fin h) ⊕ τ) K) :=
  1 + Matrix.of fun i l => if hj : j < p then X (Sum.inl (⟨j, hj⟩, i, l)) else 0

/-- Blocks `I_h` plus variables have constant term `I_h`. -/
theorem multBlk_const (r : Fin n) :
    (multBlk (K := K) (σ := σ) n h r).map constantCoeff = 1 := by
  ext i l
  simp [multBlk, Matrix.one_apply]

/-- Blocks `I_h` plus variables have constant term `I_h`. -/
theorem chartBlk_const (p j : ℕ) :
    (chartBlk (K := K) (τ := τ) p h j).map constantCoeff = 1 := by
  ext i l
  simp only [chartBlk, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add]
  split_ifs <;> simp [Matrix.one_apply]

/-- The relative multipliers are integral. -/
theorem multBlk_mem (r : Fin n) (i l : Fin h) :
    multBlk (K := K) (σ := σ) n h r i l ∈ intSeries v _ := by
  rw [multBlk, Matrix.add_apply, Matrix.of_apply]
  exact Subring.add_mem _ (UpdSystem.one_mem_intSeries i l) (X_mem_intSeries_of _)

/-- The relative chart parameters are integral. -/
theorem chartBlk_mem (p j : ℕ) (i l : Fin h) :
    chartBlk (K := K) (τ := τ) p h j i l ∈ intSeries v _ := by
  rw [chartBlk, Matrix.add_apply, Matrix.of_apply]
  refine Subring.add_mem _ (UpdSystem.one_mem_intSeries i l) ?_
  split_ifs
  · exact X_mem_intSeries_of _
  · exact zero_mem _

/-- The variables of the relative diagonal action on the chart for `(a, z)`: the chart
variables `inl (j, i, l)` and the multiplier variables `inr (r, i, l)`. -/
abbrev diagVars (a z : Equiv.Perm (Fin n)) (h : ℕ) : Type :=
  (Fin (paramCount a z) × Fin h × Fin h) ⊕ (Fin n × Fin h × Fin h)

/-- The root `(c_j, p_j)` of the `j`th shear of the chart for `(a, z)`. -/
def chartRoot (a z : Equiv.Perm (Fin n)) (j : Fin (paramCount a z)) : Fin n × Fin n :=
  (chartPairs a z)[j.val]'(by rw [length_chartPairs]; exact j.isLt)

/-- **The relative diagonal action on a chart**: `Λ_{c_j} Ξ_j Λ_{p_j}⁻¹` at the root
`(p_j, c_j)` of the `j`th shear, and `Ξ_j` past the parameters. -/
noncomputable def diagRelBlk (a z : Equiv.Perm (Fin n)) (h : ℕ) (j : ℕ) :
    Matrix (Fin h) (Fin h) (MvPowerSeries (diagVars a z h) K) :=
  if hj : j < paramCount a z then
    multBlk n h (chartRoot a z ⟨j, hj⟩).1 * chartBlk _ h j *
      Ring.inverse (multBlk n h (chartRoot a z ⟨j, hj⟩).2)
  else chartBlk _ h j

/-- **The coordinates of the relative diagonal action**: `(Λ_{c_j} Ξ_j Λ_{p_j}⁻¹ - I_h)_{il}`. -/
noncomputable def diagRel (a z : Equiv.Perm (Fin n)) (h : ℕ)
    (p : Fin (paramCount a z) × Fin h × Fin h) : MvPowerSeries (diagVars a z h) K :=
  (diagRelBlk (K := K) a z h p.1 - 1 : Matrix (Fin h) (Fin h) _) p.2.1 p.2.2

/-- The relative multipliers are units. -/
theorem isUnit_multBlk (r : Fin n) : IsUnit (multBlk (K := K) (σ := σ) n h r) :=
  isUnit_blk_of_map_const (by rw [multBlk_const]; exact isUnit_one)

/-- **The parameters conjugated by a block diagonal** `L` (inverse blocks `L'`):
`L_{c_j} q_j L'_{p_j}` at the root `(p_j, c_j)` of the `j`th shear of the chart for `(a, z)`. -/
def conjChart {Q : Type*} [Mul Q] (a z : Equiv.Perm (Fin n)) (L L' : Fin n → Q) (q : ℕ → Q)
    (j : ℕ) : Q :=
  if hj : j < paramCount a z then
    L (chartRoot a z ⟨j, hj⟩).1 * q j * L' (chartRoot a z ⟨j, hj⟩).2 else q j

/-- **The diagonal action on a chart**:
`diag(L) X(q) P_z = X(L_c q L_p⁻¹) P_z diag(L ∘ z)`. -/
theorem diagonal_mul_chartMatrix {Q : Type*} [Ring Q] {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (L L' : Fin n → Q)
    (hL : ∀ k, L' k * L k = 1) (q : ℕ → Q) :
    diagonal L * chartMatrix a z q =
      chartMatrix a z (conjChart a z L L' q) * diagonal fun c => L (z c) := by
  rw [chartMatrix_eq hz, chartMatrix_eq hz, ← Matrix.mul_assoc, diagonal_mul_shearX hz L L' hL,
    Matrix.mul_assoc, diagonal_mul_permBlock, ← Matrix.mul_assoc]
  congr 2
  refine shearX_congr a z fun j hj => ?_
  rw [conjParams_eq]
  have hj' : j < (shearPairs 1 (insertionWord a) (scanChoices a z)).length := by
    rw [← chartPairs, length_chartPairs]; exact hj
  rw [dite_eq_left hj', conjChart, dite_eq_left hj]
  rfl

/-- The relative diagonal action is the conjugated relative chart parameter. -/
theorem conjChart_chartBlk (a z : Equiv.Perm (Fin n)) (q : ℕ → K) (j : ℕ) :
    conjChart a z (fun r => multBlk (K := K) n h r) (fun r => Ring.inverse (multBlk n h r))
      (fun j => (C (q j) : MvPowerSeries (diagVars a z h) K) • chartBlk (K := K) _ h j) j =
      (C (q j) : MvPowerSeries (diagVars a z h) K) • diagRelBlk (K := K) a z h j := by
  rw [conjChart, diagRelBlk]
  split_ifs
  · rw [Matrix.mul_smul, Matrix.smul_mul]
  · rfl

end Counting
