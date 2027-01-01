module

public import SchubertCounting.Paper.CountingIndependenceForm
public import SchubertCounting.Paper.CountingFormsTrace

/-!
# Lists at blocks of size `1`

* `paramIdx`: the position in the list `Q` of the parameter `q_i` of `q = (x, y)` (§2.5); the
  block of `Q` there is `q_i` (`outBlocks_paramIdx`).
* `lpair_fin_one`, `lpair_sum_smul`: the pairing of lists of `1 × 1` blocks.
* `kForm_unitRows`: at blocks of size `1` every conjugation in the rows `Γ` of the diagonal action
  is trivial, so `𝒦` has constant entries: on lists of constants it is `𝒦` of the rows with
  parameters `1` over `ℂ` (the central scalars cancel from the conjugations).
* `val_pos_of_sum_euler`: a rational combination of Euler quotients `(∂_s f) / f` whose residue
  `∑ c_i (ν f_i)_s` vanishes has positive value.
-/

@[expose] public section

namespace Counting

open SeriesFields SeriesFields.IterPuiseux Matrix

section Lists

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- The pairing of lists of `1 × 1` blocks. -/
theorem lpair_fin_one (f g : ι → Matrix (Fin 1) (Fin 1) R) :
    lpair f g = ∑ i, f i 0 0 * g i 0 0 := by
  simp only [lpair, Matrix.trace_fin_one, Matrix.mul_apply, Fin.sum_univ_one]

/-- The pairing is linear in the second list. -/
theorem lpair_sum_smul {h : ℕ} {σ : Type*} [Fintype σ] (f : ι → Matrix (Fin h) (Fin h) R)
    (c : σ → R) (ξ : σ → ι → Matrix (Fin h) (Fin h) R) :
    lpair f (fun j => ∑ s, c s • ξ s j) = ∑ s, c s * lpair f (ξ s) := by
  simp only [lpair, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The entry of a unit `1 × 1` block, as a unit. -/
def unitEntry (u : (Matrix (Fin 1) (Fin 1) R)ˣ) : Rˣ where
  val := (u : Matrix (Fin 1) (Fin 1) R) 0 0
  inv := ((u⁻¹ : (Matrix (Fin 1) (Fin 1) R)ˣ) : Matrix (Fin 1) (Fin 1) R) 0 0
  val_inv := by
    have e := congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M 0 0) u.mul_inv
    simpa [Matrix.mul_apply] using e
  inv_val := by
    have e := congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M 0 0) u.inv_mul
    simpa [Matrix.mul_apply] using e

variable {S : Type*} [CommRing S] {κ : Type*}

/-- The rows `Γ` of the diagonal action with every parameter replaced by `1`, over another
ring. -/
def unitRows (rows : ι → DiagRow κ R 1) : ι → DiagRow κ S 1 :=
  fun i => ⟨(rows i).c, (rows i).p, 1, (rows i).ne⟩

variable [DecidableEq ι] [DecidableEq κ] [LinearOrder ι]

/-- **`𝒦` has constant entries at blocks of size `1`**: on the image of lists over `S`, `𝒦` is
the image of `𝒦` of the rows with parameters `1`. -/
theorem kForm_unitRows (φ : S →+* R) (rows : ι → DiagRow κ R 1)
    (g : ι → Matrix (Fin 1) (Fin 1) S) :
    kForm rows (fun i => φ.mapMatrix (g i)) =
      fun i => φ.mapMatrix (kForm (unitRows rows) g i) := by
  refine kForm_integral φ (unitRows rows) rows (fun i => rfl) (fun i => rfl)
    (fun i => unitEntry (rows i).q) (fun i => Units.ext ?_) g
  simp only [unitRows, DiagRow.map, map_one, mul_one, val_scalarUnit]
  exact blk1_ext (by simp [unitEntry])

end Lists

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The position in the list `Q` of the parameter `q_i` of `q = (x, y)`. -/
def paramIdx (i : Fin (numParams a a' z)) : Fin (outLen n a a' z) :=
  if h : i.val < paramCount a z then xIdx i.val h
  else yIdx (i.val - paramCount a z) (by have := i.isLt; unfold numParams at this; omega)

/-- Distinct parameters sit at distinct positions of the list `Q`. -/
theorem paramIdx_injective : Function.Injective (paramIdx (a := a) (a' := a') (z := z)) := by
  intro i i' hii
  have e := congrArg Fin.val hii
  have hi := i.isLt; have hi' := i'.isLt
  unfold numParams at hi hi'
  simp only [paramIdx] at e
  split_ifs at e with h1 h2 h2 <;> simp only [xIdx, yIdx] at e <;> exact Fin.ext (by omega)

/-- **The block of the list `Q` at the position of `q_i`** is `q_i`. -/
theorem outBlocks_paramIdx {K : Type*} [Field K] (p : ChartPoint K n 1 a a' z)
    {q : Fin (numParams a a' z) → K}
    (hpx : ∀ j, j < paramCount a z → p.x j = Matrix.scalar (Fin 1) (xPart (paramCount a z) q j))
    (hpy : ∀ j, j < paramCount a' z →
      p.y j = Matrix.scalar (Fin 1) (yPart (paramCount a z) q j))
    (i : Fin (numParams a a' z)) : p.outBlocks (paramIdx i) 0 0 = q i := by
  have hi := i.isLt
  unfold numParams at hi
  unfold paramIdx
  split_ifs with h
  · rw [ChartPoint.outBlocks, outList_xIdx, hpx _ h, scalar_fin_one_apply, xPart,
      dite_eq_left ⟨i.isLt, h⟩]
  · have h' : i.val - paramCount a z < paramCount a' z := by omega
    rw [ChartPoint.outBlocks, outList_yIdx, hpy _ h', scalar_fin_one_apply, yPart,
      dite_eq_left (by unfold numParams; omega)]
    exact congrArg q (Fin.ext (by simp only; omega))

/-- **A combination of Euler quotients reducing to zero**: if `∑ c_i (ν f_i)_s = 0`, then
`∑ c_i (∂_s f_i) / f_i` has positive value. -/
theorem val_pos_of_sum_euler {m : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (f : ι → IterPuiseux m) (hf : ∀ i, f i ≠ 0) (s : Fin m)
    (h : ∑ i, c i * (valVec m (f i) s : ℂ) = 0) :
    0 < val m (∑ i, algebraMap ℂ (IterPuiseux m) (c i) * (euler m s (f i) / f i)) := by
  let x : integers m := ∑ i, ⟨_, algebraMap_mem_integers m (c i)⟩ *
    ⟨_, euler_div_mem_integers m s (hf i)⟩
  have hx : (x : IterPuiseux m) =
      ∑ i, algebraMap ℂ (IterPuiseux m) (c i) * (euler m s (f i) / f i) := by
    simp only [x]
    rw [← (integers m).subtype_apply, map_sum]
    rfl
  rw [← hx]
  refine val_pos_of_residue_eq_zero x ?_
  simp only [x, map_sum, map_mul, residue_algebraMap]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h
  rw [residue_euler_div m s (hf i)]

end Counting
