module

public import SchubertCounting.Paper.CountingPerturbUpdateMatch
public import SchubertCounting.Paper.CountingPerturbUpdateDet

/-!
# Perturbed update squares and their block-perturbed determinants

The update square of a product of shears whose parameters are scalar centers times relative
blocks, `q_t B_t` with `B_t` an `h × h` matrix of integral power series. Its flattening is the
block-perturbed square `M̃` of the scalar update square `M` (`flatBlk_square_pert`): the blocks
are `B_t` at the position of `q_t` and the identity at the constant positions. With the unique least
matchings at independent values (`isUniqueLeast_upd`, `cofUnique_upd`), the determinant of a
block-perturbed square with a unique least matching is computed as follows:
* `det_pivMinor_pert`: the prefix determinant of the perturbed product of shears, divided by
  `(det M)^h`, is integral and reduces to the product of the `det B̄` along the least matching;
* `det_pivMinor_pert_one`: if moreover every `det B̄_t` is `1`, this reduction is `1`;
* `obs_pert`: each entry of an observed block (observed rows times the inverse prefix minor)
  vanishes when the scalar inverse entry `(M⁻¹)_{o,j}` does, and otherwise becomes integral on
  division by it.
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries Equiv

namespace UpdSystem

variable {n m ℓ k : ℕ} (U : UpdSystem n m ℓ k)
variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {h : ℕ}

local notation "Blk" => Matrix (Fin h) (Fin h) (MvPowerSeries σ K)

/-- The block parameters `q_t B_t`. -/
noncomputable def pertPar (q : Fin m → K) (B : Fin m → Blk) : Fin m → Blk :=
  fun t => (C (q t) : MvPowerSeries σ K) • B t

/-- The relative block at each position: `B_t` at the position of `q_t`, the identity
elsewhere. -/
noncomputable def pertBlk (B : Fin m → Blk) (x y : UIdx m ℓ k) : Blk :=
  match U.entry x y with
  | .par t => B t
  | _ => 1

/-- **The perturbed update square is the block perturbation `M̃` of the scalar square.** -/
theorem flatBlk_square_pert (q : Fin m → K) (B : Fin m → Blk) :
    flatBlk (U.square (pertPar q B)) = blockPert (U.square q) (U.pertBlk B) := by
  ext ⟨a, x⟩ ⟨b, y⟩ : 1
  simp only [flatBlk, blockPert, square, pertBlk]
  rcases U.entry x y with _ | _ | _ | t
  · simp [UEntry.eval]
  · simp [UEntry.eval]
  · simp only [UEntry.eval, Matrix.neg_apply, Matrix.one_apply, map_neg, map_one]
    split_ifs <;> simp
  · simp [UEntry.eval, pertPar]

/-- The entries of the identity block are integral. -/
theorem one_mem_intSeries (a b : Fin h) : (1 : Blk) a b ∈ intSeries v σ := by
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- The relative blocks are integral. -/
theorem pertBlk_mem {B : Fin m → Blk} (hB : ∀ t a b, B t a b ∈ intSeries v σ)
    (x y : UIdx m ℓ k) (a b : Fin h) : U.pertBlk B x y a b ∈ intSeries v σ := by
  unfold pertBlk
  rcases U.entry x y with _ | _ | _ | t
  · exact one_mem_intSeries a b
  · exact one_mem_intSeries a b
  · exact one_mem_intSeries a b
  · exact hB t a b

/-- The relative blocks have constant term `I_h`. -/
theorem pertBlk_const {B : Fin m → Blk} (hB0 : ∀ t, (B t).map constantCoeff = 1)
    (x y : UIdx m ℓ k) : (U.pertBlk B x y).map constantCoeff = 1 := by
  simp only [pertBlk]
  rcases U.entry x y with _ | _ | _ | t
  · exact Matrix.map_one _ (map_zero _) (map_one _)
  · exact Matrix.map_one _ (map_zero _) (map_one _)
  · exact Matrix.map_one _ (map_zero _) (map_one _)
  · exact hB0 t

/-- **Block perturbation of an update square: the prefix determinant.** At independent parameter
values with `det M ≠ 0`, the prefix determinant of the perturbed product of shears divided by
`(det M)^h` is integral, with reduction the product of the `det B̄` along the least matching. -/
theorem det_pivMinor_pert {q : Fin m → K} (hw : IndepVals fun t => v (q t))
    (hdet : (U.square q).det ≠ 0) {B : Fin m → Blk} (hB : ∀ t a b, B t a b ∈ intSeries v σ) :
    ∃ σ₀ : Perm (UIdx m ℓ k), IsUniqueLeast v (U.square q) σ₀ ∧
      C (((U.square q).det ^ h)⁻¹) * (flatBlk (U.pivMinor (pertPar q B))).det ∈
        intSeries v σ ∧
      IsPosSeries v (C (((U.square q).det ^ h)⁻¹) * (flatBlk (U.pivMinor (pertPar q B))).det -
        ∏ y, (U.pertBlk B (σ₀ y) y).det) := by
  obtain ⟨σ₀, hσ₀⟩ := U.isUniqueLeast_upd hw hdet
  rw [← U.det_flat_square, U.flatBlk_square_pert]
  exact ⟨σ₀, hσ₀, det_blockPert hσ₀ (U.pertBlk_mem hB)⟩

/-- The determinant of a matrix of integral series is integral. -/
theorem det_mem_intSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι (MvPowerSeries σ K)} (hA : ∀ a b, A a b ∈ intSeries v σ) :
    A.det ∈ intSeries v σ := by
  rw [Matrix.det_apply']
  exact Subring.sum_mem _ fun π _ => Subring.mul_mem _ (intCast_mem _ _)
    (Subring.prod_mem _ fun a _ => hA _ _)

/-- **The prefix determinant reduces to `1`** when every relative block has reduced
determinant `1`. -/
theorem det_pivMinor_pert_one {q : Fin m → K} (hw : IndepVals fun t => v (q t))
    (hdet : (U.square q).det ≠ 0) {B : Fin m → Blk} (hB : ∀ t a b, B t a b ∈ intSeries v σ)
    (hB1 : ∀ t, IsPosSeries v ((B t).det - 1)) :
    IsPosSeries v
      (C (((U.square q).det ^ h)⁻¹) * (flatBlk (U.pivMinor (pertPar q B))).det - 1) := by
  obtain ⟨σ₀, -, -, hpos⟩ := U.det_pivMinor_pert hw hdet hB
  refine hpos.trans ?_
  have key : ∀ y, (U.pertBlk B (σ₀ y) y).det ∈ intSeries v σ ∧
      IsPosSeries v ((U.pertBlk B (σ₀ y) y).det - 1) := by
    intro y
    refine ⟨det_mem_intSeries (U.pertBlk_mem hB _ _), ?_⟩
    simp only [pertBlk]
    rcases U.entry (σ₀ y) y with _ | _ | _ | t
    · rw [Matrix.det_one, sub_self]; exact isPosSeries_zero
    · rw [Matrix.det_one, sub_self]; exact isPosSeries_zero
    · rw [Matrix.det_one, sub_self]; exact isPosSeries_zero
    · exact hB1 t
  refine (prod_induction _ (fun f => f ∈ intSeries v σ ∧ IsPosSeries v (f - 1)) ?_ ?_
    fun y _ => key y).2
  · rintro f g ⟨hf, hf1⟩ ⟨hg, hg1⟩
    refine ⟨Subring.mul_mem _ hf hg, ?_⟩
    have e : f * g - 1 = (f - 1) * g + (g - 1) := by ring
    rw [e]
    exact (hf1.mul_right hg).add hg1
  · exact ⟨one_mem _, by rw [sub_self]; exact isPosSeries_zero⟩

/-- **Block perturbation of an update square: the observations.** Each entry of the observed rows
times the inverse prefix minor (an observation of the prefix solve) vanishes when the scalar inverse
entry `(M⁻¹)_{o,j}` does, and otherwise becomes integral on division by it. -/
theorem obs_pert {q : Fin m → K} (hw : IndepVals fun t => v (q t))
    (hdet : (U.square q).det ≠ 0) {B : Fin m → Blk} (hB : ∀ t a b, B t a b ∈ intSeries v σ)
    (hB0 : ∀ t, (B t).map constantCoeff = 1) (a b : Fin h) (o : Fin k) (j : Fin ℓ) :
    ((U.square q)⁻¹ (.inr (.inr o)) (.inr (.inl j)) = 0 →
        (flatBlk (U.obsRows (pertPar q B)) * (flatBlk (U.pivMinor (pertPar q B)))⁻¹)
          (a, o) (b, j) = 0) ∧
      ((U.square q)⁻¹ (.inr (.inr o)) (.inr (.inl j)) ≠ 0 →
        C (((U.square q)⁻¹ (.inr (.inr o)) (.inr (.inl j)))⁻¹) *
          (flatBlk (U.obsRows (pertPar q B)) * (flatBlk (U.pivMinor (pertPar q B)))⁻¹)
            (a, o) (b, j) ∈ intSeries v σ) := by
  obtain ⟨σ₀, hσ₀⟩ := U.isUniqueLeast_upd hw hdet
  obtain ⟨w, -, hw1⟩ := exists_det_blockPert hσ₀ (U.pertBlk_mem hB) (U.pertBlk_const hB0)
  have hY : IsUnit (flatBlk (U.pivMinor (pertPar q B))).det := by
    rw [← U.det_flat_square, U.flatBlk_square_pert]
    exact IsUnit.of_mul_eq_one _ hw1
  rw [← U.inv_flat_square_obs _ hY, U.flatBlk_square_pert]
  exact inv_blockPert hσ₀ (U.pertBlk_mem hB) (U.pertBlk_const hB0) (U.cofUnique_upd hw) a b _ _

end UpdSystem

end Counting
