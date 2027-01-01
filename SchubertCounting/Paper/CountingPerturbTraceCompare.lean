module

public import SchubertCounting.Paper.CountingPerturbCompareInt
public import SchubertCounting.Paper.CountingPerturbUpdatePert
public import SchubertCounting.Paper.CountingPerturbThirdFlagFrac
public import SchubertCounting.Paper.CountingPerturbCriticalScale

/-! # Comparison of representatives

Represent the third flag by its product of shears `Z(ζ(λb)) P_v`, with the permutation matrix
repeated in blocks. Take any of its prefix determinants nonzero at the center and compute it by
the square of update equations. The scalar square has a unique least matching by independence of
the third chart values. Each varying entry is its scalar center times a relative block `B_i` from
this chart. Hence the block matching rule and `det B̄_i = 1` show that the prefix determinant
divided by its value at zero reduces to one. The product representative and `𝓗(λb)` differ by
right multiplication by a block upper triangular matrix. Thus for each `ℓ` the normalized
determinants of the two representatives differ by a common factor independent of `I`.

* `prefSys`, `prefixSquare_chart`: the prefix submatrix of `Z(ζ) P_v` on the rows `I` is the
  pivot minor of the update square of the chart.
* `prefix_unit_of_common`: the common factor, determined on a row set where the prefix
  determinant of `𝓗` is constant.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

section Ring

variable {R : Type*} [CommRing R] {n h : ℕ}

end Ring

section Chart

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- **The update system of a prefix of a chart** `X(q) P_z`: the shears of the chart, the inputs
in the rows `z(0), …, z(ℓ - 1)` and the pivot rows `I`. -/
def prefSys (a z : Equiv.Perm (Fin n)) {ℓ : ℕ} (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n) :
    UpdSystem n (chartPairs a z).length ℓ 0 :=
  UpdSystem.ofPairs (chartPairs a z) (shearPairs_ne _ _ _) (fun j => z (Fin.castLE hℓ j))
    (z.injective.comp (Fin.castLE_injective hℓ)) I Fin.elim0

/-- **The prefix submatrix of a chart is the pivot minor of its update square.** -/
theorem prefixSquare_chart {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) {ℓ : ℕ} (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n)
    (q : ℕ → Q) :
    prefixSquare (chartMatrix a z q) ℓ hℓ I = (prefSys a z hℓ I).pivMinor (revPar q) := by
  have e : (prefSys a z hℓ I).prodTo (revPar q) (chartPairs a z).length = shearX a z q :=
    (UpdSystem.prodTo_ofPairs (chartPairs a z) (shearPairs_ne _ _ _) _
      (z.injective.comp (Fin.castLE_injective hℓ)) _ _ q).trans
        (shearX_eq_shearProd a z q).symm
  ext i j
  rw [prefixSquare, submatrix_apply, UpdSystem.pivMinor, UpdSystem.state, e, chartMatrix_eq hz,
    mul_permBlock_apply, Matrix.mul_apply, Finset.sum_eq_single (z (Fin.castLE hℓ j))]
  · simp [UpdSystem.placeMat, prefSys, UpdSystem.ofPairs]
  · intro y _ hy
    simp [UpdSystem.placeMat, prefSys, UpdSystem.ofPairs, Ne.symm hy]
  · simp

end Chart

section Valued

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

/-- A series reducing to one is integral. -/
theorem mem_of_isPosSeries_sub_one {f : MvPowerSeries σ K} (hf : IsPosSeries v (f - 1)) :
    f ∈ intSeries v σ := by
  have e : f = (f - 1) + 1 := by ring
  rw [e]
  exact Subring.add_mem _ hf.mem (one_mem _)

end Valued

end Counting
