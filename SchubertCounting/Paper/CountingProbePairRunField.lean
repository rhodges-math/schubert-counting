module

public import SchubertCounting.Paper.CountingProbePairBlocksOrders

/-!
# The hypotheses of §7.3 over a finite field (proof of Theorem 6.12)

For the second list the algebra `𝔅` of §7.3 is the finite field `K` itself, with `𝔅_F = F`,
`𝔅_{F^{(d_z)}} = F^{(d_z)}` and `ρ` the Frobenius of `F^{(d_z)}` over `F`. All hypotheses of
`UniSquareData.full_square_test` then hold, so the tuple of Construction 7.36 satisfies
`SquareFit` over `K` at every positive size divisible by `h_*`.

* `center_finiteDimensional_field`: a field is finite-dimensional over its center.
* `squareFit_field`: the hypotheses of §7.3 over `K` at the tuple of Construction 7.36.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix Module SkewFields Preserve

/-- **A field is finite-dimensional over its center.** -/
theorem center_finiteDimensional_field (E : Type*) [Field E] :
    FiniteDimensional (Subring.center E) E := by
  refine ⟨⟨{1}, eq_top_iff.mpr fun e _ => ?_⟩⟩
  have he : e = (⟨e, Subring.mem_center_iff.mpr fun y => mul_comm y e⟩ :
      Subring.center E) • (1 : E) := by
    rw [Subring.smul_def, smul_eq_mul, mul_one]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] [IsScalarTower K F M] {s l : ℕ}

/-- **The hypotheses of §7.3 over a finite field**: with `𝔅 = K`, `𝔅_F = F`,
`𝔅_{F^{(d_z)}} = F^{(d_z)}` and `ρ` the Frobenius over `F`, the tuple `T` of Construction 7.36
satisfies `SquareFit` over `K` at every positive size `h` divisible by `h_*`. -/
theorem squareFit_field (U : UniSquareData K F L M s l) (hs : 0 < s) {h : ℕ} (hh : 0 < h)
    (hdiv : U.size ∣ h) : SquareFit K U.tuple s h := by
  have _ := center_finiteDimensional_field K
  have _ := center_finiteDimensional_field F
  refine squareFit_uni (E := K) (E₀ := F) (E₂ := M) U hs (algebraMap K F) ?_ (algebraMap F M)
    (fun _ => rfl) (fun x => ?_) ?_ (UniSquareData.frob F M).toRingHom (fun _ => rfl)
    U.frob_iterate_orbit (fun x => (UniSquareData.frob F M).commutes x) hh hdiv
  · have _ : Module.Finite K F := Module.Finite.of_finite
    let b := Module.finBasis K F
    refine ⟨_, b, fun j x => mul_comm _ _, ?_⟩
    have hc : (fun c : Fin (finrank K F) → K => ∑ j, algebraMap K F (c j) * b j) =
        b.equivFun.symm := by
      funext c
      simp only [Basis.equivFun_symm_apply, Algebra.smul_def]
    rw [hc]
    exact b.equivFun.symm.bijective
  · rw [Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← IsScalarTower.algebraMap_apply]
  · have hc : (fun v : Fin U.d → K => ∑ j, algebraMap M M (U.basis j) *
        algebraMap F M (algebraMap K F (v j))) = U.basis.equivFun.symm := by
      funext v
      simp only [Basis.equivFun_symm_apply, Algebra.smul_def, Algebra.algebraMap_self,
        RingHom.id_apply, ← IsScalarTower.algebraMap_apply, mul_comm]
    rw [hc]
    exact U.basis.equivFun.symm.bijective

end Counting.ProbePair
