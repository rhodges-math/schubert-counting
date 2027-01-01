module

public import SchubertCounting.Paper.CountingGenericCountSolutions
public import SchubertCounting.Paper.CountingFormulaBruhat

/-!
# The general point count (Proposition 2.6)

Proposition 2.6: for three general reference flags the Schubert varieties of `σ_u, σ_v, σ_{w₀w}`
meet in `c^w_{u,v}` points, all in the open cells, and after normalizing the reference flags to
`E•, g E•, P_{w₀} E•` these points are the solutions of (2.7).
* `complexGeneralCount`: over `ℂ`, `c^w_{u,v}` (the copied `schubertCoefficient`) counts the
  solutions of (2.7) at every lower target whose lower entries are algebraically independent
  over a countable field `k₀`. The exceptional polynomial of the library is normalized by
  `exists_countable_generic`; its regular points lie in the open cells and correspond to the
  solutions (`isPairSolution_of_cell`, `mem_intersection_of_solution`).
-/

@[expose] public section

namespace Counting

open Matrix FlagVarieties SchubertIntersections BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- Representatives of upper orbits are invertible. -/
theorem InUpperOrbit.isUnit_det {a : Equiv.Perm (Fin n)} {F : Matrix (Fin n) (Fin n) ℂ}
    (hF : InUpperOrbit a F) : IsUnit F.det := by
  obtain ⟨c₁, c₂, hc₁, hc₂, rfl⟩ := hF
  have hP : IsUnit (permBlock a : Matrix (Fin n) (Fin n) ℂ).det :=
    isUnit_det_of_left_inverse (B := permBlock a⁻¹) (by rw [permBlock_mul, inv_mul_cancel,
      permBlock_one])
  rw [det_mul, det_mul]
  exact (hc₁.isUnit_det.mul hP).mul hc₂.isUnit_det

/-- **The general point count over `ℂ`** (Proposition 2.6): `c^w_{u,v}` counts the solutions of
(2.7) at every lower target whose lower entries are algebraically independent over a countable
field. -/
theorem complexGeneralCount (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v) :
    ComplexGeneralCount (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)
      (schubertCoefficient u v w) := by
  have hb' : Schubert.FinPermutation.length w =
      Schubert.FinPermutation.length u + Schubert.FinPermutation.length v := by
    rw [← coxeterLength_eq_finLength, ← coxeterLength_eq_finLength,
      ← coxeterLength_eq_finLength]
    exact hbal
  obtain ⟨p, hp, hspec⟩ := genericIntersectionCount_spec (u.trans Fin.revPerm)
    (v.trans Fin.revPerm) w (Schubert.FinPermutation.balanced_schubertCell_lengths u v w hb')
  obtain ⟨k, b₁, b₂, hk, hb₁, hb₂, k₀, hk₀, hgen⟩ := exists_countable_generic hp
  refine ⟨k₀, hk₀, fun T hT hind => ?_⟩
  rw [schubertCoefficient_of_balanced u v w hb']
  have hTd : ∀ j, T j j ≠ 0 := fun j => hind.ne_zero ⟨(j, j), le_rfl⟩
  obtain ⟨Ti, hTi, hTid, hTT, hTT'⟩ := exists_lower_inv_of_diag hT hTd
  obtain ⟨kinv, hki, hkk, hkk'⟩ := hk.inUpperBorel.exists_inv
  have hgd : IsUnit (k * T * b₁).det := by
    rw [det_mul, det_mul]
    exact (hk.inUpperBorel.isUnit_det.mul (isUnit_det_of_left_inverse hTT)).mul
      hb₁.isUnit_det
  have hhd : IsUnit (k * permBlock Fin.revPerm * b₂ : Matrix (Fin n) (Fin n) ℂ).det := by
    rw [det_mul, det_mul]
    exact (hk.inUpperBorel.isUnit_det.mul (isUnit_det_of_left_inverse
      permBlock_rev_mul_self)).mul hb₂.isUnit_det
  set G := Matrix.GeneralLinearGroup.mk'' _ hgd
  set H := Matrix.GeneralLinearGroup.mk'' _ hhd
  obtain ⟨hfin, hcard, hcells⟩ := hspec (G, H) (hgen T hT hind)
  set S := schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w (G, H)
  have : Finite S := hfin.to_subtype
  set e : S ≃ Fin _ := Finite.equivFinOfCardEq hcard
  have hdata := fun s : S => exists_cell_data s.2 (hcells s)
  choose x y ζ B₁ B₂ hB₁ hB₂ hPx hGx hHx using hdata
  refine ⟨fun i => (kinv * cellMatrix _ (x (e.symm i)),
    Ti * (kinv * cellMatrix _ (x (e.symm i)))), fun i => ?_, fun i j hij => ?_,
    fun F Gm hs => ?_⟩
  · exact isPairSolution_of_cell rfl hki hkk hTi hTid hTT hTT' hb₁ hb₂ (hB₁ _) (hB₂ _)
      (hGx _) (hHx _)
  · obtain ⟨⟨β, hβ, hβe⟩, -⟩ := hij
    apply e.symm.injective
    apply Subtype.ext
    rw [hPx, hPx]
    have hM : cellMatrix _ (x (e.symm j)) = cellMatrix _ (x (e.symm i)) * β := by
      have h1 := congrArg (k * ·) hβe
      simp only [← Matrix.mul_assoc, hkk', Matrix.one_mul] at h1
      exact h1
    have hi := cellMatrix_isUnit_det (u.trans Fin.revPerm) (x (e.symm i))
    have hiβ : IsUnit (cellMatrix _ (x (e.symm i)) * β).det := by
      rw [det_mul]; exact hi.mul hβ.isUnit_det
    exact ((matrixFlag_mul_of_upper _ β hi hiβ hβ.isUnit_det
      (by intro r c h; exact hβ.1 r c h)).symm.trans (matrixFlag_congr' hM.symm))
  · have hkF : IsUnit (k * F).det := by
      rw [det_mul]; exact hk.inUpperBorel.isUnit_det.mul hs.1.1.isUnit_det
    set s : S := ⟨matrixFlag (k * F) hkF,
      mem_intersection_of_solution rfl hk hkk hTT hb₁ hb₂ rfl rfl hs hkF⟩
    refine ⟨e s, ?_⟩
    simp only [Equiv.symm_apply_apply]
    set Ms := cellMatrix (u.trans Fin.revPerm) (x s)
    have hMs := cellMatrix_isUnit_det (u.trans Fin.revPerm) (x s)
    have hP : matrixFlag Ms hMs = matrixFlag (k * F) hkF := (hPx s).symm
    have hup := (matrixFlag_eq_iff Ms (k * F) hMs hkF).1 hP
    set β := Ms⁻¹ * (k * F)
    have hβ : InUpperBorel β := inUpperBorel_of_isUpperTriangular hup
      (by rw [det_mul]; exact (isUnit_nonsing_inv_det _ hMs).mul hkF)
    have hFβ : F = kinv * Ms * β := by
      simp only [β, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Ms, mul_nonsing_inv _ hMs, Matrix.one_mul, ← Matrix.mul_assoc,
        hkk, Matrix.one_mul]
    obtain ⟨b, hb, hFG⟩ := hs.2.2
    obtain ⟨bi, hbi, -, hbbi⟩ := hb.exists_inv
    have hGm : Gm = Ti * (kinv * Ms) * (β * bi) := by
      calc Gm = Ti * (T * Gm * b) * bi := by
            simp only [Matrix.mul_assoc, hbbi, Matrix.mul_one]
            rw [← Matrix.mul_assoc Ti T, hTT, Matrix.one_mul]
        _ = _ := by rw [← hFG, hFβ]; simp only [Matrix.mul_assoc]
    exact ⟨⟨β, hβ, hFβ⟩, ⟨β * bi, hβ.mul hbi, hGm⟩⟩

end Counting
