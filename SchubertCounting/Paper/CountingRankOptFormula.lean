module

public import SchubertCounting.Paper.CountingRankOptEnlarge
public import SchubertCounting.Paper.CountingRankStatements

/-!
# The optimum formula from the maximum normalized rank

By the maximum normalized rank, the reduced matrices have an invertible substitution at some size
`h ≤ s + 1`. At this substitution the integral matrix in the lattice bases has invertible
reduction, giving equality in the volume bound `h (vol R - vol V) ≤ orddet H(Y)`. This proves the
min formula. For any maximizing pair and any minimizing substitution, equality says that the
integral matrix in the lattice bases has determinant order zero. All its diagonal orders are
nonnegative, so they must all vanish. Its inverse is integral, proving the isomorphism.

* `redMat_conjPencil`: the reduction of the conjugated pencil is `M(Y)` for the reductions
  `Ā_f` (`secondMat`);
* `isUnit_of_rightRank_eq`: a square of full rank is invertible;
* `optimumFormula_of_secondRank`: **the maximum normalized rank implies the optimum formula**
  (`OptimumFormula`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

/-- A square over a division ring of full right rank is invertible. -/
theorem isUnit_of_rightRank_eq {E : Type*} [DivisionRing E] {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n E} (h : rightRank M = Fintype.card n) : IsUnit M := by
  have h2 := rightRank_add_rightNullity M
  have h0 : rightKer M = ⊥ := Submodule.finrank_eq_zero.mp (by
    change rightNullity M = 0
    omega)
  refine (isUnit_iff_mulVec_eq_zero M).mpr fun v hv => ?_
  have : v ∈ rightKer M := mem_rightKer.mpr hv
  rw [h0] at this
  exact (Submodule.mem_bot _).mp this

/-- The defect of the zero subspace is `0`. -/
theorem defect_bot {E : Type*} [DivisionRing E] {F : Type*} {n : ℕ}
    (C : F → Matrix (Fin n) (Fin n) E) : defect C ⊥ = 0 := by
  have : imgSum C ⊥ = ⊥ := le_bot_iff.mp (iSup_le fun i => by
    rintro _ ⟨x, hx, rfl⟩
    rw [(Submodule.mem_bot _).mp (SetLike.mem_coe.mp hx), map_zero]
    exact Submodule.zero_mem _)
  simp [defect, this]

namespace OptData

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)
  {K : Type} [Field K] [Algebra k K] {h : ℕ}

/-- **The reduction of the conjugated pencil** is `M(Y) = ∑_f Ā_f ⊗ Y_f` for the reductions
`Ā_f = red(G_R⁻¹ A_f G_V)`. -/
theorem redMat_conjPencil {V R : Set (Fin s → Laur (SkewD k r))} (hVR : P.IsFeasible V R)
    {GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))} (hV : latOf GV = V)
    (hR : latOf GR = R) (hRi : GRi * GR = 1) (Y : F → Matrix (Fin h) (Fin h) K) :
    redMat (kronId (GRi.map (extendL K r)) * P.secondPencil K Y *
      kronId (GV.map (extendL K r))) =
      secondMat K (fun f => redMat (GRi * P.rawMat k f * GV)) Y := by
  refine Matrix.ext fun p q => ?_
  have hint := isIntMat_conj_of_feasible P hVR hV hR hRi
  simp only [redMat, Matrix.map_apply]
  rw [conjPencil_apply, redL_sum, secondMat]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [rawMat_extend, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]
  have := redL_mul (isIntL_mapL (φ := extendD K r) (hint f p.1 q.1))
    (isIntL_constL (r := r) (Y f p.2 q.2))
  exact this.trans (by rw [redL_constL]; rfl)

/-- **The optimum formula, from the maximum normalized rank.** -/
theorem optimumAt_of_secondRank (hS : SecondRank) [Fintype k] (hP : P.HasFull) :
    ∃ d, P.OptimumAt d := by
  obtain ⟨d, hmax⟩ := P.exists_isMaxValue hP
  obtain ⟨V, R, hd⟩ := hmax.2
  obtain ⟨hf, vV, vR, hVv, hRv, hdiff⟩ := id hd
  obtain ⟨GV, hGV, hV, -⟩ := id hVv
  obtain ⟨GR, hGR, hR, -⟩ := id hRv
  obtain ⟨GRi, hRi⟩ := hGR.exists_left_inv
  let C := fun f => redMat (GRi * P.rawMat k f * GV)
  obtain ⟨t, L0, hb, ⟨h, K, iK, iA, iF, Y, hh, hhs, hrank⟩, ht, hmaxL, -⟩ := hS k r s F C
  have h0 : defect C L0 ≤ 0 := P.defect_nonpos hmax hd hV hR hRi L0
  have h1 := hmaxL ⊥
  rw [defect_bot] at h1
  have hts : t = s := by omega
  subst hts
  -- the conjugated pencil at the attained substitution is a unit over `𝒪`
  have hX := isIntMat_conjPencil P hf hV hR hRi Y
  have hXu : IsIntUnit (kronId (GRi.map (extendL K r)) * P.secondPencil K Y *
      kronId (GV.map (extendL K r))) := by
    refine isIntUnit_of_isUnit_redMat hX ?_
    rw [redMat_conjPencil P hf hV hR hRi Y]
    refine isUnit_of_rightRank_eq ?_
    rw [hrank, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hKR : IsUnit (kronId (GRi.map (extendL K r)) :
      Matrix (Fin t × Fin h) (Fin t × Fin h) (Laur (SkewD K r))) :=
    ((hRv.isOrdDet_of_latOf hR).inv hRi).mapL.kronId.isUnit
  have hKV : IsUnit (kronId (GV.map (extendL K r)) :
      Matrix (Fin t × Fin h) (Fin t × Fin h) (Laur (SkewD K r))) :=
    (hVv.isOrdDet_of_latOf hV).mapL.kronId.isUnit
  obtain ⟨e, he⟩ := exists_isOrdDet (isUnit_of_mul_mul hKR hKV hXu.isUnit)
  have he' := isOrdDet_unique (isOrdDet_conjPencil P hVv hRv hV hR hRi Y he) hXu.isOrdDet
  have heq : e = h * d := by rw [← hdiff]; linarith
  rw [heq] at he
  have hlow : ∀ (h' : ℕ) (K' : Type) [Field K'] [Algebra k K'] [FiniteDimensional k K']
      (Y' : F → Matrix (Fin h') (Fin h') K') (e' : ℤ), 0 < h' →
      IsOrdDet (P.secondPencil K' Y') e' → (h' : ℤ) * d ≤ e' := by
    intro h' K' _ _ _ Y' e' _ he'
    have := volume_bound P hf hVv hRv Y' he'
    rwa [hdiff] at this
  refine ⟨d, hmax, ⟨hlow, h, K, iK, iA, iF, Y, hh, he⟩, ⟨h, K, iK, iA, iF, Y, hh, hhs, he⟩, ?_,
    P.exists_maximizing_sigma hd⟩
  intro V' R' GV' GR' GRi' hd' hV' hR' _ hRi' _ h' K' _ _ _ Y' _ hY'
  obtain ⟨hf', vV', vR', hVv', hRv', hdiff'⟩ := hd'
  have := isOrdDet_conjPencil P hVv' hRv' hV' hR' hRi' Y' hY'
  rw [hdiff', sub_self] at this
  exact (isOrdDet_zero_iff (isIntMat_conjPencil P hf' hV' hR' hRi' Y')).mp this

end OptData

/-- **The maximum normalized rank implies the optimum formula.** -/
theorem optimumFormula_of_secondRank (hS : SecondRank) : OptimumFormula :=
  fun _ _ _ _ _ _ _ P hP => P.optimumAt_of_secondRank hS hP

end Counting
