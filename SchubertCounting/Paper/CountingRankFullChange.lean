module

public import SchubertCounting.Paper.CountingRankFullSpec
public import SchubertCounting.Paper.CountingRankOptFormula
public import SchubertCounting.Paper.CountingRankSecondMain

/-!
# The change of the optimum, from evaluation at generic matrices

Choose minimizing substitutions at the two cost lists. Repeating each by direct sums gives
minimizing substitutions at a common multiple of their sizes. At that size generic second matrices
attain both minima, by the specialization assertions and the optimum formula. Apply the second
weight bound and divide by the common size. The initial columns have no effect on either optimum.

* `exists_minSubst`: a maximum `d` of `vol R - vol V` over the lattice pairs with `A_f V ⊆ R` is
  `orddet H(Y) / h` at some substitution (the attainment part of the optimum formula, whose proof
  does not use the assumption of a full substitution);
* `isOrdDet_repSubst`: repeating a substitution `h'` times multiplies the order by `h'`;
* `isOrdDet_generic_eq`: at a size where a minimizing substitution exists, generic second
  matrices are invertible with order `h d`;
* `changeOptimum_of_finiteValues`: **the change of the optimum** (`ChangeOptimum`), with the
  maximum normalized rank from `secondRank_holds`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

namespace OptData

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)

/-- **Attainment in the min formula.** If `d` is the maximum of `vol R - vol V`, some substitution
of positive size `h` over a finite extension has `orddet H(Y) = h d` (the optimum formula, from
the maximum normalized rank). -/
theorem exists_minSubst [Fintype k] {d : ℤ} (hmax : P.IsMaxValue d) :
    ∃ (h : ℕ) (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
      (Y : F → Matrix (Fin h) (Fin h) K), 0 < h ∧ IsOrdDet (P.secondPencil K Y) (h * d) := by
  obtain ⟨V, R, hd⟩ := hmax.2
  obtain ⟨hf, vV, vR, hVv, hRv, hdiff⟩ := id hd
  obtain ⟨GV, hGV, hV, -⟩ := id hVv
  obtain ⟨GR, hGR, hR, -⟩ := id hRv
  obtain ⟨GRi, hRi⟩ := hGR.exists_left_inv
  let C := fun f => redMat (GRi * P.rawMat k f * GV)
  obtain ⟨t, L0, hb, ⟨h, K, iK, iA, iF, Y, hh, hhs, hrank⟩, ht, hmaxL, -⟩ :=
    secondRank_holds k r s F C
  have h0 : defect C L0 ≤ 0 := P.defect_nonpos hmax hd hV hR hRi L0
  have h1 := hmaxL ⊥
  rw [defect_bot] at h1
  have hts : t = s := by omega
  subst hts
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
  exact ⟨h, K, iK, iA, iF, Y, hh, he⟩

variable {K : Type} [Field K] [Algebra k K] {h : ℕ}

/-- The substitution `Y_f ⊗ I_{h'}` of size `h h'`. -/
def repSubst (Y : F → Matrix (Fin h) (Fin h) K) (h' : ℕ) :
    F → Matrix (Fin (h * h')) (Fin (h * h')) K :=
  fun f => (kronId (Y f) : Matrix (Fin h × Fin h') (Fin h × Fin h') K).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

/-- The reindexing `Fin s × Fin (h h') ≃ (Fin (s h)) × Fin h'`. -/
def repEquiv (s h h' : ℕ) : Fin s × Fin (h * h') ≃ Fin (s * h) × Fin h' :=
  ((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl _)))

/-- `H(Y ⊗ I_{h'})` is `H(Y) ⊗ I_{h'}` up to reindexing. -/
theorem secondPencil_repSubst (Y : F → Matrix (Fin h) (Fin h) K) (h' : ℕ) :
    P.secondPencil K (repSubst Y h') =
      (kronId ((P.secondPencil K Y).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) :
        Matrix (Fin (s * h) × Fin h') (Fin (s * h) × Fin h') _).submatrix
          (repEquiv s h h') (repEquiv s h h') := by
  refine Matrix.ext fun p q => ?_
  simp only [secondPencil, repSubst, kronId, Matrix.submatrix_apply, repEquiv, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_symm_apply,
    Equiv.symm_apply_apply]
  split_ifs <;> simp

/-- **Repetition.** `orddet H(Y ⊗ I_{h'}) = h' · orddet H(Y)`. -/
theorem isOrdDet_repSubst {Y : F → Matrix (Fin h) (Fin h) K} {e : ℤ}
    (he : IsOrdDet (P.secondPencil K Y) e) (h' : ℕ) :
    IsOrdDet (P.secondPencil K (repSubst Y h')) (h' * e) := by
  rw [secondPencil_repSubst]
  exact ((he.submatrix finProdFinEquiv.symm).kronId).submatrix (repEquiv s h h')

/-- **Generic attainment.** If `d` is the maximum of `vol R - vol V` and some substitution of size
`h` over a finite extension has order `h d`, then at size `h` generic second matrices are
invertible with order `h d`. -/
theorem isOrdDet_generic_eq (hFV : FiniteValues) [Fintype k] {d : ℤ} (hmax : P.IsMaxValue d)
    [FiniteDimensional k K] (Y : F → Matrix (Fin h) (Fin h) K)
    (he : IsOrdDet (P.secondPencil K Y) (h * d)) :
    IsOrdDet (P.secondPencil (GenSecond k F h) (rankGenSecond k h)) (h * d) := by
  obtain ⟨hu, hle⟩ := CostChange.generic_le_special hFV P Y he
  obtain ⟨e₀, he₀⟩ := exists_isOrdDet hu
  obtain ⟨V, R, hf, vV, vR, hVv, hRv, hdiff⟩ := hmax.2
  have hge := volume_bound P hf hVv hRv _ he₀
  rw [hdiff] at hge
  rwa [le_antisymm (hle e₀ he₀) hge] at he₀

end OptData

/-- **The change of the optimum**, from evaluation at generic matrices (the maximum normalized
rank is `secondRank_holds`). -/
theorem changeOptimum_of_finiteValues (hFV : FiniteValues) : ChangeOptimum := by
  intro k _ _ r s F _ P P' m D d d' hm hB ha hb _ hD hmax hmax'
  obtain ⟨h₁, K₁, _, _, _, Y₁, hh₁, he₁⟩ := P.exists_minSubst hmax
  obtain ⟨h₂, K₂, _, _, _, Y₂, hh₂, he₂⟩ := P'.exists_minSubst hmax'
  have hr₁ := P.isOrdDet_repSubst he₁ h₂
  have hr₂ := P'.isOrdDet_repSubst he₂ h₁
  rw [show (h₂ : ℤ) * (h₁ * d) = ((h₁ * h₂ : ℕ) : ℤ) * d by push_cast; ring] at hr₁
  rw [show (h₁ : ℤ) * (h₂ * d') = ((h₂ * h₁ : ℕ) : ℤ) * d' by push_cast; ring] at hr₂
  have g₁ := P.isOrdDet_generic_eq hFV hmax _ hr₁
  have g₂ := P'.isOrdDet_generic_eq hFV hmax' _ hr₂
  rw [Nat.mul_comm h₂ h₁] at g₂
  have hW := (CostChange.changeWeight_of_finiteValues hFV).2 k r s F P P' m D (h₁ * h₂) hm hB ha
    hb hD g₁.isUnit
  have hbd := hW.2 _ _ g₁ g₂
  have hH : (0 : ℤ) < (h₁ * h₂ : ℕ) := by positivity
  rw [show ((h₁ * h₂ : ℕ) : ℤ) * d' - m * (((h₁ * h₂ : ℕ) : ℤ) * d) =
    ((h₁ * h₂ : ℕ) : ℤ) * (d' - m * d) by ring, abs_mul, abs_of_pos hH,
    show (s : ℤ) * ((h₁ * h₂ : ℕ) : ℤ) * (D + 1) = ((h₁ * h₂ : ℕ) : ℤ) * (s * (D + 1)) by ring]
    at hbd
  exact le_of_mul_le_mul_left hbd hH

end Counting
