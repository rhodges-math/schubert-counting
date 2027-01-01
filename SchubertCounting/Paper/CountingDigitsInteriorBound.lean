module

public import SchubertCounting.Paper.CountingDigitsFiniteRange
public import SchubertCounting.Paper.CountingRankOptFormula

/-!
# The interior criterion: unrestricted optimality from the reduced pencil

For incidences `F_f` over `𝔻((π))` (any coordinates) and a full substitution `Y_f ∈ Mat_h(K)`,
`H(Y) = ∑_f F_f ⊗ Y_f` (`matPencil`). As in the optimum formula
`d = max (vol R - vol V) = min (1/h) orddet H(Y)`:

* `volume_bound_mat`: **the volume bound**, `h (vol R₁ - vol V₁) ≤ orddet H(Y)` for every feasible
  pair;
* `exists_full_of_defect`: if no subspace has positive defect for the reductions
  `F̄_f = red(G_R⁻¹ F_f G_V)` of a feasible pair `(V, R)`, the reduced pencil admits a full
  substitution by the rank formula for the reduced pencil, and lifting it gives equality in the
  volume bound: `orddet H(Y) = h (vol R - vol V)`;
* `opt_of_defect_nonpos`: then `(V, R)` attains the unrestricted maximum.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {k : Type} [Field k] {r s : ℕ} {ι : Type} [Fintype ι] {K : Type} [Field K]
  [Algebra k K] {h : ℕ}

/-- `H(Y) = ∑_f F_f ⊗ Y_f` over `𝔻_K((π))` for incidences `F_f` over `𝔻((π))`. -/
noncomputable def matPencil (K : Type) [Field K] [Algebra k K]
    (A : ι → Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (Y : ι → Matrix (Fin h) (Fin h) K) :
    Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r)) :=
  fun p q => ∑ f, extendL K r (A f p.1 q.1) * constL K r (Y f p.2 q.2)

/-- `H(Y) = ∑_f (F_f ⊗ I_h)(I_s ⊗ Y_f)`. -/
theorem matPencil_eq (A : ι → Matrix (Fin s) (Fin s) (Laur (SkewD k r)))
    (Y : ι → Matrix (Fin h) (Fin h) K) :
    matPencil K A Y = ∑ f, kronId ((A f).map (extendL K r)) * constMat r s (Y f) := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun f _ => by rw [kronId_mul_constMat, Matrix.map_apply]

/-- The conjugated pencil `(B ⊗ I_h) H(Y) (C ⊗ I_h) = ∑_f (B F_f C) ⊗ Y_f`. -/
theorem conjMat_apply (A : ι → Matrix (Fin s) (Fin s) (Laur (SkewD k r)))
    (B C : Matrix (Fin s) (Fin s) (Laur (SkewD K r))) (Y : ι → Matrix (Fin h) (Fin h) K)
    (p q : Fin s × Fin h) :
    (kronId B * matPencil K A Y * kronId C :
      Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) p q =
      ∑ f, (B * (A f).map (extendL K r) * C) p.1 q.1 * constL K r (Y f p.2 q.2) := by
  have : (kronId B * matPencil K A Y * kronId C :
      Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) =
      ∑ f, kronId (B * (A f).map (extendL K r) * C) * constMat r s (Y f) := by
    rw [matPencil_eq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [kronId_mul, kronId_mul, Matrix.mul_assoc (kronId B), Matrix.mul_assoc (kronId _),
      constMat_mul_kronId, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [this, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun f _ => kronId_mul_constMat _ _ p q

omit [Fintype ι] in
/-- For a feasible pair with bases `G_V`, `G_R`, every `G_R⁻¹ F_f G_V` is integral. -/
theorem isIntMat_conj_feas {D : Type*} [DivisionRing D] {ι' : Type*}
    {A : ι' → Matrix (Fin s) (Fin s) (Laur D)} {V R : Set (Fin s → Laur D)}
    (hVR : IsFeasPair A V R) {GV GR GRi : Matrix (Fin s) (Fin s) (Laur D)}
    (hV : latOf GV = V) (hR : latOf GR = R) (hRi : GRi * GR = 1) (f : ι') :
    IsIntMat (GRi * A f * GV) := by
  intro i j
  have hx : GV *ᵥ Pi.single j 1 ∈ V := hV ▸ ⟨Pi.single j 1, isIntL_single_one j, rfl⟩
  obtain ⟨v, hv, he⟩ : A f *ᵥ (GV *ᵥ Pi.single j 1) ∈ latOf GR := hR ▸ hVR.2.2 f _ hx
  have : (GRi * A f * GV) i j = v i := by
    have h1 := congrArg (fun y => (GRi *ᵥ y) i) he
    simp only [Matrix.mulVec_mulVec, hRi, Matrix.one_mulVec] at h1
    rw [← h1, Matrix.mul_assoc GRi, mulVec_single_apply, mul_one]
  rw [this]
  exact hv i

variable {A : ι → Matrix (Fin s) (Fin s) (Laur (SkewD k r))}

/-- The conjugated pencil of a feasible pair is integral. -/
theorem isIntMat_conjMat {V R : Set (Fin s → Laur (SkewD k r))} (hVR : IsFeasPair A V R)
    {GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))} (hV : latOf GV = V)
    (hR : latOf GR = R) (hRi : GRi * GR = 1) (Y : ι → Matrix (Fin h) (Fin h) K) :
    IsIntMat (kronId (GRi.map (extendL K r)) * matPencil K A Y *
      kronId (GV.map (extendL K r))) := fun p q => by
  rw [conjMat_apply]
  refine isIntL_sum _ fun f _ => isIntL_mul ?_ (isIntL_constL _)
  rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]
  exact isIntL_mapL (isIntMat_conj_feas hVR hV hR hRi f _ _)

/-- The reduction of the conjugated pencil is the second matrix of the reductions
`F̄_f = red(G_R⁻¹ F_f G_V)`. -/
theorem redMat_conjMat {V R : Set (Fin s → Laur (SkewD k r))} (hVR : IsFeasPair A V R)
    {GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))} (hV : latOf GV = V)
    (hR : latOf GR = R) (hRi : GRi * GR = 1) (Y : ι → Matrix (Fin h) (Fin h) K) :
    redMat (kronId (GRi.map (extendL K r)) * matPencil K A Y * kronId (GV.map (extendL K r))) =
      secondMat K (fun f => redMat (GRi * A f * GV)) Y := by
  refine Matrix.ext fun p q => ?_
  have hint := isIntMat_conj_feas hVR hV hR hRi
  simp only [redMat, Matrix.map_apply]
  rw [conjMat_apply, redL_sum, secondMat]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]
  have := redL_mul (isIntL_mapL (φ := extendD K r) (hint f p.1 q.1))
    (isIntL_constL (r := r) (Y f p.2 q.2))
  exact this.trans (by rw [redL_constL]; rfl)

/-- The conjugated pencil has order `orddet H(Y) - h (vol R - vol V)`. -/
theorem isOrdDet_conjMat {V R : Set (Fin s → Laur (SkewD k r))} {vV vR e : ℤ}
    (hVv : HasVol V vV) (hRv : HasVol R vR) {GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))}
    (hV : latOf GV = V) (hR : latOf GR = R) (hRi : GRi * GR = 1)
    (Y : ι → Matrix (Fin h) (Fin h) K) (he : IsOrdDet (matPencil K A Y) e) :
    IsOrdDet (kronId (GRi.map (extendL K r)) * matPencil K A Y *
      kronId (GV.map (extendL K r))) (e - h * (vR - vV)) := by
  have h1 : IsOrdDet (kronId (GRi.map (extendL K r)) : Matrix (Fin s × Fin h) _ _) (h * -vR) :=
    ((hRv.isOrdDet_of_latOf hR).inv hRi).mapL.kronId
  have h2 : IsOrdDet (kronId (GV.map (extendL K r)) : Matrix (Fin s × Fin h) _ _) (h * vV) :=
    (hVv.isOrdDet_of_latOf hV).mapL.kronId
  convert (h1.mul he).mul h2 using 1
  ring

/-- **The volume bound** for any incidences: `h (vol R - vol V) ≤ orddet H(Y)`. -/
theorem volume_bound_mat {V R : Set (Fin s → Laur (SkewD k r))} {vV vR e : ℤ}
    (hVR : IsFeasPair A V R) (hVv : HasVol V vV) (hRv : HasVol R vR)
    (Y : ι → Matrix (Fin h) (Fin h) K) (he : IsOrdDet (matPencil K A Y) e) :
    h * (vR - vV) ≤ e := by
  obtain ⟨GV, -, hV, -⟩ := id hVv
  obtain ⟨GR, hGR, hR, -⟩ := id hRv
  obtain ⟨GRi, hRi⟩ := hGR.exists_left_inv
  have := (isOrdDet_conjMat hVv hRv hV hR hRi Y he).nonneg (isIntMat_conjMat hVR hV hR hRi Y)
  linarith

/-- **Lifting a full substitution of the reduced pencil.** If no subspace has positive defect for
`F̄_f = red(G_R⁻¹ F_f G_V)`, the rank formula gives a full substitution of the reduced pencil, and
`orddet H(Y) = h (vol R - vol V)` for its lift. -/
theorem exists_full_of_defect (hS : SecondRank) [Fintype k] {V R : Set (Fin s → Laur (SkewD k r))}
    {vV vR : ℤ} (hVR : IsFeasPair A V R) (hVv : HasVol V vV) (hRv : HasVol R vR)
    {GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))} (hV : latOf GV = V)
    (hR : latOf GR = R) (hRi : GRi * GR = 1)
    (hdef : ∀ L, defect (fun f => redMat (GRi * A f * GV)) L ≤ 0) :
    ∃ (h : ℕ) (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
      (Y : ι → Matrix (Fin h) (Fin h) K), 0 < h ∧ IsOrdDet (matPencil K A Y) (h * (vR - vV)) := by
  let C := fun f => redMat (GRi * A f * GV)
  obtain ⟨t, L0, -, ⟨h, K, iK, iA, iF, Y, hh, -, hrank⟩, ht, hmaxL, -⟩ := hS k r s ι C
  have h0 : defect C L0 ≤ 0 := hdef L0
  have h1 := hmaxL ⊥
  rw [defect_bot] at h1
  have hts : t = s := by omega
  subst hts
  have hX := isIntMat_conjMat hVR hV hR hRi Y
  have hXu : IsIntUnit (kronId (GRi.map (extendL K r)) * matPencil K A Y *
      kronId (GV.map (extendL K r))) := by
    refine isIntUnit_of_isUnit_redMat hX ?_
    rw [redMat_conjMat hVR hV hR hRi Y]
    refine isUnit_of_rightRank_eq ?_
    rw [hrank, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hKR : IsUnit (kronId (GRi.map (extendL K r)) :
      Matrix (Fin t × Fin h) (Fin t × Fin h) (Laur (SkewD K r))) :=
    ((hRv.isOrdDet_of_latOf hR).inv hRi).mapL.kronId.isUnit
  have hKV : IsUnit (kronId (GV.map (extendL K r)) :
      Matrix (Fin t × Fin h) (Fin t × Fin h) (Laur (SkewD K r))) :=
    (hVv.isOrdDet_of_latOf hV).mapL.kronId.isUnit
  obtain ⟨e, he⟩ := exists_isOrdDet (isUnit_of_mul_mul hKR hKV hXu.isUnit)
  have he' := isOrdDet_unique (isOrdDet_conjMat hVv hRv hV hR hRi Y he) hXu.isOrdDet
  refine ⟨h, K, iK, iA, iF, Y, hh, ?_⟩
  rwa [show e = h * (vR - vV) by linarith] at he

/-- **Unrestricted optimality.** If no subspace has positive defect for the reductions of a
feasible pair `(V, R)`, then `vol R₁ - vol V₁ ≤ vol R - vol V` for every feasible pair. -/
theorem opt_of_defect_nonpos (hS : SecondRank) [Fintype k]
    {V R : Set (Fin s → Laur (SkewD k r))} {vV vR : ℤ} (hVR : IsFeasPair A V R)
    (hVv : HasVol V vV) (hRv : HasVol R vR) {GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))}
    (hV : latOf GV = V) (hR : latOf GR = R) (hRi : GRi * GR = 1)
    (hdef : ∀ L, defect (fun f => redMat (GRi * A f * GV)) L ≤ 0)
    {V₁ R₁ : Set (Fin s → Laur (SkewD k r))} {vV₁ vR₁ : ℤ} (h₁ : IsFeasPair A V₁ R₁)
    (hV₁ : HasVol V₁ vV₁) (hR₁ : HasVol R₁ vR₁) : vR₁ - vV₁ ≤ vR - vV := by
  obtain ⟨h, K, iK, iA, iF, Y, hh, he⟩ := exists_full_of_defect hS hVR hVv hRv hV hR hRi hdef
  have := volume_bound_mat h₁ hV₁ hR₁ Y he
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  nlinarith

end Counting
