module

public import SchubertCounting.Paper.CountingFixedJoinSplitPolynomial
public import SchubertCounting.Paper.CountingFixedJoinSchurOrder

/-! # Fixed completeness implies ordinary generic completeness after splitting -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix MvPolynomial SkewFields

variable {D k J ι : Type*} [DivisionRing D] [Field k]
  [Fintype J] [DecidableEq J] [Fintype ι] {h : ℕ}

local notation "σ" => ι × Fin h × Fin h
local notation "L" => FractionRing (MvPolynomial σ k)
local notation "emb" => (algebraMap (MvPolynomial σ k) L)

private theorem isUnit_splitCoeffs (ρ : D →+* Matrix J J k)
    {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m D}
    (hA : IsUnit A) : IsUnit (splitCoeffs ρ A) := by
  obtain ⟨A, rfl⟩ := hA
  refine ⟨⟨splitCoeffs ρ A.val, splitCoeffs ρ (A⁻¹).val, ?_, ?_⟩, rfl⟩
  · rw [splitCoeffs, splitCoeffs, ← flatMatBlk_mul, ← Matrix.map_mul, A.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), flatMatBlk_one]
  · rw [splitCoeffs, splitCoeffs, ← flatMatBlk_mul, ← Matrix.map_mul, A.inv_mul,
      Matrix.map_one _ (map_zero _) (map_one _), flatMatBlk_one]

private def splitIndex (m : Type*) : ((m × J) × Fin h) ≃ ((m × Fin h) × J) :=
  (Equiv.prodAssoc m J (Fin h)).trans
    ((Equiv.prodCongr (Equiv.refl m) (Equiv.prodComm J (Fin h))).trans
      (Equiv.prodAssoc m (Fin h) J).symm)

private theorem splitCoeffs_divisionPencilTensor (ρ : D →+* Matrix J J k) {s : ℕ}
    (C : Option ι → Matrix (Fin s) (Fin s) D)
    (Y : Option ι → Matrix (Fin h) (Fin h) D) (Y₀ : Option ι → Matrix (Fin h) (Fin h) k)
    (hY : ∀ l a b, ρ (Y l a b) = Matrix.scalar J (Y₀ l a b)) :
    (splitCoeffs ρ (divisionPencilTensor (RingHom.id D) C Y)).submatrix
      (splitIndex (h := h) (J := J) (Fin s)) (splitIndex (h := h) (J := J) (Fin s)) =
      divisionPencilTensor (RingHom.id k) (fun i => splitCoeffs ρ (C i)) Y₀ := by
  refine Matrix.ext fun ⟨⟨i, a⟩, α⟩ ⟨⟨j, b⟩, β⟩ => ?_
  change ρ (∑ l, C l i j * Y l α β) a b = ∑ l, ρ (C l i j) a b * Y₀ l α β
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, hY, Matrix.scalar_apply, Matrix.mul_diagonal]

/-- The ordinary matrix polynomial in the active entries with split ground coefficients. -/
noncomputable def groundSplitPolynomial (ρ : D →+* Matrix J J k) {s : ℕ}
    (C : Option ι → Matrix (Fin s) (Fin s) D) :
    Matrix ((Fin s × J) × Fin h) ((Fin s × J) × Fin h) (MvPolynomial σ k) :=
  Matrix.of fun p q => (if p.2 = q.2 then MvPolynomial.C (splitCoeffs ρ (C none) p.1 q.1) else 0) +
    ∑ l, MvPolynomial.C (splitCoeffs ρ (C (some l)) p.1 q.1) * X (l, p.2, q.2)

private theorem groundSplitPolynomial_eval (ρ : D →+* Matrix J J k) {s : ℕ}
    (C : Option ι → Matrix (Fin s) (Fin s) D) (Y₀ : Option ι → Matrix (Fin h) (Fin h) k)
    (hY₀ : Y₀ none = 1) :
    (eval₂Hom (RingHom.id k) fun x : σ => Y₀ (some x.1) x.2.1 x.2.2).mapMatrix
      (groundSplitPolynomial ρ C) =
      divisionPencilTensor (RingHom.id k) (fun i => splitCoeffs ρ (C i)) Y₀ := by
  refine Matrix.ext fun p q => ?_
  simp only [groundSplitPolynomial, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    divisionPencilTensor, RingHom.id_apply, map_add, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X',
    Fintype.sum_option]
  by_cases hpq : p.2 = q.2 <;> simp [hpq, hY₀]

private theorem groundSplitPolynomial_generic (ρ : D →+* Matrix J J k) {s : ℕ}
    (C : Option ι → Matrix (Fin s) (Fin s) D) :
    (algebraMap (MvPolynomial σ k) L).mapMatrix (groundSplitPolynomial (h := h) ρ C) =
      divisionPencilTensor (RingHom.id L)
        (fun i => splitCoeffs (splitGenericExtend (h := h) (ι := ι) ρ) (C i))
        (splitGenericTuple (k := k) (h := h) (ι := ι)) := by
  refine Matrix.ext fun p q => ?_
  simp only [groundSplitPolynomial, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    divisionPencilTensor, RingHom.id_apply, map_add, map_sum, map_mul, Fintype.sum_option]
  congr 1
  · by_cases hpq : p.2 = q.2
    · change emb (if p.2 = q.2 then MvPolynomial.C (splitCoeffs ρ (C none) p.1 q.1) else 0) =
        (algebraMap k L) (splitCoeffs ρ (C none) p.1 q.1) *
          (optLetter (fun l => Matrix.of fun a b => emb (X (l, a, b))) none) p.2 q.2
      have hEq : (algebraMap k L) (splitCoeffs ρ (C none) p.1 q.1) =
          emb (MvPolynomial.C (splitCoeffs ρ (C none) p.1 q.1)) :=
        IsScalarTower.algebraMap_apply k (MvPolynomial σ k) L _
      simp [hpq, optLetter, hEq]
    · simp [hpq, splitGenericTuple, optLetter]

omit [Fintype ι] in
private theorem generic_isUnit_of_evaluation {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix m m (MvPolynomial σ k)) (ev : MvPolynomial σ k →+* k)
    (h : IsUnit (ev.mapMatrix P)) : IsUnit ((algebraMap (MvPolynomial σ k) L).mapMatrix P) := by
  have hn : P.det ≠ 0 := by
    intro hz
    have hDet := h.map Matrix.detMonoidHom
    change IsUnit (ev.mapMatrix P).det at hDet
    rw [← RingHom.map_det, hz, map_zero] at hDet
    exact not_isUnit_zero hDet
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
  rw [← RingHom.map_det]
  exact fun h => hn (IsFractionRing.injective _ L (h.trans (map_zero emb).symm))

variable [LinearOrder ι] [WellFoundedLT ι]

/-- A fixed full tuple with scalar split entries proves fullness at the independent
generic split tuple of the same size. -/
theorem splitPreservesFullness_of_fixed (ρ : D →+* Matrix J J k)
    (Y : Option ι → Matrix (Fin h) (Fin h) D)
    (Y₀ : Option ι → Matrix (Fin h) (Fin h) k) (hY₀ : Y₀ none = 1)
    (hY : ∀ l a b, ρ (Y l a b) = Matrix.scalar J (Y₀ l a b)) {bound : ℕ}
    (hFull : PreservesFullness (RingHom.id D) Y bound) :
    SplitPreservesFullness (splitGenericExtend (h := h) (ι := ι) ρ)
      (splitGenericTuple (k := k) (h := h) (ι := ι)) bound := by
  intro s hs C hC
  have hFixed := isUnit_splitCoeffs ρ (hFull hs C hC)
  have hReindex :=
      hFixed.map (Matrix.reindexRingEquiv k (splitIndex (h := h) (J := J) (Fin s)).symm)
  change IsUnit ((splitCoeffs ρ (divisionPencilTensor (RingHom.id D) C Y)).submatrix
    (splitIndex (h := h) (J := J) (Fin s)) (splitIndex (h := h) (J := J) (Fin s))) at hReindex
  rw [splitCoeffs_divisionPencilTensor ρ C Y Y₀ hY,
      ← groundSplitPolynomial_eval ρ C Y₀ hY₀] at hReindex
  rw [← groundSplitPolynomial_generic ρ C]
  exact generic_isUnit_of_evaluation _ _ hReindex


/-- A full split tuple gives fullness over the division ring when its letter entries
are represented by scalar matrices. -/
theorem preservesFullness_of_split [Nonempty J] (ρ : D →+* Matrix J J k)
    (Y : Option ι → Matrix (Fin h) (Fin h) D) (Y₀ : Option ι → Matrix (Fin h) (Fin h) k)
    (hY : ∀ l a b, ρ (Y l a b) = Matrix.scalar J (Y₀ l a b)) {bound : ℕ}
    (hFull : SplitPreservesFullness ρ Y₀ bound) : PreservesFullness (RingHom.id D) Y bound := by
  intro s hs C hC
  let A := divisionPencilTensor (RingHom.id D) C Y
  let e := splitIndex (h := h) (J := J) (Fin s)
  have h := hFull hs C hC
  rw [← splitCoeffs_divisionPencilTensor ρ C Y Y₀ hY] at h
  have hUnit : IsUnit (splitCoeffs ρ A) :=
    (isUnit_map_iff (Matrix.reindexRingEquiv k e.symm) _).mp h
  have hRank := rightRank_add_rightNullity (splitCoeffs ρ A)
  rw [(isUnit_iff_rightNullity_eq_zero _).mp hUnit, add_zero, splitCoeffs, rightRank_flatMat_map_eq,
    Fintype.card_prod] at hRank
  have hA := Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := J)) hRank
  have hNull := rightRank_add_rightNullity A
  rw [hA] at hNull
  have hz : rightNullity A = 0 := by omega
  exact (isUnit_iff_rightNullity_eq_zero A).mpr hz

end Counting.FixedJoin
