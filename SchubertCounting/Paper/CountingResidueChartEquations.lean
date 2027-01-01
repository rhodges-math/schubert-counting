module

public import SchubertCounting.Paper.CountingFormulaSpace
public import SchubertCounting.Paper.CountingLatticeDetBound
public import SchubertCounting.Paper.CountingResidueCramerRing

/-! # Cramer equations of a label over an arbitrary field -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]

local notation "ι" => Fin (numParams a a' z)

variable (a a' z) in
/-- The anchor determinant over the chosen coefficient field. -/
noncomputable def anchorDetOver (k : Type*) [CommRing k] (L : Label n (numParams a a' z)) :
    MvPolynomial ι k :=
  (anchorDetZ a a' z L).map (Int.castRingHom k)

variable (a a' z) in
/-- The anchor numerator over the chosen coefficient field. -/
noncomputable def cramerNumOver (k : Type*) [CommRing k] (L : Label n (numParams a a' z))
    (p : LowerPos n) (j : AllowedPos z) : MvPolynomial ι k :=
  (cramerNumZ a a' z L p j).map (Int.castRingHom k)

private theorem map_formalMatZ_eval (q : ι → K) :
    (formalMatZ a a' z).map ((aeval q).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))) =
      paramMatrix a a' z q := by
  rw [formalMatZ, paramMatrix_map]
  congr 1
  funext i
  simp

/-- Evaluating the anchor determinant computes the determinant in the chart. -/
theorem aeval_anchorDetOver (L : Label n (numParams a a' z)) (q : ι → K) :
    aeval q (anchorDetOver a a' z k L) =
      ((paramMatrix a a' z q).submatrix (anchorRows z L) id).det := by
  let φ := (aeval q).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  change φ ((formalMatZ a a' z).submatrix (anchorRows z L) id).det = _
  rw [RingHom.map_det]
  exact congrArg (fun M : Matrix (LowerPos n) (AllowedPos z) K =>
    (M.submatrix (anchorRows z L) id).det) (map_formalMatZ_eval (k := k) q)

/-- Evaluating the numerator computes the chart row multiplied by the anchor adjugate. -/
theorem aeval_cramerNumOver (L : Label n (numParams a a' z)) (q : ι → K)
    (p : LowerPos n) (j : AllowedPos z) :
    aeval q (cramerNumOver a a' z k L p j) =
      (paramMatrix a a' z q *
        ((paramMatrix a a' z q).submatrix (anchorRows z L) id).adjugate) p j := by
  let φ := (aeval q).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  change (((formalMatZ a a' z) *
    ((formalMatZ a a' z).submatrix (anchorRows z L) id).adjugate).map φ) p j = _
  let C := (formalMatZ a a' z).submatrix (anchorRows z L) id
  have hAdj : C.adjugate.map φ = (C.map φ).adjugate := φ.map_adjugate C
  rw [Matrix.map_mul, hAdj]
  change ((formalMatZ a a' z).map φ *
    (((formalMatZ a a' z).map φ).submatrix (anchorRows z L) id).adjugate) p j = _
  rw [map_formalMatZ_eval (k := k)]

variable {F : Type*} [Field F] [Algebra k F]

/-- Over any field, the Cramer equations at the nonanchor rows cut out exactly the
chart solutions on the open set where the anchor determinant is nonzero. -/
theorem chartSolution_iff_cramerOver
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) F} (hT : ∀ r c, r < c → T r c = 0) (hTd : ∀ j, T j j ≠ 0)
    (L : Label n (numParams a a' z)) {q : ι → F} (hq : ∀ i, q i ≠ 0)
    (hΔ : aeval q (anchorDetOver a a' z k L) ≠ 0) :
    ChartSolution a a' z T q ↔
      ∀ e : LowerPos n, e ∉ Set.range (anchorRows z L) →
        aeval q (anchorDetOver a a' z k L) * T e.row e.col =
          ∑ j, aeval q (cramerNumOver a a' z k L e j) *
            T (anchorRows z L j).row (anchorRows z L j).col := by
  classical
  let M := paramMatrix a a' z q
  let J := anchorRows z L
  let B := M.submatrix J id
  let G (e : LowerPos n) := T e.row e.col
  let GJ := G ∘ J
  have hB : aeval q (anchorDetOver a a' z k L) = B.det := aeval_anchorDetOver L q
  have hU : IsUnit B.det := isUnit_iff_ne_zero.mpr (hB ▸ hΔ)
  have hEval (e : LowerPos n) :
      ((M * B.adjugate) *ᵥ GJ) e = ∑ j, aeval q (cramerNumOver a a' z k L e j) * GJ j := by
    simp only [aeval_cramerNumOver, Matrix.mulVec, dotProduct, M, B, J]
  have hUnique (s : AllowedPos z → F) (hs : G = M *ᵥ s) : s = B⁻¹ *ᵥ GJ := by
    have hGJ : GJ = B *ᵥ s := funext fun j => congrFun hs (J j)
    rw [hGJ, mulVec_mulVec, nonsing_inv_mul B hU, one_mulVec]
  have hRule : (∃ s : AllowedPos z → F, ∀ e, G e = (M *ᵥ s) e) ↔
      ∃! s : AllowedPos z → F, G = M *ᵥ s := by
    constructor
    · rintro ⟨s, hs₀⟩
      have hs := funext hs₀
      exact ⟨s, hs, fun y hy => (hUnique y hy).trans (hUnique s hs).symm⟩
    · rintro ⟨s, hs, -⟩
      exact ⟨s, congrFun hs⟩
  rw [chartSolution_iff hz hz' hT hTd, and_iff_right hq]
  change (∃ s : AllowedPos z → F, ∀ e, G e = (M *ᵥ s) e) ↔ _
  rw [hRule, cramerGraph_ring_iff M J G hU]
  change (∀ e, e ∉ Set.range J → B.det * G e = ((M * B.adjugate) *ᵥ GJ) e) ↔ _
  simp only [hB, hEval, G, GJ, Function.comp_apply, J]

end Counting
