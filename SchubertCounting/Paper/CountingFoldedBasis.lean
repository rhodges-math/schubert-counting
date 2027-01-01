module

public import SchubertCounting.Paper.CountingCoeffPathRetainedMath
public import SchubertCounting.Paper.CountingFPOptNormalizeSysMath
public import SchubertCounting.Paper.CountingRankEvalDomainFactor

/-! # A coefficient row basis with distinct leading degrees -/

@[expose] public section

namespace Counting

open Matrix Module MulOpposite SkewFields OptFP

variable {E : Type*} [DivisionRing E] {a d : ℕ}

private theorem foldedRank_opTr_le (M : Matrix (Fin a) (Fin d) E) :
    rightRank (opTr M) ≤ rightRank M := by
  obtain ⟨A, B, _, _, h, _, _⟩ := exists_rank_factor M
  calc
    rightRank (opTr M) = rightRank (opTr B * opTr A) := by rw [← opTr_mul, ← h]
    _ ≤ rightRank (opTr B) := rightRank_mul_le _ _
    _ ≤ rightRank M := (rightRank_le_card _).trans_eq (Fintype.card_fin _)

private theorem foldedRank_opTr (M : Matrix (Fin a) (Fin d) E) :
    rightRank (opTr M) = rightRank M := by
  refine le_antisymm (foldedRank_opTr_le M) ?_
  have h := foldedRank_opTr_le (opTr M)
  have he : opTr (opTr M) = M.map (RingEquiv.opOp E).toRingHom := rfl
  rwa [he, rightRank_map_ringHom] at h

private def foldedRevColumns (q : Fin a → Fin d → E) : Matrix (Fin d) (Fin a) Eᵐᵒᵖ :=
  Matrix.of fun i j => op (q j i.rev)

private theorem foldedRevColumns_span (q : Fin a → Fin d → E) (v : Fin d → E) :
    v ∈ Submodule.span E (Set.range q) ↔
      (fun i => op (v i.rev)) ∈ LinearMap.range (mulVecRight (foldedRevColumns q)) := by
  change v ∈ Submodule.span E (Set.range (Matrix.of q).row) ↔ _
  rw [← coeffRange_vecMulLeft]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨fun i => op (z i), funext fun i => ?_⟩
    have h := congrArg op (congrFun hz i.rev)
    simpa only [coeffVecMulLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct,
      Matrix.of_apply, mulVecRight_apply, Matrix.mulVec, foldedRevColumns, Finset.op_sum,
      op_mul] using h
  · rintro ⟨z, hz⟩
    refine ⟨fun i => unop (z i), funext fun i => ?_⟩
    have h := congrArg unop (congrFun hz i.rev)
    simpa only [coeffVecMulLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct,
      Matrix.of_apply, mulVecRight_apply, Matrix.mulVec, foldedRevColumns, Finset.unop_sum,
      unop_mul, Fin.rev_rev, unop_op] using h

/-- A finite family of coefficient rows has a spanning basis with distinct leading degrees. -/
theorem exists_folded_degree_basis (q : Fin a → Fin d → E) :
    ∃ (t : ℕ) (p : Fin t → Fin d → E) (degrees : Fin t → Fin d),
      t = finrank E (Submodule.span E (Set.range q)) ∧
      Submodule.span E (Set.range p) = Submodule.span E (Set.range q) ∧
      Function.Injective degrees ∧
      (∀ i c, (degrees i).val < c.val → p i c = 0) ∧ ∀ i, p i (degrees i) ≠ 0 := by
  let B := foldedRevColumns q
  let M : Matrix (Fin a) (Fin d) E := Matrix.of q
  have hB : B = opTr (M.submatrix id Fin.rev) := rfl
  have hRank : rightRank B = finrank E (Submodule.span E (Set.range q)) := by
    rw [hB, foldedRank_opTr]
    exact (FPNormRank.rightRank_submatrix_equiv M (Equiv.refl _) Fin.revPerm).trans
      (coeffRightRank_eq_rowSpan M)
  let R := normalizeBasisRows B
  obtain ⟨U, hU⟩ := echelonRows_isUnit (selectedBasisMatrix B) (colBasis_full B)
  let J : Matrix (Fin (rightRank B)) (Fin (rightRank B)) Eᵐᵒᵖ := ↑U⁻¹
  have hL : (selectedBasisMatrix B).submatrix R id * J = 1 := by
    change (selectedBasisMatrix B).submatrix
      (echelonRows (selectedBasisMatrix B) (colBasis_full B)) id *
      (↑U⁻¹ : Matrix (Fin (rightRank B)) (Fin (rightRank B)) Eᵐᵒᵖ) = 1
    rw [← hU]
    exact U.mul_inv
  have hR : J * (selectedBasisMatrix B).submatrix R id = 1 := by
    change (↑U⁻¹ : Matrix (Fin (rightRank B)) (Fin (rightRank B)) Eᵐᵒᵖ) *
      (selectedBasisMatrix B).submatrix
        (echelonRows (selectedBasisMatrix B) (colBasis_full B)) id = 1
    rw [← hU]
    exact U.inv_mul
  let N := selectedBasisMatrix B * J
  have hN : IsNormalizedBasisOf B N R := normalizeBasisMatrix_spec B hL hR
  let p (j : Fin (rightRank B)) (i : Fin d) : E := unop (N i.rev j)
  let v (i : Fin (rightRank B)) := (R i).rev
  have hP : foldedRevColumns p = N := Matrix.ext fun a j => by
    simp [foldedRevColumns, p]
  refine ⟨rightRank B, p, v, hRank, ?_, Fin.rev_injective.comp hN.strictMono.injective, ?_, ?_⟩
  · ext w
    rw [foldedRevColumns_span p, foldedRevColumns_span q, hP, hN.range_eq]
  · intro i c hc
    have hz : c.rev < R i := Fin.rev_lt_iff.mpr hc
    change unop (N c.rev i) = 0
    rw [hN.zero_above hz, unop_zero]
  · intro i
    have h1 : N (R i) i = 1 := by
      change (N.submatrix R id) i i = 1
      rw [hN.identity, Matrix.one_apply_eq]
    change unop (N (R i).rev.rev i) ≠ 0
    rw [Fin.rev_rev, h1, unop_one]
    exact one_ne_zero

end Counting
