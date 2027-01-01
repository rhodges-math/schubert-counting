module

public import SchubertCounting.Paper.CountingSquareTestCyclic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PrimitiveElement

/-! # The cyclic deformation

For `L/K` with an automorphism `σ` of order dividing `h = m + 1` and `α ∈ L` with pairwise
distinct conjugates `α, σ α, …, σ^{h-1} α`, the Vandermonde matrix `P` on these conjugates
(`foldedVandermonde`) satisfies `σ(P) = J_1⁻¹ P` (`sqVandermonde_frobenius`). Each
conjugate `M = P Ĥ P⁻¹` of a matrix over `K` (`foldedConjugate`) decomposes as
`M = ∑_j diag_σ(v_j) J_1^j`, and replacing `J_1` by `J_z` gives the affine
deformation `T(z) = ∑_j diag_σ(v_j) J_z^j` over `L[z]` (`sqDeform`), with
`T(1) = P Ĥ P⁻¹` (`sqDeform_one`) and `σ(T(z)) = J_z⁻¹ T(z) J_z` (`sqDeform_frobenius`,
`sqDeform_frobenius_ratFunc`). For a finite field and its Frobenius, a generator `α` has pairwise
distinct conjugates (`frobenius_conjugates_injective`).
-/

@[expose] public section

namespace Counting

open Matrix Polynomial Fin.NatCast

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m : ℕ}

section Sum

variable {R : Type*} [CommRing R]

/-- The entries of `∑_j diag_σ(v_j) J_z^j`: the `(p, q)` entry is `σ^p(v_{p-q})`, multiplied by
`z` above the main diagonal. -/
theorem sqCyclicSum_apply (σ : L ≃ₐ[K] L) (φ : L →+* R) (z : R) (v : Fin (m + 1) → L)
    (p q : Fin (m + 1)) :
    (∑ j : Fin (m + 1), ((sqDiag σ (v j)).map φ * (foldedShift z) ^ j.val :
      Matrix (Fin (m + 1)) (Fin (m + 1)) R)) p q =
      φ ((σ ^ p.val) (v (p - q))) * (if p < q then z else 1) := by
  rw [Matrix.sum_apply, Finset.sum_eq_single (p - q)]
  · rw [sqDiag, Matrix.diagonal_map (map_zero φ), Matrix.diagonal_mul,
      sqShift_pow_apply z (Nat.lt_succ_iff.mp (p - q).isLt), Fin.cast_val_eq_self,
      ite_eq_left (by rw [add_sub_cancel])]
  · intro j _ hj
    rw [sqDiag, Matrix.diagonal_map (map_zero φ), Matrix.diagonal_mul,
      sqShift_pow_apply z (Nat.lt_succ_iff.mp j.isLt), Fin.cast_val_eq_self,
      ite_eq_right (fun h => hj (by rw [h, add_sub_cancel_left])), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end Sum

/-- Frobenius applied to the entries of the Vandermonde matrix on the conjugates of `α`
shifts its rows cyclically, `σ(P) = J_1⁻¹ P`; equivalently `J_1 σ(P) = P`. -/
theorem sqVandermonde_frobenius (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L) :
    foldedShift (1 : L) * (foldedVandermonde (m := m) σ α).map σ = foldedVandermonde σ α ∧
      (foldedVandermonde (m := m) σ α).map σ =
        (foldedShift (1 : L))⁻¹ * foldedVandermonde σ α := by
  have h1 : foldedShift (1 : L) * (foldedVandermonde (m := m) σ α).map σ =
      foldedVandermonde σ α := by
    refine Matrix.ext fun p j => ?_
    rw [foldedShift_mul_apply, ite_self, one_mul, Matrix.map_apply]
    have he := foldedCyclicPower_succ σ hσ (p - 1)
    rw [sub_add_cancel] at he
    change σ (((σ ^ (p - 1).val) α) ^ j.val) = ((σ ^ p.val) α) ^ j.val
    rw [map_pow, ← AlgEquiv.mul_apply, he]
  refine ⟨h1, ?_⟩
  have hJ : IsUnit (foldedShift (m := m) (1 : L)).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact sqShift_isUnit one_ne_zero
  conv_rhs => rw [← h1]
  rw [← mul_assoc, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mul]

/-- The diagonal coefficients `v_j` of the cyclic decomposition, read off the first row of
`M = P Ĥ P⁻¹`: `v_j = M_{0,-j}`. -/
noncomputable def sqCoeff (σ : L ≃ₐ[K] L) (α : L) (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (j : Fin (m + 1)) : L :=
  foldedConjugate σ α Y 0 (-j)

/-- The entries of `M = P Ĥ P⁻¹` are Frobenius conjugates of the first row:
`M_{pq} = σ^p(v_{p-q})`. -/
theorem foldedConjugate_apply_coeff (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p q : Fin (m + 1)) :
    foldedConjugate σ α Y p q = (σ ^ p.val) (sqCoeff σ α Y (p - q)) := by
  have hc := foldedConjugate_eq_cycV1 σ α hα hσ Y
  rw [sqCoeff, neg_sub, hc]
  simp only [cycV1, zero_sub, neg_sub, ← AlgEquiv.mul_apply, ← pow_add]
  have he : σ ^ q.val = σ ^ (p.val + (q - p).val) := by
    rw [pow_eq_pow_mod (p.val + (q - p).val) hσ, ← Fin.val_add, add_sub_cancel]
  rw [he]

/-- The cyclic deformation `T(z) = ∑_j diag_σ(v_j) J_z^j` of `P Ĥ P⁻¹`, over `L[z]`. -/
noncomputable def sqDeform (σ : L ≃ₐ[K] L) (α : L) (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) L[X] :=
  ∑ j : Fin (m + 1), (sqDiag σ (sqCoeff σ α Y j)).map C * (foldedShift X) ^ j.val

/-- The entries of the deformation: `T(z)_{pq} = σ^p(v_{p-q}) z^{[p<q]}`. -/
theorem sqDeform_apply (σ : L ≃ₐ[K] L) (α : L) (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (p q : Fin (m + 1)) :
    sqDeform σ α Y p q = C ((σ ^ p.val) (sqCoeff σ α Y (p - q))) * (if p < q then X else 1) :=
  sqCyclicSum_apply σ C X _ p q

/-- Every entry of the deformation has degree at most one in `z`. -/
theorem sqDeform_natDegree (σ : L ≃ₐ[K] L) (α : L) (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (p q : Fin (m + 1)) : (sqDeform σ α Y p q).natDegree ≤ 1 := by
  rw [sqDeform_apply]
  split_ifs
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · rw [mul_one, natDegree_C]
    exact zero_le_one

/-- The deformation at `z = 1`: `T(1) = P Ĥ P⁻¹`. -/
theorem sqDeform_one (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    (sqDeform σ α Y).map (eval 1) = foldedConjugate σ α Y := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.map_apply, sqDeform_apply, foldedConjugate_apply_coeff σ hσ α hα]
  split_ifs <;> simp

/-- The Frobenius symmetry over `L[z]`: `J_z σ(T(z)) = T(z) J_z`, with `σ` acting on the
coefficients. -/
theorem sqDeform_frobenius (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    foldedShift X * (sqDeform σ α Y).map (mapRingHom (σ : L →+* L)) =
      sqDeform σ α Y * foldedShift X := by
  let ψ : L[X] →+* L[X] := mapRingHom (σ : L →+* L)
  have hD (v : L) : ((sqDiag (m := m) σ v).map C).map ψ = (sqDiag σ (σ v)).map C := by
    rw [(sqDiag_conj σ hσ (RingHom.id L) one_ne_zero v).2, Matrix.map_map, Matrix.map_map]
    congr 1
    funext x
    simp [ψ]
  have hJ : (foldedShift (m := m) (X : L[X])).map ψ = foldedShift X := by
    rw [foldedShift_map]
    simp [ψ]
  have hT : (sqDeform σ α Y).map ψ =
      ∑ j : Fin (m + 1), (sqDiag σ (σ (sqCoeff σ α Y j))).map C * (foldedShift X) ^ j.val := by
    change ψ.mapMatrix (sqDeform σ α Y) = _
    rw [sqDeform, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow]
    change ((sqDiag σ (sqCoeff σ α Y j)).map C).map ψ * ((foldedShift X).map ψ) ^ j.val = _
    rw [hD, hJ]
  rw [hT, Finset.mul_sum, sqDeform, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← sqDiag_mul_shift σ hσ C X, mul_assoc, mul_assoc, pow_mul_comm']

/-- The Frobenius symmetry over `L(z)`: `σ(T(z)) = J_z⁻¹ T(z) J_z`. -/
theorem sqDeform_frobenius_ratFunc (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    let ι := algebraMap L[X] (RatFunc L)
    ((sqDeform σ α Y).map (mapRingHom (σ : L →+* L))).map ι =
      ((foldedShift (m := m) X).map ι)⁻¹ * (sqDeform σ α Y).map ι *
        (foldedShift (m := m) X).map ι := by
  intro ι
  have hz : ι X ≠ 0 := (map_ne_zero_iff ι (RatFunc.algebraMap_injective L)).mpr X_ne_zero
  have hJ : IsUnit ((foldedShift (m := m) (X : L[X])).map ι).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, foldedShift_map]
    exact sqShift_isUnit hz
  have h := congrArg ι.mapMatrix (sqDeform_frobenius σ hσ α Y)
  rw [map_mul, map_mul] at h
  change (foldedShift X).map ι * ((sqDeform σ α Y).map (mapRingHom (σ : L →+* L))).map ι =
    (sqDeform σ α Y).map ι * (foldedShift X).map ι at h
  rw [mul_assoc, ← h, ← mul_assoc, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mul]

section Finite

variable (F M : Type*) [Field F] [Fintype F] [Field M] [Finite M] [Algebra F M]

/-- The Frobenius `x ↦ x^{|F|}` of a finite extension `M/F` of degree `d` satisfies `σ^d = 1`. -/
theorem frobenius_pow_finrank :
    FiniteField.frobeniusAlgEquivOfAlgebraic F M ^ Module.finrank F M = 1 := by
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F M]
  exact pow_orderOf_eq_one _

variable {F M} in
/-- A generator `β` of `M = F(β)` has `d = [M : F]` pairwise distinct Frobenius conjugates. -/
theorem frobenius_conjugates_injective {β : M} (hβ : IntermediateField.adjoin F {β} = ⊤) :
    Function.Injective fun i : Fin (Module.finrank F M) =>
      (FiniteField.frobeniusAlgEquivOfAlgebraic F M ^ i.val) β := by
  intro i j hij
  have hA : Algebra.adjoin F {β} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic β), hβ, IntermediateField.top_toSubalgebra]
  have he : ((FiniteField.frobeniusAlgEquivOfAlgebraic F M ^ i.val : M ≃ₐ[F] M) : M →ₐ[F] M) =
      ((FiniteField.frobeniusAlgEquivOfAlgebraic F M ^ j.val : M ≃ₐ[F] M) : M →ₐ[F] M) :=
    AlgHom.ext_of_adjoin_eq_top hA (fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]
      exact hij)
  exact (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F M).injective
    (AlgEquiv.coe_toAlgHom_injective he)

end Finite

end Counting
