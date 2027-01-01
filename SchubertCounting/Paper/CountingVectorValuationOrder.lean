module

public import SchubertCounting.Paper.CountingVectorValuationPencil

/-!
# Orders of `u L(π^a Z)⁻¹ v` as Gauss values (Corollary 6.13)

Under the injective homomorphism `F → F(q)`, the inverse of `L(π^a Z)` becomes the weighted
specialization of the inverse of `L(qZ)`. Since an injective coefficient map preserves orders,
each entry order of `u L(π^a Z)⁻¹ v` is the Gauss value, at the integer costs `a`, of the
corresponding entry of `u L(qZ)⁻¹ v`.

* `qOutput u v P`: the product `u P v` for a matrix `P` of `h² × h²` blocks over `F(q)`.
* `ordL_scalarTensorOutput`: the entry orders of `u L(π^a Z)⁻¹ v`.
-/

@[expose] public section

namespace Counting.VectorValuation

open CentralMultivar GaussSeries Matrix SkewFields OrderPrice

noncomputable section

/-- An injective coefficient map preserves Laurent orders. -/
theorem ordL_mapL {D S : Type*} [DivisionRing D] [DivisionRing S] (f : D →+* S) (x : Laur D) :
    ordL (mapL f x) = ordL x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
    simp [ordL]
  have hx' : mapL f x ≠ 0 := (map_ne_zero_iff _ (mapL f).injective).2 hx
  rw [ordL_of_ne hx, ordL_of_ne hx']
  congr 1
  refine ordZ_eq (fun j hj => ?_) ?_
  · rw [coeffL_mapL, coeffL_lt_ordZ hj, map_zero]
  · rw [coeffL_mapL]
    exact (map_ne_zero_iff _ f.injective).2 (coeffL_ordZ hx)

variable (k : Type) [Field k] {g r : ℕ} (h : ℕ) {σ : Type} [Fintype σ] [LinearOrder σ]
  (m : Fin g ⊕ Fin r → σ) {s : ℕ}

local notation "TF" => TensorGenField k (Fin g) (Fin r) h h
local notation "Ix" => ((Fin s × Fin h) × Fin h)
local notation "Ox" => ((Unit × Fin h) × Fin h)

/-- The product `u P v` for a matrix `P` of `h² × h²` blocks over `F(q)`, with each scalar of
`u` and `v` replaced by that scalar times the identity block. -/
def qOutput (u v : Fin s → k) (P : Matrix Ix Ix (Frac TF σ)) : Matrix Ox Ox (Frac TF σ) :=
  let c : k →+* Frac TF σ := (constantFraction (ι := σ)).comp (algebraMap k TF)
  rankKronR (rankKronR (replicateRow Unit (c ∘ u))) * P *
    rankKronR (rankKronR (replicateCol Unit (c ∘ v)))

variable {k h m}

private theorem map_inv_eq {α R R' S : Type*} [Fintype α] [DecidableEq α] [Ring R] [Ring R']
    [Ring S] (f : R →+* S) (g : R' →+* S) (A : (Matrix α α R)ˣ) (B : (Matrix α α R')ˣ)
    (hAB : A.val.map f = B.val.map g) :
    (A⁻¹).val.map f = (B⁻¹).val.map g := by
  have h₁ : (A⁻¹).val.map f * A.val.map f = 1 := by
    rw [← Matrix.map_mul, A.inv_mul, Matrix.map_one _ (map_zero f) (map_one f)]
  have h₂ : B.val.map g * (B⁻¹).val.map g = 1 := by
    rw [← Matrix.map_mul, B.mul_inv, Matrix.map_one _ (map_zero g) (map_one g)]
  calc (A⁻¹).val.map f = (A⁻¹).val.map f * (B.val.map g * (B⁻¹).val.map g) := by
        rw [h₂, Matrix.mul_one]
    _ = (A⁻¹).val.map f * A.val.map f * (B⁻¹).val.map g := by
        rw [hAB, Matrix.mul_assoc]
    _ = (B⁻¹).val.map g := by rw [h₁, Matrix.one_mul]

variable [WellFoundedLT σ]

/-- **The orders of Corollary 6.13.** If `L(π^a Z)` and `L(qZ)` are full, with `a = a' ∘ m`, then
each entry order of `u L(π^a Z)⁻¹ v` is the Gauss value at the costs `a'` of the corresponding
entry of `u L(qZ)⁻¹ v`. -/
theorem ordL_scalarTensorOutput (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (a' : σ → ℤ) (A : (Matrix Ix Ix (Laur TF))ˣ)
    (hA : A.val = FixedJoin.scalarOrdinarySquare C (a' ∘ m) h h)
    (Q : (Matrix Ix Ix (Frac TF σ))ˣ) (hQ : Q.val = qSquare k h m C) (u v : Fin s → k)
    (i j : Ox) :
    ordL (FixedJoin.scalarTensorOutput (algebraMap k TF ∘ u) (algebraMap k TF ∘ v) (A⁻¹).val i j) =
      fractionGaussValue (gaussCosts a') (qOutput k h u v (Q⁻¹).val i j) := by
  let χ := mapL (scaleFraction k h m)
  let W := weightedCentralFraction (gaussCosts a') (D := TF) (ι := σ)
  have hInv : (A⁻¹).val.map χ = (Q⁻¹).val.map W :=
    map_inv_eq χ W A Q (by rw [hA, hQ]; exact map_scalarOrdinarySquare k h m C a')
  have hc (x : k) : χ (MNSeries.C (algebraMap k TF x)) =
      W ((constantFraction (ι := σ)).comp (algebraMap k TF) x) := by
    simp only [χ, W, mapL_C, scaleFraction_const, RingHom.comp_apply,
      weightedCentralFraction_constant]
  have hRow : (replicateRow Unit (MNSeries.C ∘ (algebraMap k TF ∘ u))).map χ =
      (replicateRow Unit (((constantFraction (ι := σ)).comp (algebraMap k TF)) ∘ u)).map W :=
    Matrix.ext fun _ _ => by simp only [Matrix.map_apply, replicateRow_apply,
      Function.comp_apply, hc]
  have hCol : (replicateCol Unit (MNSeries.C ∘ (algebraMap k TF ∘ v))).map χ =
      (replicateCol Unit (((constantFraction (ι := σ)).comp (algebraMap k TF)) ∘ v)).map W :=
    Matrix.ext fun _ _ => by simp only [Matrix.map_apply, replicateCol_apply,
      Function.comp_apply, hc]
  have hOut : (FixedJoin.scalarTensorOutput (algebraMap k TF ∘ u) (algebraMap k TF ∘ v)
      (A⁻¹).val).map χ = (qOutput k h u v (Q⁻¹).val).map W := by
    simp only [FixedJoin.scalarTensorOutput, qOutput, Matrix.map_mul,
      FixedJoin.scalarKron_map, hRow, hCol, hInv]
  have hE := congrFun (congrFun hOut i) j
  simp only [Matrix.map_apply] at hE
  rw [← ordL_mapL (scaleFraction k h m), hE, ordL_weightedCentralFraction]

end

end Counting.VectorValuation
