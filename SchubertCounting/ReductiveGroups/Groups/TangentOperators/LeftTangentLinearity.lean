module

public import SchubertCounting.ReductiveGroups.Groups.TangentOperators.LeftTangentOperator

/-!
# Left Tangent Linearity

Additivity of the first-factor coordinate operator. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open scoped TensorProduct

variable {K A : Type*} [Field K] [CommRing A] [HopfAlgebra K A]

/-- The equality is

```lean
leftTangentOperator (d + e) = leftTangentOperator d + leftTangentOperator e
```
-/
theorem leftTangentOperator_add
    (d e : Derivation K A (TauCeti.Bialgebra.CounitAlgebra K A K)) :
    leftTangentOperator (d + e) = leftTangentOperator d + leftTangentOperator e := by
  have hadd (a : A) : scalarTangentLinear (d + e) a =
      scalarTangentLinear d a + scalarTangentLinear e a := by
    change (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K A K) (d a + e a) = _
    exact map_add _ _ _
  have ht (z : A ⊗[K] A) :
      (TensorProduct.lid K A) (TensorProduct.map (scalarTangentLinear (d + e)) LinearMap.id z) =
      (TensorProduct.lid K A) (TensorProduct.map (scalarTangentLinear d) LinearMap.id z) +
        (TensorProduct.lid K A) (TensorProduct.map (scalarTangentLinear e) LinearMap.id z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
        hadd, add_smul]
    | add z w hz hw =>
      simp only [map_add, hz, hw]
      abel
  ext a
  exact ht (Coalgebra.comul a)

end ReductiveGroups
