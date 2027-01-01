module

public import SchubertCounting.Paper.CountingCompletionCols
public import SchubertCounting.Paper.CountingCompletionRetain
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.List.GetD
public import Mathlib.Order.Interval.Set.Monotone

/-!
# Finite tests on `D_p`

A row restricted to `D_c = {s : ρ(s) < c}` is tested by its values at finitely many suffixes.

* `Counting.suffixRowL`: the row function `s ↦ y · col(s)` of a coordinate row `y`.
* `Counting.suffixMaskL`: its values at the listed suffixes of primary value below `c`, zero at
  the others.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Submodule

section Chains

variable {A k : Type*} [Field k] {r : List A → List A → Prop} [IsTrans (List A) r]

end Chains

section Mask

variable {A k : Type*} [Field k] {D : ℕ} (ρ : List A → ℤ) (col : List A → Fin D → k)
  (T : List (List A))

/-- The row function `s ↦ y · col(s)` of a coordinate row `y`. -/
def suffixRowL : (Fin D → k) →ₗ[k] (List A → k) where
  toFun y s := y ⬝ᵥ col s
  map_add' y z := funext fun _ => add_dotProduct y z _
  map_smul' c y := funext fun _ => smul_dotProduct c y _

/-- The values at the listed suffixes of primary value below `c`, zero at the others. -/
def suffixMaskL (c : ℤ) : (List A → k) →ₗ[k] (Fin T.length → k) where
  toFun g t := if ρ (T.get t) < c then g (T.get t) else 0
  map_add' g h := funext fun t => by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a g := funext fun t => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

variable {ρ col T}

end Mask

end Counting
