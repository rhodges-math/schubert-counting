module

public import SchubertCounting.Paper.CountingFormsBasic
public import SchubertCounting.Paper.CountingFormsUnit

/-!
# The pairing and the form `𝒦` under ring homomorphisms

Over a ring `O` of integral elements with a reduction `π : O →+* k`, the reduction of the trace
assertions for the differential uses that the constructions commute with ring homomorphisms.

* `map_lpair`: the pairing commutes with ring homomorphisms.
* `diagBlock_smul`, `kForm_smul`: `Γ_i Γ_j*` and `𝒦` commute with scalars.
-/

@[expose] public section

namespace Counting

open Matrix

variable {O k : Type*} [CommRing O] [Field k] {h n : ℕ}
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [LinearOrder ι]

omit [DecidableEq ι] [LinearOrder ι] in
/-- The pairing commutes with ring homomorphisms. -/
theorem map_lpair (π : O →+* k) (x f : ι → Matrix (Fin h) (Fin h) O) :
    π (lpair x f) = lpair (fun i => π.mapMatrix (x i)) fun i => π.mapMatrix (f i) := by
  simp only [lpair, Matrix.trace, map_sum, ← map_mul]
  rfl

omit [LinearOrder ι] in
/-- `Γ_i Γ_j*` commutes with scalars. -/
theorem diagBlock_smul (rows : ι → DiagRow κ k h) (i j : ι) (t : k) (m : Matrix (Fin h) (Fin h) k) :
    diagBlock rows i j (t • m) = t • diagBlock rows i j m := by
  have hc : ∀ (q : (Matrix (Fin h) (Fin h) k)ˣ) (m' : Matrix (Fin h) (Fin h) k),
      adConj q (t • m') = t • adConj q m' := fun q m => by
    rw [adConj_apply, adConj_apply, Matrix.mul_smul, Matrix.smul_mul]
  simp only [diagBlock, diagAct, diagActAdj_single]
  split_ifs <;> simp only [hc, ← smul_sub, smul_zero, sub_zero, zero_sub, ← smul_neg, map_zero]

/-- `𝒦` commutes with scalars. -/
theorem kForm_smul (rows : ι → DiagRow κ k h) (t : k) (f : ι → Matrix (Fin h) (Fin h) k) :
    kForm rows (t • f) = t • kForm rows f := funext fun i => by
  simp only [kForm, Pi.smul_apply, diagBlock_smul, smul_add, Finset.smul_sum, smul_ite, smul_zero]

end Counting
