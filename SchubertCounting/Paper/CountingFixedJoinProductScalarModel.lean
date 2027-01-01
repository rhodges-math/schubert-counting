module

public import SchubertCounting.Paper.CountingFixedJoinProductFullness
public import SchubertCounting.Paper.CountingFixedJoinProductXUnits
public import SchubertCounting.Paper.CountingFixedJoinProductZeroOutput

/-! # Specialization model for the signed scalar queries -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable (E D S ι κ : Type) [Field E] [DivisionRing D] [Field S] [Algebra E D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]

/-- The fixed tuples and the passive split specialization used by a signed scalar query. -/
structure ProductScalarModel (s hX hY h : ℕ) where
  /-- The specialization of the division ring to `h × h` matrices. -/
  split : D →+* Matrix (Fin h) (Fin h) S
  /-- The map on constants under which the specialization is scalar. -/
  constMap : E →+* S
  split_const : ∀ a, split ((algebraMap E D) a) = Matrix.scalar (Fin h) (constMap a)
  /-- The passive tuple. -/
  Y : κ → D
  split_pos : 0 < h
  /-- The fixed first tuple of constant matrices. -/
  TX : ι → Matrix (Fin hX) (Fin hX) E
  /-- The fixed second tuple of constant matrices. -/
  TY : κ → Matrix (Fin hY) (Fin hY) E
  /-- The basis index of the first tuple. -/
  eX : Fin hX
  /-- The basis index of the second tuple. -/
  eY : Fin hY
  states_pos : 0 < s
  passive : PreservesFullness constMap (optLetter fun l => split (Y l)) (7 * hX * s + 1)
  active : PreservesFullness (RingHom.id D) (fun l => (optLetter TX l).map (algebraMap E D)) (s + 1)
  activeSplit : SplitPreservesFullness (splitGenericExtend (h := hX) (ι := ι) split)
    (splitGenericTuple (k := S) (h := hX) (ι := ι)) (s + 1)
  fixed : PreservesFullness (RingHom.id E) (optLetter TY) (4 * hX * s + 1)

variable {E D S ι κ} {s hX hY h t : ℕ}

namespace ProductScalarModel

variable (M : ProductScalarModel E D S ι κ s hX hY h)

local notation "G" => MNSeries (CostGroup ι 0) D

/-- A smaller positive state size keeps the same tuples and passive model. -/
def restrict {j : ℕ} (hj : 0 < j) (hjs : j ≤ s) : ProductScalarModel E D S ι κ j hX hY h where
  split := M.split
  constMap := M.constMap
  split_const := M.split_const
  Y := M.Y
  split_pos := M.split_pos
  TX := M.TX
  TY := M.TY
  eX := M.eX
  eY := M.eY
  states_pos := hj
  passive := fun hn => M.passive (hn.trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ hjs)))
  active := fun hn => M.active (hn.trans (Nat.succ_le_succ hjs))
  activeSplit := fun hn => M.activeSplit (hn.trans (Nat.succ_le_succ hjs))
  fixed := fun hn => M.fixed (hn.trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ hjs)))

/-- The fixed Laurent outputs at every pair of join points. -/
noncomputable abbrev output (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (u v : Fin s → Laur E) : ProductLaurentTables ι κ E hX hY :=
  productLaurOutput C M.TX M.TY M.eX M.eY u v

/-- The two-group pencil interpreted over the passive division ring. -/
noncomputable abbrev square (C : Option (ι ⊕ κ) → Matrix (Fin t) (Fin t) (Laur E)) :
    Matrix (Fin t) (Fin t) (Laur G) := letterPencilLaur (activeXCoeffs C M.Y)

include M in
/-- The first tuple size is positive. -/
theorem hX_pos : 0 < hX := Nat.zero_lt_of_lt M.eX.isLt

include M in
/-- The budget `2 hX s` is positive. -/
theorem budget_pos : 0 < 2 * hX * s :=
  Nat.mul_pos (Nat.mul_pos (by decide) M.hX_pos) M.states_pos

include M in
/-- The number of states is at most the budget. -/
theorem states_le_budget : s ≤ 2 * hX * s := by
  have he : 1 ≤ 2 * hX := by have := M.hX_pos; omega
  simpa only [one_mul] using Nat.mul_le_mul_right s he

include M in
private theorem base_budget (ht : t ≤ s + 1) : hX * t ≤ 2 * hX * s := by
  have hs : s + 1 ≤ 2 * s := by have := M.states_pos; omega
  simpa only [Nat.mul_left_comm hX 2, ← Nat.mul_assoc] using Nat.mul_le_mul_left hX (ht.trans hs)

/-- The ordinary base evaluation tests intrinsic fullness, including for row borders. -/
theorem base_unit (C : Option (ι ⊕ κ) → Matrix (Fin t) (Fin t) (Laur E)) (ht : t ≤ s + 1) :
    IsUnit (productLaurPencil C M.TX M.TY M.eX M.eY (.base, .base)) ↔ IsUnit (M.square C) :=
  productBase_isUnit_iff_active M.split M.constMap M.split_const M.Y M.split_pos M.passive
    (by have := M.base_budget ht; simp only [Nat.mul_assoc] at *; omega)
    C M.TX M.TY M.eX M.eY M.active ht M.fixed
    (by have := M.base_budget ht; simp only [Nat.mul_assoc] at *; omega)

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ] in
private theorem zeroBit_coeffs (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)) :
    productXBitCoeffs (fun _ => false) C = C := by
  funext l
  refine Matrix.ext fun i j => ?_
  cases l with
  | none => simp [productXBitCoeffs, swapProductCoeffs, productYBitCoeffs, piScale, piPow_zero]
  | some l => cases l <;>
      simp [productXBitCoeffs, swapProductCoeffs, productYBitCoeffs, piScale, piPow_zero]

/-- Every point is full when the intrinsic pencil is full. -/
theorem pointUnit (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (hC : IsUnit (M.square C)) (p : JoinPoint ι × JoinPoint κ) :
    IsUnit (productLaurPencil C M.TX M.TY M.eX M.eY p) := by
  have hu := (M.base_unit C (Nat.le_succ s)).mpr hC
  have H := productXBit_fullness_of_split M.split M.constMap M.split_const M.Y M.split_pos M.passive
    (by simp only [Nat.mul_assoc]; omega) C M.TX M.TY M.eX M.eY (fun _ => false) M.states_pos
    M.active M.activeSplit le_rfl M.fixed (by simp only [Nat.mul_assoc]; omega) hu p
  rwa [zeroBit_coeffs] at H

/-- The least fixed output order is intrinsic. -/
theorem hasOrder (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)) (u v : Fin s → Laur E)
    (J : (Matrix (Fin s) (Fin s) (Laur G))ˣ) (hJ : J.val = M.square C)
    (hf : genericScalarOutput J (mapL (algebraMap E D) ∘ u) (mapL (algebraMap E D) ∘ v) ≠ 0) :
    ProductHasOrder (M.output C u v)
      (ordZ (genericScalarOutput J (mapL (algebraMap E D) ∘ u) (mapL (algebraMap E D) ∘ v))) :=
  productHasOrder_of_genericScalar M.split M.constMap M.split_const M.Y M.split_pos M.passive
    (by simp only [Nat.mul_assoc]; omega) C M.TX M.TY M.eX M.eY u v M.active le_rfl M.fixed
    (by simp only [Nat.mul_assoc]; omega) J hJ hf

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ] in
/-- A least attained coefficient rules out the zero base output. -/
theorem ProductHasOrder.base_ne_zero {O : ProductLaurentTables ι κ E hX hY} {a : ℤ}
    (hO : ProductHasOrder O a) : O (.base, .base) ≠ 0 := by
  intro hz
  obtain ⟨i, j, h⟩ := hO.2
  apply h
  rw [hz, Matrix.zero_apply, coeffL_zero]

/-- The fixed base output detects exactly the zero intrinsic scalar. -/
theorem base_zero_iff (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)) (u v : Fin s → Laur E)
    (J : (Matrix (Fin s) (Fin s) (Laur G))ˣ) (hJ : J.val = M.square C) :
    M.output C u v (.base, .base) = 0 ↔
      genericScalarOutput J (mapL (algebraMap E D) ∘ u) (mapL (algebraMap E D) ∘ v) = 0 := by
  constructor
  · intro hz
    by_contra hn
    exact (ProductHasOrder.base_ne_zero (M.hasOrder C u v J hJ hn)) hz
  · intro hz
    exact productLaurOutput_eq_zero_of_generic M.split M.constMap M.split_const M.Y
      M.split_pos M.passive (by simp only [Nat.mul_assoc]; omega) C M.TX M.TY M.eX M.eY u v M.active
      le_rfl M.fixed (by simp only [Nat.mul_assoc]; omega) J hJ hz (.base, .base)

/-- Nonzero base output has a well-defined common least order. -/
theorem exists_hasOrder (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (u v : Fin s → Laur E)
    (hC : IsUnit (M.square C)) (hO : M.output C u v (.base, .base) ≠ 0) :
    ∃ a, ProductHasOrder (M.output C u v) a := by
  obtain ⟨J, hJ⟩ := hC
  exact ⟨_, M.hasOrder C u v J hJ (fun hz => hO ((M.base_zero_iff C u v J hJ).mpr hz))⟩

end ProductScalarModel

end Counting.FixedJoin
