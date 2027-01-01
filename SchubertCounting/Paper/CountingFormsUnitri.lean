module

public import SchubertCounting.Paper.CountingFormsDiagonal
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Order

/-!
# `𝒦` is invertible

The form `𝒦` (`kForm`) is upper unitriangular in the order of the index type: its value at `i`
is `f i` plus blocks `Γ_i Γ_j*` applied to the entries `f j` with `i < j`. Hence `𝒦 - 1` is
nilpotent, and `𝒦` is bijective (`kForm_bijective`), as used for the invertibility of the
differential.
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {h : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [DecidableEq κ]

/-- The block `Γ_i Γ_j*` is additive. -/
theorem diagBlock_add (rows : ι → DiagRow κ R h) (i j : ι) (m m' : Matrix (Fin h) (Fin h) R) :
    diagBlock rows i j (m + m') = diagBlock rows i j m + diagBlock rows i j m' := by
  simp only [diagBlock, diagAct, diagActAdj_single]
  split_ifs <;> simp only [map_add, map_sub, map_zero] <;> abel

/-- The block `Γ_i Γ_j*` vanishes on zero. -/
theorem diagBlock_zero (rows : ι → DiagRow κ R h) (i j : ι) :
    diagBlock rows i j 0 = 0 := by
  simp only [diagBlock, diagAct, diagActAdj_single]
  split_ifs <;> simp

variable [LinearOrder ι]

/-- `𝒦` is additive. -/
theorem kForm_add (rows : ι → DiagRow κ R h) (f g : ι → Matrix (Fin h) (Fin h) R) :
    kForm rows (f + g) = kForm rows f + kForm rows g := by
  funext i
  simp only [kForm, Pi.add_apply, diagBlock_add]
  rw [show (∑ j, if i < j then diagBlock rows i j (f j) + diagBlock rows i j (g j) else 0) =
      ∑ j, ((if i < j then diagBlock rows i j (f j) else 0) +
        if i < j then diagBlock rows i j (g j) else 0) from
    Finset.sum_congr rfl fun j _ => by split_ifs <;> simp, Finset.sum_add_distrib]
  abel

/-- `𝒦` as an additive endomorphism of the lists of blocks. -/
def kEnd (rows : ι → DiagRow κ R h) : AddMonoid.End (ι → Matrix (Fin h) (Fin h) R) where
  toFun := kForm rows
  map_zero' := by funext i; simp [kForm, diagBlock_zero]
  map_add' := kForm_add rows

/-- The number of indices above `i`. -/
def heightAbove (i : ι) : ℕ := (Finset.univ.filter fun j => i < j).card

omit [DecidableEq ι] in
/-- The height decreases strictly upwards. -/
theorem heightAbove_lt {i j : ι} (hij : i < j) : heightAbove j < heightAbove i := by
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hij.trans hx
  · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
    simp at this

omit [DecidableEq ι] in
/-- The height is less than the number of indices. -/
theorem heightAbove_lt_card (i : ι) : heightAbove i < Fintype.card ι := by
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub => ?_⟩
  have := hsub (Finset.mem_univ i)
  simp at this

/-- The strictly upper part `𝒦 - 1`. -/
theorem kEnd_sub_one_apply (rows : ι → DiagRow κ R h) (f : ι → Matrix (Fin h) (Fin h) R)
    (i : ι) : (kEnd rows - 1) f i = ∑ j, if i < j then diagBlock rows i j (f j) else 0 := by
  change kForm rows f i - f i = _
  simp [kForm]

/-- `𝒦 - 1` is nilpotent: its `k`th power vanishes at every index of height below `k`. -/
theorem kEnd_sub_one_pow (rows : ι → DiagRow κ R h) (k : ℕ)
    (f : ι → Matrix (Fin h) (Fin h) R) (i : ι) (hi : heightAbove i < k) :
    ((kEnd rows - 1) ^ k) f i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', AddMonoid.End.coe_mul, Function.comp_apply, kEnd_sub_one_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · rw [ih j (by have := heightAbove_lt hij; omega), diagBlock_zero]
    · rfl

/-- `𝒦 - 1` is nilpotent. -/
theorem isNilpotent_kEnd_sub_one (rows : ι → DiagRow κ R h) :
    IsNilpotent (kEnd rows - 1) := by
  refine ⟨Fintype.card ι, ?_⟩
  ext f i : 2
  exact kEnd_sub_one_pow rows _ f i (heightAbove_lt_card i)

/-- **`𝒦` is invertible**, being unitriangular. -/
theorem kForm_bijective (rows : ι → DiagRow κ R h) : Function.Bijective (kForm rows) := by
  have hu : IsUnit (kEnd rows) := by
    simpa using (isNilpotent_kEnd_sub_one rows).isUnit_one_add
  obtain ⟨u, hu⟩ := hu
  have hl : ∀ f, u.inv (kForm rows f) = f := fun f => by
    have := DFunLike.congr_fun u.inv_val f
    rwa [AddMonoid.End.coe_mul, Function.comp_apply, hu, AddMonoid.End.coe_one] at this
  have hr : ∀ g, kForm rows (u.inv g) = g := fun g => by
    have := DFunLike.congr_fun u.val_inv g
    rwa [AddMonoid.End.coe_mul, Function.comp_apply, hu, AddMonoid.End.coe_one] at this
  exact ⟨fun f g e => by rw [← hl f, ← hl g, e], fun g => ⟨_, hr g⟩⟩

end Counting
