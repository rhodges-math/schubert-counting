module

public import SchubertCounting.Paper.CountingDigitsInterior
public import SchubertCounting.Paper.CountingRankSecondMain

/-!
# Interior tests on window bases

The lower inclusion of the interior condition `π^{l-1}𝒪^s ⊆ V ⊆ π^{1-l}𝒪^s` asks for the
coordinate vectors in the highest degree
of the window. The upper inclusion asks that every basis column vanish in its lowest degree.
-/

@[expose] public section

namespace Counting.OptFP

open SkewFields Matrix

variable {D : Type} [DivisionRing D] {s l : ℕ}

/-- The least degree slot of a nonempty symmetric window. -/
def firstSlot (hl : 0 < l) : Fin (2 * l) := ⟨0, by omega⟩

/-- The greatest degree slot of a nonempty symmetric window. -/
def lastSlot (hl : 0 < l) : Fin (2 * l) := ⟨2 * l - 1, by omega⟩

private theorem winVec_top (hl : 0 < l) (i : Fin s) :
    winVec l (fun j : Fin s => if j = i then (piPow ((l : ℤ) - 1) : Laur D) else 0) =
      Pi.single (i, lastSlot hl) 1 := by
  ext ⟨j, t⟩
  rw [winVec_apply]
  have ht : (t : ℤ) - l = (l : ℤ) - 1 ↔ t = lastSlot hl := by
    rw [Fin.ext_iff]
    have : (lastSlot hl).val = 2 * l - 1 := rfl
    omega
  by_cases hj : j = i
  · subst j
    simp [coeffL_piPow, ht, Pi.single_apply]
  · simp [hj, coeffL_zero]

/-- The window contains the highest coordinate vectors and has no lowest coefficients
exactly when its lifted lattice passes the interior test. -/
theorem interior_winPre_iff (hl : 0 < l) (X : Submodule Dᵐᵒᵖ (Win D s l)) :
    IsInterior l (winPre l X) ↔
      (∀ i : Fin s, Pi.single (i, lastSlot hl) 1 ∈ X) ∧
      ∀ z ∈ X, ∀ i : Fin s, z (i, firstSlot hl) = 0 := by
  constructor
  · rintro ⟨hLower, hUpper⟩
    constructor
    · intro i
      let x := fun j : Fin s => if j = i then (piPow ((l : ℤ) - 1) : Laur D) else 0
      have hx : x ∈ piLat s ((l : ℤ) - 1) := by
        refine mem_piLat.2 fun j t ht => ?_
        by_cases h : j = i
        · simp [x, h, coeffL_piPow, ht.ne]
        · simp [x, h, coeffL_zero]
      rw [← winVec_top hl i]
      exact (hLower hx).2
    · intro z hz i
      obtain ⟨he, he'⟩ := winVec_winLift l z
      have h := mem_piLat.1 (hUpper ⟨he', he.symm ▸ hz⟩) i (-(l : ℤ)) (by omega)
      rw [← he, winVec_apply]
      simpa [firstSlot] using h
  · rintro ⟨hLower, hUpper⟩
    constructor
    · intro x hx
      have hx' := mem_piLat.1 hx
      refine ⟨mem_piLat.2 fun i t ht => hx' i t (by omega), ?_⟩
      have e : winVec l x = ∑ i : Fin s, MulOpposite.op (coeffL (x i) ((l : ℤ) - 1)) •
          (Pi.single (i, lastSlot hl) 1 : Win D s l) := by
        ext ⟨i, t⟩
        simp only [winVec_apply, Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op]
        rw [Finset.sum_eq_single i]
        · by_cases ht : t = lastSlot hl
          · subst t
            simp only [Pi.single_eq_same, one_mul]
            congr 1
            show ((2 * l - 1 : ℕ) : ℤ) - l = (l : ℤ) - 1
            omega
          · have ht' : (t : ℤ) - l < (l : ℤ) - 1 := by
              have htne : t.val ≠ 2 * l - 1 := fun e => ht (Fin.ext e)
              have := t.isLt
              omega
            rw [hx' i _ ht', Pi.single_eq_of_ne (fun e => ht (congrArg Prod.snd e)), zero_mul]
        · intro j _ hj
          rw [Pi.single_eq_of_ne (fun e => hj (congrArg Prod.fst e).symm), zero_mul]
        · simp
      rw [e]
      exact Submodule.sum_mem _ fun i _ => X.smul_mem _ (hLower i)
    · rintro x ⟨hx, hz⟩
      refine mem_piLat.2 fun i t ht => ?_
      by_cases h : t < -(l : ℤ)
      · exact mem_piLat.1 hx i _ h
      · have he : t = -(l : ℤ) := by omega
        have hv := hUpper (winVec l x) hz i
        rw [winVec_apply] at hv
        simpa only [he, firstSlot, Fin.val_mk, Nat.cast_zero, zero_sub] using hv

/-- On a column span the upper interior inclusion is the entrywise zero test on the
lowest-degree rows. -/
theorem interior_range_iff {J : Type*} [Fintype J] (hl : 0 < l)
    (B : Matrix (Fin s × Fin (2 * l)) J D) :
    IsInterior l (winPre l (LinearMap.range (mulVecRight B))) ↔
      (∀ i : Fin s, Pi.single (i, lastSlot hl) 1 ∈ LinearMap.range (mulVecRight B)) ∧
      ∀ (i : Fin s) (j : J), B (i, firstSlot hl) j = 0 := by
  classical
  rw [interior_winPre_iff hl]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h i j
    have he : B *ᵥ Pi.single j 1 = B.col j := Matrix.mulVec_single_one B j
    have hm : B.col j ∈ LinearMap.range (mulVecRight B) := ⟨_, he⟩
    exact h (B.col j) hm i
  · rintro h z ⟨x, rfl⟩ i
    simp [mulVecRight_apply, Matrix.mulVec, dotProduct, h]

end Counting.OptFP
