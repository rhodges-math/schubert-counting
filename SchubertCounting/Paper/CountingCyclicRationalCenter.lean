module

public import SchubertCounting.Paper.CountingCyclicRationalModel
public import Mathlib.GroupTheory.GroupAction.FixedPoints

/-! # The center and split coordinates of the rational cyclic model -/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable (k : Type*) [Field k] (m : ℕ)

local notation "L" => RationalVarField k (Fin (m + 1))
local notation "K" => RationalRotationFixed k m
local notation "D" => RationalCyclicDivision k m
local notation "c" => Fin (m + 1)
local notation "BIdx" => (Fin (m + 1) × Fin (m + 1))
local notation "σ" => rationalFixedRotation k m
local notation "Φ" => rationalCyclicSplit k m

/-- Every split matrix is a unique linear combination of the split wrapped basis. -/
theorem existsUnique_rationalCyclic_splitCoords (A : Matrix c c (Laur L)) :
    ∃! a : BIdx → Laur L,
      A = ∑ j, a j • Φ (rationalCyclicBasisEntry k m j) := by
  classical
  obtain ⟨Q, hQ⟩ := rationalCyclic_splitBasis_isUnit k m
  let f : BIdx → Laur L := fun i => A i.1 i.2
  let a := (Q.inv : Matrix BIdx BIdx (Laur L)) *ᵥ f
  have h (t : BIdx → Laur L) :
      A = ∑ j, t j • Φ (rationalCyclicBasisEntry k m j) ↔ Q.val *ᵥ t = f := by
    have he (i : BIdx) : (Q.val *ᵥ t) i =
        (∑ j, t j • Φ (rationalCyclicBasisEntry k m j)) i.1 i.2 := by
      rw [hQ, Matrix.mulVec, dotProduct, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    constructor
    · intro ht
      funext i
      rw [he, ← ht]
    · intro ht
      exact Matrix.ext fun i j => (congrFun ht (i, j)).symm.trans (he (i, j))
  refine ⟨a, (h a).mpr ?_, fun t ht => ?_⟩
  · rw [show a = Q.inv *ᵥ f from rfl, Matrix.mulVec_mulVec, Q.val_inv, one_mulVec]
  · have he := congrArg (Q.inv *ᵥ ·) ((h t).mp ht)
    rwa [Matrix.mulVec_mulVec, Q.inv_val, one_mulVec] at he

private theorem rationalFixed_mem_of_inv (x : L) (hx : σ⁻¹ x = x) : x ∈ K := by
  have h := congrArg σ hx
  change σ ((rationalFixedRotation k m).symm x) = σ x at h
  rw [AlgEquiv.apply_symm_apply, rationalFixedRotation_apply] at h
  change ∀ g : Subgroup.zpowers (rationalRotation k m), g.val x = x
  intro g
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp g.property
  rw [← hj]
  exact MulAction.mem_fixedBy_zpow (show x ∈ MulAction.fixedBy L (rationalRotation k m) from h.symm)
      j

private theorem laur_lift_of_rotation_fixed (t : Laur L)
    (ht : cycMap (scalarCyclicRho σ) t = t) :
    ∃ q : Laur K, laurBaseMap q = t := by
  have hf (i : Multiplicative ℤ) : t.coeff i ∈ K :=
    rationalFixed_mem_of_inv k m _ (congrArg (fun r : Laur L => r.coeff i) ht)
  let q : Laur K :=
    ⟨fun i => ⟨t.coeff i, hf i⟩, t.isPWO_support.mono fun i hi hz => hi (Subtype.ext hz)⟩
  exact ⟨q, MNSeries.ext (funext fun _ => rfl)⟩

/-- The center is precisely the embedded Laurent field of the fixed constants. -/
theorem rationalCyclic_center :
    Set.center D = Set.range (scalarLaurCyclicHom (m := m) σ) := by
  ext x
  constructor
  · intro hx
    rw [Semigroup.mem_center_iff] at hx
    have hsplit : Φ x ∈ Set.center (Matrix c c (Laur L)) := by
      rw [Semigroup.mem_center_iff]
      intro A
      obtain ⟨a, hA, _⟩ := existsUnique_rationalCyclic_splitCoords k m A
      rw [hA, Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      let B := Φ (rationalCyclicBasisEntry k m j)
      have hc : B * Φ x = Φ x * B := by
        simpa only [map_mul] using congrArg Φ (hx (rationalCyclicBasisEntry k m j))
      exact (Matrix.smul_mul (a j) B (Φ x)).trans
        ((congrArg (a j • ·) hc).trans (Matrix.mul_smul (Φ x) (a j) B).symm)
    rw [Matrix.center_eq_range] at hsplit
    obtain ⟨t, ht⟩ := hsplit
    have hr : cycZ L m * Matrix.scalar c t =
        (Matrix.scalar c t).map (cycMap (scalarCyclicRho σ)) * cycZ L m := by
      rw [ht]
      exact x.property
    have he := congrArg (fun A : Matrix c c (Laur L) => A 0 (Fin.last m)) hr
    change (cycZ L m * Matrix.scalar c t) 0 (Fin.last m) =
      ((Matrix.scalar c t).map (cycMap (scalarCyclicRho σ)) * cycZ L m) 0 (Fin.last m) at he
    rw [cycZ_mul_apply, mul_cycZ_apply, ite_eq_left rfl, ite_eq_left rfl,
      (sub_one_eq_last_iff 0).mpr rfl, Fin.last_add_one, Matrix.map_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at he
    have hfix : cycMap (scalarCyclicRho σ) t = t :=
      (mul_right_cancel₀ piPow_one_ne_zero ((mul_comm t (piPow 1)).trans he)).symm
    obtain ⟨q, hq⟩ := laur_lift_of_rotation_fixed k m t hfix
    refine ⟨q, rationalCyclicSplit_injective k m ?_⟩
    change Matrix.scalar c (laurBaseMap q) = Φ x
    rw [hq, ht]
  · rintro ⟨q, rfl⟩
    rw [Semigroup.mem_center_iff]
    intro y
    exact (Algebra.commutes (R := Laur K) (A := D) q y).symm

end Counting
