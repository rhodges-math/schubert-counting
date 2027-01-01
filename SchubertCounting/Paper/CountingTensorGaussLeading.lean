module

public import SchubertCounting.Paper.CountingGaussTransferSeriesVal
public import SchubertCounting.SkewFields.WordsGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Lean.Compiler.IR.CompilerM
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-! # Determinant value at a full leading coefficient

A scalar shift makes a matrix integral. If its leading coefficient is full,
the reduction of the shifted determinant is nonzero. The determinant value
then equals the entry value times the matrix size.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix Multiplicative

noncomputable section

variable {Γ K n : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field K] [Fintype n] [DecidableEq n]

local notation "L" => MNSeries (Multiplicative Γ) K

/-- The series ring `MNSeries (Multiplicative Γ) K` over a field `K`, as a commutative ring. -/
abbrev seriesCommRing (Γ K : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field K] : CommRing (MNSeries (Multiplicative Γ) K) :=
  { (inferInstance : Ring (MNSeries (Multiplicative Γ) K)) with
    mul_comm := MNSeries.mul_comm_of_comm }

private def integralSeries : Subring L where
  carrier := {f : L | (0 : WithTop Γ) ≤ leadingVal f}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change (0 : WithTop Γ) ≤ leadingVal f at hf
    change (0 : WithTop Γ) ≤ leadingVal g at hg
    change (0 : WithTop Γ) ≤ leadingVal (f + g)
    exact (le_min hf hg).trans (leadingVal.map_add _ _)
  mul_mem' := by
    intro f g hf hg
    change (0 : WithTop Γ) ≤ leadingVal f at hf
    change (0 : WithTop Γ) ≤ leadingVal g at hg
    change (0 : WithTop Γ) ≤ leadingVal (f * g)
    rw [leadingVal.map_mul]
    exact add_nonneg hf hg
  neg_mem' := by
    intro f hf
    change (0 : WithTop Γ) ≤ leadingVal f at hf
    change (0 : WithTop Γ) ≤ leadingVal (-f)
    rwa [leadingVal.map_neg]

/-- The coefficients below a lower bound on the leading value vanish. -/
theorem coeff_vanish_below {z : Γ} {f : L} (hf : (z : WithTop Γ) ≤ leadingVal f)
    {g : Multiplicative Γ} (hg : g.toAdd < z) : f.coeff g = 0 := by
  by_contra h
  have hn : f ≠ 0 := fun e => h (by simp [e])
  rw [leadingVal_apply_of_ne hn, WithTop.coe_le_coe] at hf
  exact (not_lt_of_ge (hf.trans (Multiplicative.toAdd_le.mpr (order_le h)))) hg

private def integralReduction : integralSeries (Γ := Γ) (K := K) →+* K where
  toFun f := f.1.coeff 1
  map_zero' := rfl
  map_one' := by simp [coeff_one]
  map_add' _ _ := rfl
  map_mul' f g := by
    change (f.1 * g.1).coeff 1 = f.1.coeff 1 * g.1.coeff 1
    rw [coeff_mul, finsum_eq_single _ 1]
    · simp
    · intro j hj
      rcases lt_or_gt_of_ne hj with h | h
      · have hf : (0 : WithTop Γ) ≤ leadingVal f.1 := f.2
        rw [coeff_vanish_below hf (show j.toAdd < 0 from h), zero_mul]
      · have h' : (j⁻¹ * 1).toAdd < (0 : Γ) := by
          change -j.toAdd + 0 < 0
          have hp : 0 < j.toAdd := h
          simpa only [add_zero] using neg_lt_zero.mpr hp
        have hg : (0 : WithTop Γ) ≤ leadingVal g.1 := g.2
        rw [coeff_vanish_below hg h', mul_zero]

/-- The ordinary determinant of a matrix of central series. -/
def centralSeriesDet (M : Matrix n n L) : L :=
  @Matrix.det n _ _ _ (seriesCommRing Γ K) M

private theorem leadingVal_det_of_integral {M : Matrix n n L}
    (hM : ∀ i j, 0 ≤ leadingVal (M i j))
    (hR : IsUnit (M.map (fun f : L => f.coeff 1))) :
    leadingVal (centralSeriesDet M) = 0 := by
  let _ : CommRing L := seriesCommRing Γ K
  let S : Subring L := integralSeries
  let A : Matrix n n S := fun i j => ⟨M i j, hM i j⟩
  have he : M = A.map S.subtype := rfl
  have hdet : centralSeriesDet M = (A.det : L) := by
    change M.det = _
    rw [he, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hRed : integralReduction A.det = (M.map (fun f : L => f.coeff 1)).det := by
    rw [RingHom.map_det]
    rfl
  have h0 : (centralSeriesDet M).coeff 1 ≠ 0 := by
    rw [hdet]
    change integralReduction A.det ≠ 0
    rw [hRed]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hR).ne_zero
  have hn : centralSeriesDet M ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  refine le_antisymm ?_ (by rw [hdet]; exact A.det.2)
  rw [leadingVal_apply_of_ne hn]
  exact WithTop.coe_le_coe.mpr (Multiplicative.toAdd_le.mpr (order_le h0))

omit [Fintype n] [DecidableEq n] in
private theorem leadingVal_monomial (z : Γ) :
    leadingVal (MNSeries.of (ofAdd z) : L) = z := by
  have h : (MNSeries.of (ofAdd z) : L).coeff (ofAdd z) ≠ 0 := by simp [MNSeries.of_apply]
  have hn : (MNSeries.of (ofAdd z) : L) ≠ 0 := fun h0 => h (by rw [h0, coeff_zero])
  rw [leadingVal_apply_of_ne hn]
  have he : (MNSeries.of (ofAdd z) : L).order = ofAdd z := by
    apply le_antisymm (order_le h)
    by_contra hout
    have hne : (MNSeries.of (ofAdd z) : L).order ≠ ofAdd z := ne_of_lt (lt_of_not_ge hout)
    exact order_mem_support hn (by
      rw [MNSeries.of_apply]
      exact coeff_single_of_ne 1 hne)
  rw [he]
  rfl

/-- A matrix whose entries have value at least z and whose coefficient at z is full has
determinant value equal to its size times z. -/
theorem leadingVal_centralSeriesDet_of_full (M : Matrix n n L) (z : Γ)
    (hM : ∀ i j, (z : WithTop Γ) ≤ leadingVal (M i j))
    (hR : IsUnit (M.map (fun f : L => f.coeff (ofAdd z)))) :
    leadingVal (centralSeriesDet M) = (Fintype.card n • z : Γ) := by
  let _ : CommRing L := seriesCommRing Γ K
  let t : L := MNSeries.of (ofAdd z)
  let s : L := MNSeries.of (ofAdd (-z))
  let B := s • M
  have hB (i j : n) : 0 ≤ leadingVal (B i j) := by
    change 0 ≤ leadingVal (s * M i j)
    rw [leadingVal.map_mul, leadingVal_monomial]
    simpa only [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero] using
      add_le_add (le_refl ((-z : Γ) : WithTop Γ)) (hM i j)
  have hB₀ : B.map (fun f : L => f.coeff 1) = M.map (fun f : L => f.coeff (ofAdd z)) := by
    refine Matrix.ext fun i j => ?_
    change (s * M i j).coeff 1 = _
    rw [MNSeries.coeff_of_mul]
    simp [← ofAdd_neg]
  have hv : leadingVal (centralSeriesDet B) = 0 :=
    leadingVal_det_of_integral hB (hB₀.symm ▸ hR)
  have ht : t * s = 1 := by
    change MNSeries.of (ofAdd z) * MNSeries.of (ofAdd (-z)) = _
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  have hMB : M = t • B := by
    refine Matrix.ext fun i j => ?_
    change M i j = t * (s * M i j)
    rw [← mul_assoc, ht, one_mul]
  have hdet : centralSeriesDet M = t ^ (Fintype.card n) * centralSeriesDet B := by
    change M.det = t ^ Fintype.card n * B.det
    conv_lhs => rw [hMB]
    exact Matrix.det_smul B t
  rw [hdet, leadingVal.map_mul, leadingVal.map_pow, hv, add_zero, leadingVal_monomial,
    ← WithTop.coe_nsmul]

end

end Counting.GaussSeries
