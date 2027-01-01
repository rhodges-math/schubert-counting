module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import SchubertCounting.Paper.CountingSpanValue
public import Batteries.Data.List.Count
public import Init.Data.Repr
public import Lean.Compiler.IR.CompilerM
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-! # The value group of a field generated at independent values -/

@[expose] public section

namespace Counting

open MvPolynomial

variable {k K Γ V : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [AddCommGroup V]

/-- The additive values of the units of an intermediate field. -/
def fieldValueMap (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (F : IntermediateField k K) : Additive Fˣ →+ V where
  toFun u := ψ (val0 ν ((u.toMul.val : F) : K))
  map_zero' := by change ψ (val0 ν (1 : K)) = 0; rw [val0_one, map_zero]
  map_add' u v := by
    have hu : ((u.toMul.val : F) : K) ≠ 0 := fun h => u.toMul.ne_zero (Subtype.ext h)
    have hv : ((v.toMul.val : F) : K) ≠ 0 := fun h => v.toMul.ne_zero (Subtype.ext h)
    change ψ (val0 ν (((u.toMul.val : F) : K) * ((v.toMul.val : F) : K))) = _
    rw [val0_mul ν hu hv, map_add]

/-- The lattice of finite values realized by elements of an intermediate field. -/
def fieldValueLattice (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (F : IntermediateField k K) : AddSubgroup V :=
  (fieldValueMap ν ψ F).range

/-- Lattice membership means that the value comes from a nonzero element of the field. -/
theorem mem_fieldValueLattice (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (F : IntermediateField k K) (a : V) :
    a ∈ fieldValueLattice ν ψ F ↔ ∃ x : K, x ∈ F ∧ x ≠ 0 ∧ ψ (val0 ν x) = a := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u.toMul.val.val, u.toMul.val.property,
      fun h => u.toMul.ne_zero (Subtype.ext h), hu⟩
  · rintro ⟨x, hF, hx, rfl⟩
    exact ⟨Additive.ofMul (Units.mk0 (⟨x, hF⟩ : F)
      (fun h => hx (congrArg Subtype.val h))), rfl⟩

omit [Field k] [Algebra k K] in
/-- Finite weights of a product add. -/
private theorem finite_value_prod {ι : Type*} (ν : AddValuation K (WithTop Γ))
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    val0 ν (∏ i ∈ s, f i) = ∑ i ∈ s, val0 ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      val0_mul ν (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

omit [Field k] [Algebra k K] in
/-- A finite weight scales by the exponent of a power. -/
private theorem finite_value_pow (ν : AddValuation K (WithTop Γ)) {x : K}
    (hx : x ≠ 0) (a : ℕ) : val0 ν (x ^ a) = a • val0 ν x := by
  apply WithTop.coe_inj.mp
  rw [coe_val0 ν (pow_ne_zero a hx), AddValuation.map_pow, ← coe_val0 ν hx, WithTop.coe_nsmul]

variable {ι : Type*} [Fintype ι] [Module ℚ V]

/-- Polynomial evaluation at independent values has the weight of a supported monomial. -/
theorem exists_aeval_monomial_value (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    {x : ι → K} (hx : ∀ i, x i ≠ 0) (hi : LinearIndependent ℚ (fun i => ψ (val0 ν (x i))))
    {P : MvPolynomial ι k} (hP : P ≠ 0) :
    ∃ a ∈ P.support, aeval x P ≠ 0 ∧
      val0 ν (aeval x P) = (∑ i, a i • val0 ν (x i)) ∧
      ∀ m ∈ P.support, m ≠ a → (∑ i, a i • val0 ν (x i)) < ∑ i, m i • val0 ν (x i) := by
  classical
  let f := fun a : ι →₀ ℕ => algebraMap k K (P.coeff a) * ∏ i, x i ^ a i
  have hEval : aeval x P = ∑ a ∈ P.support, f a := by
    rw [aeval_def, eval₂_eq']
  have hf {a : ι →₀ ℕ} (ha : a ∈ P.support) : f a ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (algebraMap k K).injective).mpr (mem_support_iff.mp ha))
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i))
  have hW {a : ι →₀ ℕ} (ha : a ∈ P.support) :
      val0 ν (f a) = ∑ i, a i • val0 ν (x i) := by
    have hC : val0 ν (algebraMap k K (P.coeff a)) = 0 := by
      rw [val0, hConst _ (mem_support_iff.mp ha)]
      rfl
    rw [show f a = algebraMap k K (P.coeff a) * ∏ i, x i ^ a i from rfl,
      val0_mul ν ((map_ne_zero_iff _ (algebraMap k K).injective).mpr (mem_support_iff.mp ha))
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)), hC, zero_add,
      finite_value_prod ν _ _ (fun i _ => pow_ne_zero _ (hx i))]
    exact Finset.sum_congr rfl fun i _ => finite_value_pow ν (hx i) _
  have hFin : P.support.Nonempty := Finset.ne_empty_iff_nonempty.mp (by
    rwa [Ne, support_eq_empty])
  obtain ⟨a, ha, hMin⟩ := Finset.exists_mem_eq_inf' hFin (fun a => ν (f a))
  have hLt (m : ι →₀ ℕ) (hm : m ∈ P.support \ {a}) : ν (f a) < ν (f m) := by
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hm
    apply lt_of_le_of_ne (hMin.symm.trans_le (Finset.inf'_le _ hm.1))
    intro he
    rw [← coe_val0 ν (hf ha), ← coe_val0 ν (hf hm.1), WithTop.coe_inj, hW ha, hW hm.1] at he
    have hs := congrArg ψ he
    simp only [map_sum, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at hs
    have hzero : ∑ i, ((a i : ℚ) - m i) • ψ (val0 ν (x i)) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hs
    have hcoeff := Fintype.linearIndependent_iff.mp hi _ hzero
    exact hm.2 (Finsupp.ext fun i => by exact_mod_cast (sub_eq_zero.mp (hcoeff i)).symm)
  have hv : ν (aeval x P) = ν (f a) := by
    rw [hEval]
    exact (AddValuation.toValuation ν).map_sum_eq_of_lt ha hLt
  have hn := ν.ne_top_iff.mp (hv.trans_ne (ν.ne_top_iff.mpr (hf ha)))
  have hVal : val0 ν (aeval x P) = val0 ν (f a) :=
    WithTop.coe_inj.mp ((coe_val0 ν hn).trans (hv.trans (coe_val0 ν (hf ha)).symm))
  refine ⟨a, ha, hn, hVal.trans (hW ha), fun m hm hma => ?_⟩
  have h := hLt m (Finset.mem_sdiff.mpr ⟨hm, fun h => hma (Finset.mem_singleton.mp h)⟩)
  rw [← coe_val0 ν (hf ha), ← coe_val0 ν (hf hm), WithTop.coe_lt_coe, hW ha, hW hm] at h
  exact h

/-- The values of the rational field generated by independently valued coordinates are their
integer span. -/
theorem fieldValueLattice_adjoin (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    {x : ι → K} (hx : ∀ i, x i ≠ 0) (hi : LinearIndependent ℚ (fun i => ψ (val0 ν (x i)))) :
    fieldValueLattice ν ψ (IntermediateField.adjoin k (Set.range x)) =
      AddSubgroup.closure (Set.range fun i => ψ (val0 ν (x i))) := by
  let S := AddSubgroup.closure (Set.range fun i => ψ (val0 ν (x i)))
  let F := IntermediateField.adjoin k (Set.range x)
  apply le_antisymm
  · intro a ha
    obtain ⟨y, hyF, hy, rfl⟩ := (mem_fieldValueLattice ν ψ F a).mp ha
    obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_range_iff k x y).mp hyF
    have hp : aeval x P ≠ 0 := fun h => hy (by simp [hPQ, h])
    have hq : aeval x Q ≠ 0 := fun h => hy (by simp [hPQ, h])
    have hP : P ≠ 0 := fun h => hp (by simp [h])
    have hQ : Q ≠ 0 := fun h => hq (by simp [h])
    obtain ⟨p, -, -, hpv, -⟩ := exists_aeval_monomial_value ν ψ hConst hx hi hP
    obtain ⟨q, -, -, hqv, -⟩ := exists_aeval_monomial_value ν ψ hConst hx hi hQ
    rw [hPQ, div_eq_mul_inv, val0_mul ν hp (inv_ne_zero hq), val0_inv ν hq,
      map_add, map_neg, ← sub_eq_add_neg, hpv, hqv, map_sum, map_sum]
    simp only [map_nsmul]
    have hmem (a : ι →₀ ℕ) : ∑ i, a i • ψ (val0 ν (x i)) ∈ S :=
      S.sum_mem fun i _ => S.nsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _
    exact S.sub_mem (hmem p) (hmem q)
  · apply (AddSubgroup.closure_le (fieldValueLattice ν ψ F)).mpr
    rintro _ ⟨i, rfl⟩
    refine (mem_fieldValueLattice ν ψ F _).mpr ⟨x i, ?_, hx i, rfl⟩
    exact IntermediateField.subset_adjoin k _ (Set.mem_range_self i)

end Counting
