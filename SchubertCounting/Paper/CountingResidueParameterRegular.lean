module

public import Mathlib.RingTheory.Depth.Rees
public import SchubertCounting.Paper.CountingResidueRegularGenerator
public import Init.Data.Repr
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.ComposableArrows
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Topology.WithTopology

/-! # A regular sequence among prescribed local generators -/

@[expose] public section

namespace Counting

open CategoryTheory Abelian IsLocalRing Module RingTheory.Sequence

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private theorem regular_replace_head {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {r g : R} {rs : List R} (hr : r ∈ maximalIdeal R)
    (hTail : ∀ x ∈ rs, x ∈ maximalIdeal R) (hDiff : g - r ∈ Ideal.ofList rs)
    (h : IsWeaklyRegular M (g :: rs)) : IsWeaklyRegular M (r :: rs) := by
  let I := Ideal.ofList rs
  have hI : I ≤ maximalIdeal R := Ideal.span_le.mpr hTail
  have hg : g ∈ maximalIdeal R := by
    rw [show g = r + (g - r) by abel]
    exact Ideal.add_mem _ hr (hI hDiff)
  have perm (a : R) : List.Perm (a :: rs) (rs ++ [a]) := by
    simpa only [List.singleton_append] using (List.perm_append_comm (l₁ := [a]) (l₂ := rs))
  have hw := IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal h (perm g)
    (fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hg) (hTail x))
  let Q := M ⧸ (I • (⊤ : Submodule R M))
  obtain ⟨hRs, hLast⟩ := (isWeaklyRegular_append_iff M rs [g]).mp hw
  have hgQ : IsSMulRegular Q g := (isWeaklyRegular_singleton_iff Q g).mp hLast
  have hz (x : Q) : (g - r) • x = 0 := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_smul hDiff (Submodule.mem_top : y ∈ ⊤))
  have he (x : Q) : g • x = r • x := sub_eq_zero.mp (by rw [← sub_smul]; exact hz x)
  have hrQ : IsSMulRegular Q r := fun _ _ heq => hgQ (by simpa only [he] using heq)
  have hEnd : IsWeaklyRegular M (rs ++ [r]) :=
    (isWeaklyRegular_append_iff M rs [r]).mpr ⟨hRs, (isWeaklyRegular_singleton_iff Q r).mpr hrQ⟩
  exact IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hEnd (perm r).symm
    (fun x hx => (List.mem_append.mp hx).elim (hTail x)
      (fun e => (List.mem_singleton.mp e).symm ▸ hr))

/-- If a local ideal admits a regular sequence of the same length as a given list of
generators, then the given generators are themselves a regular sequence. The Ext
vanishing form also applies after taking successive module quotients. -/
theorem given_generators_regular_of_ext (k : Type*) [Field k] [Infinite k] [Algebra k R]
    (I : Ideal R) (M : ModuleCat.{u} R)
    [Module.Finite R M] [Nontrivial M] (rs : List R)
    (hMax : ∀ r ∈ rs, r ∈ maximalIdeal R)
    (hI : I ≤ Ideal.ofList rs ⊔ Module.annihilator R M)
    (hExt : ∀ i < rs.length, Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) M i)) :
    IsRegular M rs := by
  induction rs generalizing M with
  | nil => exact IsRegular.nil R M
  | cons r rs ih =>
    let N := ModuleCat.of R (R ⧸ I)
    have hn : Subsingleton (Ext N M 0) := hExt 0 (by simp)
    let _ : Subsingleton (N ⟶ M) := Ext.addEquiv₀.subsingleton_congr.mp hn
    let _ : Subsingleton (N →ₗ[R] M) := ModuleCat.homAddEquiv.symm.subsingleton
    obtain ⟨x, hx, hxReg⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp
      (show Subsingleton (N →ₗ[R] M) from inferInstance)
    change x ∈ Module.annihilator R (R ⧸ I) at hx
    rw [Ideal.annihilator_quotient] at hx
    have hAvoid (p : Ideal R) (hp : p ∈ associatedPrimes R M) : ∃ y ∈ r :: rs, y ∉ p := by
      by_contra! hp'
      have hpAnn : Module.annihilator R M ≤ p :=
        Submodule.annihilator_top.symm.le.trans hp.annihilator_le
      have hpI := hI.trans (sup_le (Ideal.span_le.mpr hp') hpAnn)
      have hx' : x ∈ ⋃ p ∈ associatedPrimes R M, p := Set.mem_iUnion₂.mpr ⟨p, hp, hpI hx⟩
      rw [biUnion_associatedPrimes_eq_compl_regular R M] at hx'
      exact hx' (show x ∈ {r : R | IsSMulRegular M r} from hxReg)
    obtain ⟨g, hDiff, hgReg⟩ := exists_regular_generator_mod_tail (M := M) k r rs hAvoid
    have hr := hMax r (List.mem_cons_self ..)
    have hTail (x : R) (hx : x ∈ rs) : x ∈ maximalIdeal R := hMax x (List.mem_cons_of_mem _ hx)
    have hg : g ∈ maximalIdeal R := by
      rw [show g = r + (g - r) by abel]
      exact Ideal.add_mem _ hr ((Ideal.span_le.mpr fun x hx => hTail x hx) hDiff)
    let Q := ModuleCat.of R (QuotSMulTop g M)
    let _ : Nontrivial Q := nontrivial_quotSMulTop_of_mem_maximalIdeal M hg
    have hNew : I ≤ Ideal.ofList rs ⊔ Module.annihilator R Q := by
      let J := Ideal.ofList rs ⊔ Module.annihilator R Q
      have ha : Module.annihilator R M ≤ Module.annihilator R Q :=
        LinearMap.annihilator_le_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
      have hLeft : Ideal.ofList rs ≤ J := le_sup_left
      have hRight : Module.annihilator R Q ≤ J := le_sup_right
      have hg' : g ∈ J := hRight (QuotSMulTop.mem_annihilator M g)
      have hr' : r ∈ J := by
        have hr' := J.sub_mem hg' (hLeft hDiff)
        rwa [sub_sub_cancel] at hr'
      have hGen : Ideal.ofList (r :: rs) ≤ J := Ideal.span_le.mpr fun x hx =>
        (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hr') (fun h => hLeft (Ideal.subset_span h))
      exact hI.trans (sup_le hGen (ha.trans le_sup_right))
    have hExt' (i : ℕ) (hi : i < rs.length) : Subsingleton (Ext N Q i) := by
      have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hExt i (by simp; omega))
      have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hExt (i + 1) (by simp; omega))
      exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
        ((Ext.covariant_sequence_exact₃' N hgReg.smulShortComplex_shortExact) i (i + 1) rfl)
        (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
    have hRest := ih Q hTail hNew hExt'
    have h' :=
      regular_replace_head hr hTail hDiff (IsWeaklyRegular.cons hgReg hRest.toIsWeaklyRegular)
    exact IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal M hMax h'

/-- An ideal generated by d given elements in a Noetherian local algebra and
containing a regular sequence of length d is cut out by a regular sequence in
those given generators. -/
theorem generators_regular_of_regular_sequence (k : Type*) [Field k] [Infinite k]
    [Algebra k R] (rs witness : List R)
    (hMax : ∀ r ∈ rs, r ∈ maximalIdeal R)
    (hLength : witness.length = rs.length)
    (hMem : ∀ r ∈ witness, r ∈ Ideal.ofList rs)
    (hRegular : IsRegular R witness) :
    IsRegular R rs := by
  let I := Ideal.ofList rs
  let M := ModuleCat.of R R
  let N := ModuleCat.of R (R ⧸ I)
  have hLt : I • (⊤ : Submodule R M) < ⊤ := by
    have hI : I ≤ maximalIdeal R := Ideal.span_le.mpr hMax
    exact (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (hI.trans (maximalIdeal_le_jacobson _))).symm.lt_top
  have hSupport : Module.support R N ⊆ PrimeSpectrum.zeroLocus I := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have hExt := ModuleCat.subsingleton_ext_of_exists_isRegular I N hSupport M hLt
    witness hMem hRegular
  exact given_generators_regular_of_ext k I M rs hMax le_sup_left
    (fun i hi => hExt i (hi.trans_eq hLength.symm))

end Counting
