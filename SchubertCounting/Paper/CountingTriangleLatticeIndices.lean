module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import SchubertCounting.Paper.CountingTriangleLatticePresentation
public import SchubertCounting.Paper.CountingValueLatticeFamilies

/-! # Equality of the two indices in the join of the target and triangle lattices -/

@[expose] public section

namespace Counting

open Matrix Module
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private theorem rat_span_eq_of_closure_eq {s t : Set V}
    (h : AddSubgroup.closure s = AddSubgroup.closure t) :
    Submodule.span ℚ s = Submodule.span ℚ t := by
  have h' : (Submodule.span ℤ s : Set V) = (Submodule.span ℤ t : Set V) := by
    change ((Submodule.span ℤ s).toAddSubgroup : Set V) =
      ((Submodule.span ℤ t).toAddSubgroup : Set V)
    rw [Submodule.span_int_eq_addSubgroupClosure, Submodule.span_int_eq_addSubgroupClosure, h]
  simpa only [Submodule.span_span_of_tower ℤ] using congrArg (Submodule.span ℚ) h'

omit [AddCommGroup V] [Module ℚ V] in
private theorem range_comp_equiv {ι κ : Type*} (q : κ → V) (e : ι ≃ κ) :
    Set.range (q ∘ e) = Set.range q := by
  rw [Set.range_comp, Set.range_eq_univ.mpr e.surjective, Set.image_univ]

private theorem finrank_span_get {p : List V} (hp : LinearIndependent ℚ p.get) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range p.get)) = p.length := by
  rw [Module.finrank_eq_card_basis (Basis.span hp), Fintype.card_fin]

private theorem exists_numbered_pair {n : ℕ} (p q : List V) (hp : n = p.length)
    (hq : p.length = q.length) :
    ∃ b c : Fin n → V, Set.range b = Set.range p.get ∧ Set.range c = Set.range q.get ∧
      (∑ i, b i ⊗ₜ[ℚ] c i) = (List.zipWith (fun u v => u ⊗ₜ[ℚ] v) p q).sum := by
  let e := finCongr hp
  let f := finCongr hq
  let t (i : Fin p.length) := p.get i ⊗ₜ[ℚ] q.get (f i)
  have h : List.zipWith (fun u v => u ⊗ₜ[ℚ] v) p q = List.ofFn t := by
    apply List.ext_getElem
    · simp [hq]
    · intro i _ _
      simp [t, f, List.get_eq_getElem]
  refine ⟨p.get ∘ e, q.get ∘ (e.trans f), range_comp_equiv p.get e,
    range_comp_equiv q.get (e.trans f), ?_⟩
  rw [h, List.sum_ofFn]
  exact e.sum_comp t

variable {m : ℕ} {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- The Monge target and the three distinguished charts give integral unimodular
coefficient matrices for the same tensor, in independent bases of their respective lattices. -/
theorem ThreeFlagSpanData.exists_integral_lattice_tensors
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin (m + 1))}
    {g F G b : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (D : ThreeFlagSpanData ν ψ u v w g F G)
    (hb : InUpperBorel b) (he : g * G = F * b)
    (hgl : ∀ i j, i < j → g i j = 0) (hgz : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    let Γ₀ := AddSubgroup.closure
      (Set.range (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col))))
    let ΓT := chartIntegralSpan
      (threeFlagValueList ν ψ D.firstPath D.secondPath D.thirdPath D.target.diagonal.val)
    ∃ (n : ℕ) (a b : Fin n → V) (A B : Matrix (Fin n) (Fin n) ℤ),
      LinearIndependent ℚ a ∧ LinearIndependent ℚ b ∧
      Submodule.span ℚ (Set.range a) = Submodule.span ℚ (Set.range b) ∧
      AddSubgroup.closure (Set.range a) = Γ₀ ∧ AddSubgroup.closure (Set.range b) = ΓT ∧
      A.det = 1 ∧ B.det.natAbs = 1 ∧
      rowTensorMatrix a (fun i j => (A i j : ℚ)) = rowTensorMatrix b (fun i j => (B i j : ℚ)) := by
  intro Γ₀ ΓT
  let t := threeFlagValueList ν ψ D.firstPath D.secondPath D.thirdPath D.target.diagonal.val
  obtain ⟨p, q, hp, hpq, hpl, hql, hT⟩ :=
    D.exists_triangle_tensorLists hb he hgl (fun i => hgz i i le_rfl)
  obtain ⟨A, A₀, hA, hdet, hTensor⟩ := exists_mongeTarget_integral ν ψ hgl hgz hm hi
  have hs : Submodule.span ℚ (Set.range A.basisValues.get) =
      Submodule.span ℚ (Set.range t.get) := A.values_span.symm.trans D.span_eq
  have hlen : A.basisValues.length = t.length := by
    rw [← finrank_span_get A.valuesIndependent, hs, finrank_span_get D.independent]
  obtain ⟨p', q', hrp, hrq, hsum⟩ :=
    exists_numbered_pair p q (hlen.trans hp.symm) hpq
  have hp' : AddSubgroup.closure (Set.range p') = AddSubgroup.closure (Set.range t.get) := by
    rw [hrp, ← chartIntegralSpan_eq_closure_get, hpl, chartIntegralSpan_eq_closure_get]
  have hq' : AddSubgroup.closure (Set.range q') = AddSubgroup.closure (Set.range t.get) := by
    rw [hrq, ← chartIntegralSpan_eq_closure_get, hql, chartIntegralSpan_eq_closure_get]
  have hliP : LinearIndependent ℚ p' := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin A.basisValues.length) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range p'))
    rw [rat_span_eq_of_closure_eq hp', finrank_span_get D.independent, Fintype.card_fin, hlen]
  have hliQ : LinearIndependent ℚ q' := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin A.basisValues.length) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range q'))
    rw [rat_span_eq_of_closure_eq hq', finrank_span_get D.independent, Fintype.card_fin, hlen]
  obtain ⟨B, hB, hPair⟩ := exists_integral_pair_matrix hliP hliQ (hp'.trans hq'.symm)
  have hg : A.target = D.target.target := Units.ext (A.target_eq.trans D.target.target_eq.symm)
  have ht0 : A.tensor = D.target.tensor := by
    rw [A.tensor_eq_exchangeTensor ν ψ, D.target.tensor_eq_exchangeTensor ν ψ, hg]
  refine ⟨A.basisValues.length, A.basisValues.get, p', A₀, B, A.valuesIndependent, hliP,
    hs.trans (rat_span_eq_of_closure_eq hp').symm, hA,
    hp'.trans (chartIntegralSpan_eq_closure_get t).symm, hdet, hB, ?_⟩
  rw [← hTensor, ht0, hT, ← hsum, hPair]

/-- Corollary on lattice indices for the chart lattices of a Monge-generic solution. -/
theorem ThreeFlagSpanData.lattice_indices_eq
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin (m + 1))}
    {g F G b : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (D : ThreeFlagSpanData ν ψ u v w g F G)
    (hb : InUpperBorel b) (he : g * G = F * b)
    (hgl : ∀ i j, i < j → g i j = 0) (hgz : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    let Γ₀ := AddSubgroup.closure
      (Set.range (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col))))
    let ΓT := chartIntegralSpan
      (threeFlagValueList ν ψ D.firstPath D.secondPath D.thirdPath D.target.diagonal.val)
    Γ₀.relIndex (Γ₀ ⊔ ΓT) = ΓT.relIndex (Γ₀ ⊔ ΓT) := by
  obtain ⟨n, a, b', A, B, ha, hb', hs, hA, hB, hdA, hdB, hT⟩ :=
    D.exists_integral_lattice_tensors hb he hgl hgz hm hi
  have ha₀ : |Matrix.det (fun i j => (A i j : ℚ))| = 1 := by
    rw [abs_det_rationalCast, hdA]
    simp
  have hb₀ : |Matrix.det (fun i j => (B i j : ℚ))| = 1 := by
    rw [abs_det_rationalCast, hdB, Nat.cast_one]
  have h := relIndex_eq_of_tensor_families ha hb' hs ha₀ hb₀ hT
  rwa [hA, hB] at h

end Counting
