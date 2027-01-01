module

public import SchubertCounting.Paper.CountingValueLatticeSolutionFields
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Embeddings and finite degree of the generic solution field -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {k K : Type} [Field k] [Field K] [Algebra k K]

local notation "Q" => Fin (numParams a a' z)
local notation "P" => MvPolynomial (SolutionSourceIndex a a' z) k
local notation "U" => FractionRing P

variable (k) in
/-- Evaluation of the rational functions in the incidence source coordinates into the solution
field. -/
noncomputable def solutionFieldSourceEquiv
    (T : Matrix (Fin n) (Fin n) K) (q : Q → K) (s : AllowedPos z → K)
    (hx : AlgebraicIndependent k (Sum.elim q s))
    (hE : (solutionCoordinateField k T q).restrictScalars k =
      IntermediateField.adjoin k (Set.range (Sum.elim q s))) :
    U ≃ₐ[k] solutionCoordinateField k T q :=
  hx.aevalEquivField.trans (IntermediateField.equivOfEq hE.symm)

/-- The source equivalence evaluates a polynomial at the solution. -/
theorem solutionFieldSourceEquiv_apply
    (T : Matrix (Fin n) (Fin n) K) (q : Q → K) (s : AllowedPos z → K)
    (hx : AlgebraicIndependent k (Sum.elim q s))
    (hE : (solutionCoordinateField k T q).restrictScalars k =
      IntermediateField.adjoin k (Set.range (Sum.elim q s))) (p : P) :
    (solutionFieldSourceEquiv k T q s hx hE (algebraMap P U p) : K) =
      aeval (Sum.elim q s) p :=
  hx.aevalEquivField_algebraMap_apply_coe p

/-- An embedding over the target field evaluates a chart solution to a chart solution. -/
theorem chartSolution_of_solutionField_embedding
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T) (hTd : ∀ i, T i i ≠ 0)
    (q : Q → K) (hq : ChartSolution a a' z T q)
    (φ : solutionCoordinateField k T q →ₐ[solutionBaseField k T] K) :
    ChartSolution a a' z T (φ ∘ solutionFieldParameter k T q) := by
  obtain ⟨s, hs⟩ := solutionField_incidence (k := k) ha ha' T hT hTd q hq
  refine (chartSolution_iff ha ha' hT hTd).mpr
    ⟨fun i => (map_ne_zero φ).mpr (fun h => hq.1 i (congrArg Subtype.val h)), φ ∘ s, fun e => ?_⟩
  have h := congrArg φ.toRingHom (hs e)
  rw [φ.toRingHom.map_mulVec, paramMatrix_map] at h
  exact (φ.commutes (solutionBaseCoordinate k T e)).symm.trans h

/-- Evaluation on a fixed solution's chart parameters is a bijection between the embeddings of
its field over the target field and all chart solutions. -/
theorem exists_solutionField_embedding_equiv
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col))
    (q : Q → K) (hq : ChartSolution a a' z T q) :
    let F := solutionBaseField k T
    let E := solutionCoordinateField k T q
    ∃ η : (E →ₐ[F] K) ≃ {r // ChartSolution a a' z T r},
      ∀ φ i, (η φ).val i = φ (solutionFieldParameter k T q i) := by
  let F := solutionBaseField k T
  let E := solutionCoordinateField k T q
  change ∃ η : (E →ₐ[F] K) ≃ {r // ChartSolution a a' z T r},
    ∀ φ i, (η φ).val i = φ (solutionFieldParameter k T q i)
  have hTd (i : Fin n) : T i i ≠ 0 := hAlg.ne_zero (LowerPos.mk i i le_rfl)
  let f (φ : E →ₐ[F] K) : {r // ChartSolution a a' z T r} :=
    ⟨φ ∘ solutionFieldParameter k T q,
      chartSolution_of_solutionField_embedding ha ha' T hT hTd q hq φ⟩
  have hI : Function.Injective f := by
    intro φ ψ h
    apply IntermediateField.adjoin_algHom_ext F
    rintro _ ⟨i, rfl⟩
    exact congrFun (congrArg Subtype.val h) i
  have hS : Function.Surjective f := by
    intro r
    obtain ⟨-, s₀, hs₀⟩ := (chartSolution_iff ha ha' hT hTd).mp hq
    obtain ⟨-, s₁, hs₁⟩ := (chartSolution_iff ha ha' hT hTd).mp r.property
    let E₁ := solutionCoordinateField k T r.val
    let x₁ : SolutionSourceIndex a a' z → K := Sum.elim r.val s₁
    let e₀ : U ≃ₐ[k] E := solutionFieldSourceEquiv k T q s₀
      (algebraicIndependent_solutionSource hdim hAlg hs₀)
      (solutionCoordField_restrictScalars_eq ha ha' T hT q s₀ hs₀)
    let e₁ : U ≃ₐ[k] E₁ := solutionFieldSourceEquiv k T r.val s₁
      (algebraicIndependent_solutionSource hdim hAlg hs₁)
      (solutionCoordField_restrictScalars_eq ha ha' T hT r.val s₁ hs₁)
    let ψ : E →ₐ[k] K :=
      (E₁.restrictScalars k).val.comp (e₀.symm.trans e₁).toAlgHom
    have hEval (p : P) : ψ (e₀ (algebraMap P U p)) = aeval x₁ p := by
      change (e₁ (e₀.symm (e₀ (algebraMap P U p))) : K) = _
      rw [e₀.symm_apply_apply]
      exact solutionFieldSourceEquiv_apply _ _ _ _ _ _
    have hBase : ψ.comp (IsScalarTower.toAlgHom k F E) = IsScalarTower.toAlgHom k F K := by
      apply IntermediateField.adjoin_algHom_ext k
      rintro _ ⟨j, rfl⟩
      let p := solutionTargetPolynomial k a a' z j
      have h₀ : e₀ (algebraMap P U p) = algebraMap F E (solutionBaseCoordinate k T j) := by
        apply Subtype.ext
        rw [show (e₀ (algebraMap P U p) : K) = aeval (Sum.elim q s₀) p from
          solutionFieldSourceEquiv_apply _ _ _ _ _ _, aeval_solutionTargetPolynomial]
        exact (hs₀ j).symm
      change ψ (algebraMap F E (solutionBaseCoordinate k T j)) = T j.row j.col
      rw [← h₀, hEval, aeval_solutionTargetPolynomial]
      exact (hs₁ j).symm
    let φ : E →ₐ[F] K :=
      { __ := ψ.toRingHom
        commutes' := fun t => DFunLike.congr_fun hBase t }
    refine ⟨φ, Subtype.ext (funext fun i => ?_)⟩
    have hq₀ : e₀ (algebraMap P U (X (Sum.inl i))) = solutionFieldParameter k T q i := by
      apply Subtype.ext
      rw [show (e₀ (algebraMap P U (X (Sum.inl i))) : K) =
        aeval (Sum.elim q s₀) (X (Sum.inl i)) from solutionFieldSourceEquiv_apply _ _ _ _ _ _,
        aeval_X]
      rfl
    change ψ (solutionFieldParameter k T q i) = r.val i
    rw [← hq₀, hEval, aeval_X]
    rfl
  exact ⟨Equiv.ofBijective f ⟨hI, hS⟩, fun _ _ => rfl⟩

private theorem trdeg_fractionMvPolynomial (ι : Type) :
    Algebra.trdeg k (FractionRing (MvPolynomial ι k)) = Cardinal.mk ι := by
  let R := MvPolynomial ι k
  let L := FractionRing R
  have : Algebra.IsAlgebraic R L := IsLocalization.isAlgebraic L (nonZeroDivisors R)
  change Algebra.trdeg k L = _
  rw [← trdeg_add_eq k R (A := L), show Algebra.trdeg R L = 0 from trdeg_eq_zero,
    add_zero, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]

/-- The field extension of an independent target defined by any chart solution is finite. -/
theorem solutionField_finite
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col))
    (q : Q → K) (hq : ChartSolution a a' z T q) :
    Module.Finite (solutionBaseField k T) (solutionCoordinateField k T q) := by
  let F := solutionBaseField k T
  let E := solutionCoordinateField k T q
  have hTd (i : Fin n) : T i i ≠ 0 := hAlg.ne_zero (LowerPos.mk i i le_rfl)
  obtain ⟨-, s, hs⟩ := (chartSolution_iff ha ha' hT hTd).mp hq
  let e : U ≃ₐ[k] E := solutionFieldSourceEquiv k T q s
    (algebraicIndependent_solutionSource hdim hAlg hs)
    (solutionCoordField_restrictScalars_eq ha ha' T hT q s hs)
  have htF : Algebra.trdeg k F = Cardinal.mk (LowerPos n) :=
    hAlg.aevalEquivField.trdeg_eq.symm.trans (trdeg_fractionMvPolynomial _)
  have htE : Algebra.trdeg k E = Cardinal.mk (SolutionSourceIndex a a' z) :=
    e.trdeg_eq.symm.trans (trdeg_fractionMvPolynomial _)
  have hCard : Cardinal.mk (SolutionSourceIndex a a' z) = Cardinal.mk (LowerPos n) := by
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_inj]
    simpa only [SolutionSourceIndex, Fintype.card_sum, Fintype.card_fin, Nat.add_comm,
      numLower] using hdim
  have ht := trdeg_add_eq k F (A := E)
  rw [htF, htE, hCard, add_comm] at ht
  have : Algebra.IsAlgebraic F E := trdeg_eq_zero_iff.mp
    ((Cardinal.add_right_inj_of_lt_aleph0 (Cardinal.mk_lt_aleph0 _)).mp
      (ht.trans (zero_add _).symm))
  have : Algebra.EssFiniteType F E := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range q))
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end Counting
