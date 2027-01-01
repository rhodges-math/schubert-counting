module

public import SchubertCounting.Paper.CountingValueLatticeSolutionSeparable
public import SchubertCounting.Paper.CountingValueLatticeSolutionValuationLabels
public import SchubertCounting.Paper.CountingWeightFormulaAllFields

/-! # The consistent labels enumerate the normalized valuation extensions -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {k K Γ : Type} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

/-- Pulling the fixed valuation back along a target-field embedding gives a normalized
extension to the fixed solution field. -/
def solutionFieldValuationOfEmbedding
    (ν : AddValuation K (WithTop Γ)) (T : Matrix (Fin n) (Fin n) K)
    (q : Fin (numParams a a' z) → K)
    (φ : solutionCoordinateField k T q →ₐ[solutionBaseField k T] K) :
    SolutionFieldValuations (k := k) ν T q :=
  ⟨AddValuation.comap φ.toRingHom ν, fun t => congrArg ν (φ.commutes t)⟩

section Labels

variable [IsAlgClosed k] [IsAlgClosed K]
variable (u v w : Equiv.Perm (Fin n))
local notation "α" => (Fin.revPerm * u)
local notation "α'" => (Fin.revPerm * v)
local notation "ζ" => (Fin.revPerm * w)
local notation "Q" => Fin (numParams α α' ζ)
local notation "Lab" => Label n (numParams α α' ζ)

/-- Every normalized extension is the pullback along an embedding, and the consistent
labels biject with these valuations by their prescribed chart values. The degree of the
solution field is the sum of the associated label weights. -/
theorem exists_solutionValuation_label_equiv
    (ν : AddValuation K (WithTop Γ)) (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hm : IsStrictMongeValue (fun e : LowerPos n => val0 ν (T e.row e.col)))
    [Algebra.IsAlgebraic (chartTargetField (k := k) T) K]
    (q : Q → K) (hq : ChartSolution α α' ζ T q) :
    let F := solutionBaseField k T
    let E := solutionCoordinateField k T q
    let labels := valuationConsistentLabels (a := α) (a' := α') (z := ζ) (k := k) ν T
    let Val := SolutionFieldValuations (k := k) ν T q
    ∃ η : ↥labels ≃ Val,
      (∀ L : ↥labels, LabelCarriesValues L.val (fun e : LowerPos n => val0 ν (T e.row e.col))
        (fun i => val0 (η L).val (solutionFieldParameter k T q i))) ∧
      (∀ μ : Val, ∃ φ : E →ₐ[F] K, solutionFieldValuationOfEmbedding ν T q φ = μ) ∧
      (∀ L : ↥labels, ∃ ε : {φ : E →ₐ[F] K // solutionFieldValuationOfEmbedding ν T q φ = η L} ≃
        ChartLabelFiber (a := α) (a' := α') (z := ζ) ν T L.val,
        ∀ φ i, (ε φ).val i = φ.val (solutionFieldParameter k T q i)) ∧
      Module.finrank F E = ∑ L ∈ labels, L.weight := by
  let F := solutionBaseField k T
  let E := solutionCoordinateField k T q
  let labels := valuationConsistentLabels (a := α) (a' := α') (z := ζ) (k := k) ν T
  let Val := SolutionFieldValuations (k := k) ν T q
  let ω (e : LowerPos n) := val0 ν (T e.row e.col)
  have hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col) :=
    algebraicIndependent_of_indep_values ν _ hTn hConst hω
  obtain ⟨-, -, hDegree, sol, hSol⟩ :=
    generic_solution_field_embeddings u v w hbal hu hv T hT hAlg q hq
  obtain ⟨e, f, hDegreeWeight, hWeight, -, hFib⟩ :=
    schubert_weight_formula_all_fields u v w ν hbal hu hv T hT hTn hω hm hConst
  have hLocal (L : ↥labels) :
      ∃ φ : E →ₐ[F] K, LabelCarriesValues L.val ω
        (fun i => val0 (solutionFieldValuationOfEmbedding ν T q φ).val
          (solutionFieldParameter k T q i)) := by
    obtain ⟨r⟩ := (hFib L.val L.property).1
    let φ := sol.symm ⟨r.val, r.property.1⟩
    refine ⟨φ, ?_⟩
    have hφ (i : Q) : φ (solutionFieldParameter k T q i) = r.val i := by
      rw [← hSol, sol.apply_symm_apply]
    have he :
      (fun i => val0 (solutionFieldValuationOfEmbedding ν T q φ).val
        (solutionFieldParameter k T q i)) =
        fun i => val0 ν (r.val i) := by
      funext i
      change val0 ν (φ (solutionFieldParameter k T q i)) = _
      rw [hφ]
    exact he.symm ▸ r.property.2
  choose φ hCar using hLocal
  let extend (L : ↥labels) : Val := solutionFieldValuationOfEmbedding ν T q (φ L)
  have hLabel (L : ↥labels) : L.val.IsLabel ζ :=
    ((mem_valuationConsistentLabels ν T L.val).mp L.property).choose
  have hvInj : Function.Injective extend := by
    intro L M hh
    apply Subtype.ext
    have hc : LabelCarriesValues M.val ω
        (fun i => val0 (extend L).val (solutionFieldParameter k T q i)) := by
      rw [hh]
      exact hCar M
    exact label_eq_of_carries_same_values (hLabel L) (hLabel M) ω _ hω (hCar L) hc
  have hvSurj : Function.Surjective extend := by
    intro μ
    obtain ⟨L, ⟨hL, hc⟩, -⟩ :=
      solutionValuation_consistent_label u v w ν hConst hbal hu hv T hT hTn hω hm q hq μ
    let i : ↥labels := ⟨L, hL⟩
    have he := label_values_eq_of_carries (hLabel i) ω _ _ (hCar i) hc
    exact ⟨i, solutionValuation_eq_of_label_values ν hConst
      (bruhatLE_rev_mul_iff.mpr hu) (bruhatLE_rev_mul_iff.mpr hv)
      T hT hTn hω q hq i.val (hLabel i) (extend i) μ (hCar i) (fun j => (congrFun he j).symm)⟩
  let η := Equiv.ofBijective extend ⟨hvInj, hvSurj⟩
  refine ⟨η, hCar, ?_, ?_, hDegree.trans (hDegreeWeight.trans hWeight)⟩
  · intro μ
    obtain ⟨L, hL⟩ := hvSurj μ
    exact ⟨φ L, hL⟩
  · intro L
    let R := {φ : E →ₐ[F] K // solutionFieldValuationOfEmbedding ν T q φ = η L}
    have hVal (f : E →ₐ[F] K) :
        (fun i => val0 ν ((sol f).val i)) =
          fun i => val0 (solutionFieldValuationOfEmbedding ν T q f).val
            (solutionFieldParameter k T q i) := by
      funext i
      change val0 ν ((sol f).val i) = val0 ν (f (solutionFieldParameter k T q i))
      rw [hSol]
    let g (f : R) : ChartLabelFiber (a := α) (a' := α') (z := ζ) ν T L.val :=
      ⟨(sol f.val).val, (sol f.val).property,
        ((hVal f.val).trans (by rw [f.property])).symm ▸ hCar L⟩
    refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩, fun f i => hSol f.val i⟩
    · intro x y h
      have hq : (sol x.val).val = (sol y.val).val :=
        congrArg (fun r : ChartLabelFiber (a := α) (a' := α') (z := ζ) ν T L.val => r.val) h
      exact Subtype.ext (sol.injective (Subtype.ext hq))
    · intro r
      let t := sol.symm ⟨r.val, r.property.1⟩
      have ht : (sol t).val = r.val := congrArg Subtype.val (sol.apply_symm_apply _)
      have hc : LabelCarriesValues L.val ω
          (fun i => val0 (solutionFieldValuationOfEmbedding ν T q t).val
            (solutionFieldParameter k T q i)) :=
        hVal t ▸ (ht.symm ▸ r.property.2)
      have hEq := label_values_eq_of_carries (hLabel L) ω _ _ (hCar L) hc
      have hE := solutionValuation_eq_of_label_values ν hConst
        (bruhatLE_rev_mul_iff.mpr hu) (bruhatLE_rev_mul_iff.mpr hv)
        T hT hTn hω q hq L.val (hLabel L) (η L) (solutionFieldValuationOfEmbedding ν T q t)
        (hCar L) (fun i => (congrFun hEq i).symm)
      exact ⟨⟨t, hE.symm⟩, Subtype.ext ht⟩

end Labels

end Counting
