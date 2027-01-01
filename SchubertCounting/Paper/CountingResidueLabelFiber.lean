module

public import SchubertCounting.Paper.CountingResidueTorusCount
public import SchubertCounting.Paper.CountingResidueTorusPoints
public import SchubertCounting.Paper.CountingResidueGenericReduced
public import SchubertCounting.Paper.CountingResidueSpecialK
public import SchubertCounting.Paper.CountingFormulaSetup

/-! # The count of chart points in a normalized valuation fiber -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA IsLocalRing MonoidAlgebra MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {K : Type*} [Field K] [IsAlgClosed K]
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring
local notation "κ" => ResidueField O
local notation "σ" => Fin (numParams a a' z)

/-- The chart solutions whose parameter values are those of the scaling tuple. -/
abbrev LabelValueFiber (T : Matrix (Fin n) (Fin n) K) (r : σ → K) :=
  {q : σ → K // ChartSolution a a' z T q ∧ ∀ i, v (q i) = v (r i)}

/-- Tuples of units are tuples of ring elements that are all units. -/
noncomputable def unitsTupleEquiv {R ι : Type*} [CommRing R] :
    (ι → Rˣ) ≃ {x : ι → R // ∀ i, IsUnit (x i)} where
  toFun x := ⟨fun i => x i, fun i => (x i).isUnit⟩
  invFun x i := (x.property i).unit
  left_inv x := funext fun i => Units.ext ((x i).isUnit.unit_spec)
  right_inv x := Subtype.ext (funext fun i => (x.property i).unit_spec)

omit [IsAlgClosed K] in
/-- If the chart condition on `r * x` for unit tuples `x` is the vanishing of the polynomials `E`,
then the chart solutions with the valuations of `r` correspond to the unit tuples over `O`
that are common zeros of `E`. -/
noncomputable def chartFiberEquiv (T : Matrix (Fin n) (Fin n) K) (r : σ → K)
    (hr : ∀ i, r i ≠ 0) (E : σ → MvPolynomial σ O)
    (hChart : ∀ x : σ → Oˣ,
      ChartSolution a a' z T (fun j => r j * (↑(x j) : O)) ↔
        ∀ i, eval (fun j => (x j : O)) (E i) = 0) :
    LabelValueFiber (a := a) (a' := a') (z := z) v T r ≃
      {x : {x : σ → O // ∀ i, IsUnit (x i)} // ∀ i, aeval x.val (E i) = 0} := by
  let e := valuationFiberScaleEquiv v r hr
  let f := unitsTupleEquiv (R := O) (ι := σ)
  let e' : LabelValueFiber (a := a) (a' := a') (z := z) v T r ≃
      {q : {q : σ → K // ∀ i, v (q i) = v (r i)} // ChartSolution a a' z T q.val} :=
    ⟨fun q => ⟨⟨q.val, q.property.2⟩, q.property.1⟩,
      fun q => ⟨q.val.val, q.property, q.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  let P (x : σ → Oˣ) := ∀ i, eval (fun j => (x j : O)) (E i) = 0
  refine e'.trans ((e.symm.subtypeEquiv (q := P) fun x => ?_).trans
    (f.subtypeEquiv (p := P) fun x => ?_))
  · change ChartSolution a a' z T x.val ↔ ∀ i, eval (fun j => ((e.symm x) j : O)) (E i) = 0
    rw [← hChart (e.symm x)]
    have he := congrArg Subtype.val (e.apply_symm_apply x)
    change (fun j => r j * (↑(e.symm x j) : O)) = x.val at he
    rw [he]
  · rfl

omit [IsAlgClosed K] in
/-- The given chart fiber and the corresponding Laurent equation algebra have the
same integral points. -/
noncomputable def labelFiberIntegralPointsEquiv (T : Matrix (Fin n) (Fin n) K) (r : σ → K)
    (hr : ∀ i, r i ≠ 0) (E : σ → MvPolynomial σ O)
    (hChart : ∀ x : σ → Oˣ,
      ChartSolution a a' z T (fun j => r j * (↑(x j) : O)) ↔
        ∀ i, eval (fun j => (x j : O)) (E i) = 0) :
    LabelValueFiber (a := a) (a' := a') (z := z) v T r ≃
      ((MonoidAlgebra O (Multiplicative (σ → ℤ)) ⧸
        Ideal.ofList (List.ofFn (polynomialToLaurentTorus O ∘ E))) →ₐ[O] O) :=
  (chartFiberEquiv v T r hr E hChart).trans (laurentEquationPointsEquiv O O E).symm

omit [IsAlgClosed K] in
/-- A torus coordinate of the integral point is the original chart coordinate divided
by the corresponding coordinate of the scaling tuple. -/
theorem labelFiberIntegralPointsEquiv_coordinate (T : Matrix (Fin n) (Fin n) K) (r : σ → K)
    (hr : ∀ i, r i ≠ 0) (E : σ → MvPolynomial σ O)
    (hChart : ∀ x : σ → Oˣ,
      ChartSolution a a' z T (fun j => r j * (↑(x j) : O)) ↔
        ∀ i, eval (fun j => (x j : O)) (E i) = 0)
    (q : LabelValueFiber (a := a) (a' := a') (z := z) v T r) (i : σ) :
    let F := polynomialToLaurentTorus O (ι := σ)
    let I := Ideal.ofList (List.ofFn (F ∘ E))
    ((labelFiberIntegralPointsEquiv v T r hr E hChart q) (Ideal.Quotient.mk I (F (X i))) : K) =
      q.val i / r i := by
  let q₀ : {q : σ → K // ∀ i, v (q i) = v (r i)} := ⟨q.val, q.property.2⟩
  let e := valuationFiberScaleEquiv v r hr
  let x := e.symm q₀
  have he := congrArg (fun y : {q : σ → K // ∀ i, v (q i) = v (r i)} => y.val i)
    (e.apply_symm_apply q₀)
  change r i * ↑(x i : O) = q.val i at he
  have hx : (↑(x i : O) : K) = q.val i / r i := by
    rw [eq_div_iff (hr i), mul_comm]
    exact he
  let p := chartFiberEquiv v T r hr E hChart q
  let e₀ := laurentEquationPointsEquiv O O E
  have h := congrArg (fun y => y.val.val i) (e₀.apply_symm_apply p)
  let F := polynomialToLaurentTorus O (ι := σ)
  let I := Ideal.ofList (List.ofFn (F ∘ E))
  change (labelFiberIntegralPointsEquiv v T r hr E hChart q) (Ideal.Quotient.mk I (F (X i))) =
    (x i : O) at h
  exact (congrArg (fun a : O => (a : K)) h).trans hx

/-- A normalized chart fiber has determinant-many solutions when its reduction is the
binomial system of the label and its integral points are first-order rigid. -/
theorem card_normalized_label_fiber (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (T : Matrix (Fin n) (Fin n) K) (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (E : σ → MvPolynomial σ O) (d m : σ → σ →₀ ℕ) (u : σ → κˣ)
    (hTerms : ∀ i, (E i).map (residue O) = monomial (d i) 1 - monomial (m i) (u i : κ))
    (hExp : ∀ i, ordinaryLaurentExponent (m i) =
      ordinaryLaurentExponent (d i) + L.exponentMatrix i)
    (hChart : ∀ x : σ → Oˣ,
      ChartSolution a a' z T (fun j => r j * (↑(x j) : O)) ↔
        ∀ i, eval (fun j => (x j : O)) (E i) = 0)
    (hRigidity :
      let F := polynomialToLaurentTorus O (ι := σ)
      let B := MonoidAlgebra O (Multiplicative (σ → ℤ)) ⧸ Ideal.ofList (List.ofFn (F ∘ E))
      ∀ f : B →ₐ[O] O, Subsingleton {g : B →ₐ[O] DualNumber K //
        ((TrivSqZeroExt.fstHom K K K).restrictScalars O).comp g = (Algebra.ofId O K).comp f}) :
    Nat.card (LabelValueFiber (a := a) (a' := a') (z := z) v T r) = L.weight := by
  classical
  let _ : IsAlgClosed κ := valuation_residue_isAlgClosed v
  let G := Multiplicative (σ → ℤ)
  let _ : Algebra.FinitePresentation O (MonoidAlgebra O G) :=
    multiplicativeLaurent_finitePresentation O
  let f := polynomialToLaurentTorus O ∘ E
  let c (i : σ) := Multiplicative.ofAdd (ordinaryLaurentExponent (d i))
  have hRed (i : σ) : laurentResidue O G (f i) =
      single (c i) 1 - single (c i * Multiplicative.ofAdd (L.exponentMatrix i)) (u i : κ) := by
    change laurentResidue O G (polynomialToLaurentTorus O (E i)) = _
    rw [laurentResidue_polynomialToLaurentTorus, hTerms, map_sub, polynomialToLaurentTorus_monomial,
      polynomialToLaurentTorus_monomial, hExp]
    rfl
  have hCount := torus_integral_points_card_of_binomial v L.exponentMatrix hL.det_ne c u f hRed
    (fun hFin q => by
      let B := MonoidAlgebra O G ⧸ Ideal.ofList (List.ofFn f)
      let J := specialFiberIdeal O B
      let φ := Ideal.Quotient.mk J
      let p := q.asIdeal.comap φ
      have hp : J ≤ p := by
        intro x hx
        change φ x ∈ q.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact q.asIdeal.zero_mem
      exact generic_special_isReduced_of_dual_lifts v p hp hFin hRigidity)
  let e := labelFiberIntegralPointsEquiv v T r hr E hChart
  exact (Nat.card_congr e).trans hCount

end Counting
