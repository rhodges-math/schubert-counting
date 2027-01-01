module

public import SchubertCounting.Paper.CountingSpanRealLabelLift

/-! # The real-valued fiber of a consistent label -/

@[expose] public section

namespace Counting

open MvPolynomial Matrix BruhatIntervals.TypeA

variable {K E : Type*} [Field K] [Algebra ℂ K] [NormedField E] [Algebra K E] [Algebra ℂ E]
  [IsScalarTower ℂ K E]
variable {ν : AddValuation K (WithTop ℝ)}
variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {ω : LowerPos n → Fin b → ℚ} {δ : ℝ}
variable {L : Label n (numParams a a' z)} {T : Matrix (Fin n) (Fin n) K}
variable {q : Fin (numParams a a' z) → K} {hv : ComplexResidue ν}

local notation "σ" => Fin (numParams a a' z)

/-- Chart solutions with the same coordinate values as the scaling parameters. -/
abbrev RealLabelValueFibre (ν : AddValuation K (WithTop ℝ)) (a a' z : Equiv.Perm (Fin n))
    (T : Matrix (Fin n) (Fin n) K) (q : Fin (numParams a a' z) → K) :=
  {x : Fin (numParams a a' z) → K // ChartSolution a a' z T x ∧
    ∀ i, val0 ν (x i) = val0 ν (q i)}

namespace RealLabelEquations

variable (B : RealLabelEquations (a := a) (a' := a') (z := z) hv δ ω L T q)

omit [Algebra ℂ E] [IsScalarTower ℂ K E] [Algebra K E] [NormedField E] in
/-- Every chart solution with the prescribed values reduces to a torus root. -/
theorem exists_residue_at_chartSolution
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hT : ∀ i j, i < j → T i j = 0) (hTd : ∀ i, T i i ≠ 0)
    (hq : ∀ i, q i ≠ 0) (x : RealLabelValueFibre ν a a' z T q) :
    ∃ ρ : σ → ℂ, (∀ i, ρ i ≠ 0) ∧ (∀ i, eval ρ ((B.system i).map hv.residue) = 0) ∧
      ∀ i, 0 < ν (x.val i / q i - algebraMap ℂ K (ρ i)) := by
  have hval (i : σ) : ν (x.val i / q i) = 0 := by
    rw [AddValuation.map_div, ← coe_val0 ν (x.property.1.1 i), ← coe_val0 ν (hq i),
      x.property.2 i]
    change (↑(val0 ν (q i) - val0 ν (q i)) : WithTop ℝ) = _
    rw [sub_self]
    rfl
  let r : σ → valInt ν := fun i => ⟨x.val i / q i, (hval i).ge⟩
  let ρ := hv.residue ∘ r
  have hρ (i : σ) : ρ i ≠ 0 := (hv.value_eq_zero_iff_residue_ne (r i)).mp (hval i)
  have hRed (P : MvPolynomial σ (valInt ν)) :
      hv.residue (eval r P) = eval ρ (P.map hv.residue) := MvPolynomial.map_eval hv.residue r P
  have hEval (P : MvPolynomial σ (valInt ν)) :
      (eval r P : K) = evalIntegral (fun i => (r i : K)) P := by
    change (valInt ν).subtype (eval r P) =
      eval₂ ((algebraMap K K).comp (valInt ν).subtype) (fun i => (r i : K)) P
    rw [Algebra.algebraMap_self, RingHom.id_comp]
    exact MvPolynomial.eval₂_comp (valInt ν).subtype r P
  have hD : evalIntegral (fun i => (r i : K)) B.denominator.normalized ≠ 0 := by
    intro h
    rw [← hEval] at h
    have hh : eval r B.denominator.normalized = 0 := Subtype.ext h
    have he := hRed B.denominator.normalized
    rw [hh, map_zero, B.denominator.normalized_red, eval_monomial_fin, one_mul] at he
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hρ i)) he.symm
  have hscaled : scaledParams q (fun i => (r i : K)) = x.val := by
    funext i
    change algebraMap K K (q i) * (x.val i / q i) = _
    rw [Algebra.algebraMap_self, RingHom.id_apply, mul_comm, div_mul_cancel₀ _ (hq i)]
  have hsys := (B.chartSolution_iff_system ha ha' hT hTd hq (fun i => (r i : K))
    (fun i => div_ne_zero (x.property.1.1 i) (hq i)) hD).mp (by
      have hMap : T.map (algebraMap K K) = T := Matrix.ext fun i j => by
        simp only [Matrix.map_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [hscaled, hMap]
      exact x.property.1)
  refine ⟨ρ, hρ, fun i => ?_, fun i => hv.residue_spec (r i)⟩
  have h := (hEval (B.system i)).trans (hsys i)
  have h' : eval r (B.system i) = 0 := Subtype.ext h
  rw [← hRed, h', map_zero]

omit [Algebra ℂ E] [IsScalarTower ℂ K E] [Algebra K E] [NormedField E] in
include hv in
/-- A lift close to a nonzero residue tuple has the prescribed coordinate values. -/
private theorem chart_values_of_close (hq : ∀ i, q i ≠ 0) {x : σ → K}
    (hx : ChartSolution a a' z T x) {ρ : σ → ℂ} (hρ : ∀ i, ρ i ≠ 0)
    (hclose : ∀ i, 0 < ν (x i / q i - algebraMap ℂ K (ρ i))) :
    ∀ i, val0 ν (x i) = val0 ν (q i) := by
  intro i
  have hc := hv.val_const _ (hρ i)
  have hlt : ν (algebraMap ℂ K (ρ i)) < ν (x i / q i - algebraMap ℂ K (ρ i)) := by
    rw [hc]
    exact hclose i
  have he := ν.map_add_eq_of_lt_left hlt
  rw [add_comm (algebraMap ℂ K (ρ i)), sub_add_cancel, hc] at he
  have h0 : val0 ν (x i / q i) = 0 := by rw [val0, he]; rfl
  have h := val0_mul ν (div_ne_zero (hx.1 i) (hq i)) (hq i)
  rwa [div_mul_cancel₀ _ (hq i), h0, zero_add] at h

variable [IsAlgClosed K] [IsUltrametricDist E] [CompleteSpace E]

include B in
/-- The real-valued fiber of a consistent label has cardinality the absolute determinant
of its exponent matrix. -/
theorem card_realLabelValueFibre
    (hnorm : ∀ x : K, ‖algebraMap K E x‖ = RealHensel.valueNorm ν x)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hT : ∀ i j, i < j → T i j = 0) (hTd : ∀ i, T i i ≠ 0)
    (hf : Finite {x // ChartSolution a a' z T x})
    (hA : IsConsistent a a' z ω L) (hω : LinearIndependent ℚ ω) (hq : ∀ i, q i ≠ 0) :
    Nat.card (RealLabelValueFibre ν a a' z T q) = L.exponentMatrix.det.natAbs := by
  classical
  let S := RealLabelValueFibre ν a a' z T q
  let R := {ρ : σ → ℂ // (∀ i, ρ i ≠ 0) ∧ ∀ i, eval ρ ((B.system i).map hv.residue) = 0}
  have hForward (x : S) :
      ∃ ρ : R, ∀ i, 0 < ν (x.val i / q i - algebraMap ℂ K (ρ.val i)) := by
    obtain ⟨ρ, hρ, hsys, hh⟩ := B.exists_residue_at_chartSolution ha ha' hT hTd hq x
    exact ⟨⟨ρ, hρ, hsys⟩, hh⟩
  choose F hF using hForward
  have hLift (ρ : R) := B.existsUnique_chartSolution_at_residue hnorm ha ha' hT hTd hf
    hA hω hq ρ.val ρ.property.1 ρ.property.2
  have hBij : Function.Bijective F := by
    constructor
    · intro x y h
      obtain ⟨w, -, hUniq⟩ := hLift (F x)
      have hy := hF y
      rw [← h] at hy
      exact Subtype.ext ((hUniq x.val ⟨x.property.1, hF x⟩).trans
        (hUniq y.val ⟨y.property.1, hy⟩).symm)
    · intro ρ
      obtain ⟨x, ⟨hx, hclose⟩, -⟩ := hLift ρ
      let x' : S := ⟨x, hx, chart_values_of_close (hv := hv) hq hx ρ.property.1 hclose⟩
      refine ⟨x', Subtype.ext (funext fun i => ?_)⟩
      exact hv.const_unique (hF x' i) (hclose i)
  refine (Nat.card_congr (Equiv.ofBijective F hBij)).trans ?_
  obtain ⟨hSys, hExp⟩ := B.system_reduction hA hω
  let C := fun k => B.anchorCoefficient (L.nonAnchorAt B.isLabel.card_nonAnchor k)
  have hR : R = {ρ : σ → ℂ // (∀ i, ρ i ≠ 0) ∧
      ∀ k, eval ρ (torusPoly 1 (C k) (liftβ ω L k) (liftγ ω B.isLabel k)) = 0} := by
    simp only [R, hSys, C]
  rw [hR, card_torusZeros _ C _ _ (fun _ => one_ne_zero) (fun k => B.anchorCoefficient_ne_zero _)
    (hExp.symm ▸ B.isLabel.det_ne), hExp]

end RealLabelEquations

end Counting
