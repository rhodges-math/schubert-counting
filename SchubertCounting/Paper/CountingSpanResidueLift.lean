module

public import SchubertCounting.Paper.CountingRealHenselPolynomial
public import SchubertCounting.Paper.CountingRealValCompletion
public import SchubertCounting.Paper.CountingPerturbEquivariantResidue

/-! # Lifting a simple residue root in a real-valued field extension -/

@[expose] public section

namespace Counting

open MvPolynomial Matrix

variable {K E σ : Type*} [Field K] [Algebra ℂ K] [NormedField E] [Algebra K E]
  {ν : AddValuation K (WithTop ℝ)}

/-- An integral element has value zero exactly when its residue is nonzero. -/
theorem ComplexResidue.value_eq_zero_iff_residue_ne (hv : ComplexResidue ν) (x : valInt ν) :
    ν (x : K) = 0 ↔ hv.residue x ≠ 0 := by
  rw [ne_eq, hv.residue_eq_zero_iff, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h x.property⟩

/-- Evaluating a polynomial and its partial derivatives commutes with taking residues. -/
private theorem jacobianAt_map {A B : Type*} [CommRing A] [CommRing B]
    [Fintype σ] [DecidableEq σ] (f : A →+* B)
    (F : σ → MvPolynomial σ A) (z : σ → A) :
    f.mapMatrix (SeriesFields.jacobianAt F z) =
      SeriesFields.jacobianAt (fun i => (F i).map f) (f ∘ z) := by
  ext i j
  change f (eval z (pderiv j (F i))) = eval (f ∘ z) (pderiv j ((F i).map f))
  rw [pderiv_map, ← MvPolynomial.map_eval]

omit [NormedField E] [Algebra K E] in
/-- Evaluating at constant lifts and then reducing is evaluation over the residue field. -/
theorem eval_constInt_residue (hv : ComplexResidue ν) (P : MvPolynomial σ (valInt ν)) (ρ : σ → ℂ) :
    hv.residue (eval (hv.constInt ∘ ρ) P) = eval ρ (P.map hv.residue) := by
  rw [MvPolynomial.map_eval]
  exact congrArg (fun s => eval s (P.map hv.residue))
    (funext fun i => hv.residue_constInt (ρ i))

variable [IsUltrametricDist E] [CompleteSpace E] [Fintype σ] [DecidableEq σ]

/-- A simple root of the residue system has a unique lift to a zero in the corresponding
open unit ball of a complete field equipped with the valuation norm on the base. -/
theorem existsUnique_realResidue_lift (hv : ComplexResidue ν)
    (hnorm : ∀ x : K, ‖algebraMap K E x‖ = RealHensel.valueNorm ν x)
    (F : σ → MvPolynomial σ (valInt ν)) (ρ : σ → ℂ)
    (hρ : ∀ i, eval ρ ((F i).map hv.residue) = 0)
    (hJ : (SeriesFields.jacobianAt (fun i => (F i).map hv.residue) ρ).det ≠ 0) :
    ∃! r : σ → E,
      (∀ i, ‖r i - algebraMap K E (algebraMap ℂ K (ρ i))‖ < 1) ∧
      ∀ i, eval₂ ((algebraMap K E).comp (valInt ν).subtype) r (F i) = 0 := by
  let f : valInt ν →+* E := (algebraMap K E).comp (valInt ν).subtype
  let z : σ → valInt ν := hv.constInt ∘ ρ
  have hnorm' (x : valInt ν) : ‖f x‖ = RealHensel.valueNorm ν x := hnorm x
  have hf (x : valInt ν) : ‖f x‖ ≤ 1 := by
    rw [hnorm']
    exact (RealHensel.valueNorm_le_one_iff ν x).mpr x.property
  have hCoeff (i : σ) (m : σ →₀ ℕ) : ‖((F i).map f).coeff m‖ ≤ 1 := by
    rw [coeff_map]
    exact hf _
  have hRes (i : σ) : ‖eval (f ∘ z) ((F i).map f)‖ < 1 := by
    rw [← MvPolynomial.map_eval, hnorm', RealHensel.valueNorm_lt_one_iff,
      ← hv.residue_eq_zero_iff]
    exact (eval_constInt_residue hv (F i) ρ).trans (hρ i)
  have hJ₁ : hv.residue (SeriesFields.jacobianAt F z).det ≠ 0 := by
    rw [hv.residue.map_det, jacobianAt_map hv.residue F z]
    have hn : hv.residue ∘ z = ρ := funext fun i => hv.residue_constInt (ρ i)
    rwa [hn]
  have hJ₂ : ‖(SeriesFields.jacobianAt (fun i => (F i).map f) (f ∘ z)).det‖ = 1 := by
    rw [← jacobianAt_map f F z, ← f.map_det, hnorm', RealHensel.valueNorm_eq_one_iff]
    exact (hv.value_eq_zero_iff_residue_ne _).mpr hJ₁
  have h := RealHensel.existsUnique_zero_near (fun i => (F i).map f) (f ∘ z) hCoeff
    (fun i => hf (z i)) hRes hJ₂
  simp only [MvPolynomial.eval_map] at h
  exact h

end Counting
