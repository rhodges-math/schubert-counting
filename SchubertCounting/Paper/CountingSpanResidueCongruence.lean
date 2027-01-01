module

public import SchubertCounting.Paper.CountingSpanResidueLift

/-! # Evaluation preserves congruences in the completed unit ball -/

@[expose] public section

namespace Counting

open MvPolynomial RealHensel

variable {K E σ : Type*} [Field K] [Algebra ℂ K] [NormedField E] [Algebra K E]
  [IsUltrametricDist E] [Fintype σ] {ν : AddValuation K (WithTop ℝ)}

omit [Algebra ℂ K] in
/-- Two points congruent in the open unit ball give congruent evaluations of an integral
polynomial. -/
theorem norm_evalIntegral_sub_lt_one
    (hnorm : ∀ x : K, ‖algebraMap K E x‖ = valueNorm ν x)
    (P : MvPolynomial σ (valInt ν)) (x y : σ → E)
    (hy : ∀ i, ‖y i‖ ≤ 1) (hxy : ∀ i, ‖x i - y i‖ < 1) :
    ‖eval₂ ((algebraMap K E).comp (valInt ν).subtype) x P -
      eval₂ ((algebraMap K E).comp (valInt ν).subtype) y P‖ < 1 := by
  let f := (algebraMap K E).comp (valInt ν).subtype
  have hx (i : σ) : ‖x i‖ ≤ 1 := calc
    ‖x i‖ = ‖(x i - y i) + y i‖ := by rw [sub_add_cancel]
    _ ≤ max ‖x i - y i‖ ‖y i‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le (hxy i).le (hy i)
  let f' := f.codRestrict (integers E) fun p => show ‖f p‖ ≤ 1 by
    change ‖algebraMap K E (p : K)‖ ≤ 1
    rw [hnorm]
    exact (valueNorm_le_one_iff ν p).mpr p.property
  let Q := P.map f'
  let X : σ → integers E := fun i => ⟨x i, hx i⟩
  let Y : σ → integers E := fun i => ⟨y i, hy i⟩
  let r := ‖x - y‖
  have hr1 : r < 1 := (pi_norm_lt_iff zero_lt_one).mpr hxy
  have hδ (i : σ) : (X - Y) i ∈ ballIdeal E r (norm_nonneg _) :=
    norm_le_pi_norm (x - y) i
  have hY : Y + (X - Y) = X := by abel
  have he := SeriesFields.eval_add_sub_mem (ballIdeal E r (norm_nonneg _)) Q Y (X - Y) hδ
  rw [hY] at he
  have hEval (w : σ → integers E) :
      (eval w Q : E) = eval₂ f (fun i => (w i : E)) P := by
    change (integers E).subtype (eval w (P.map f')) = _
    rw [MvPolynomial.map_eval, MvPolynomial.map_map, MvPolynomial.eval_map]
    rfl
  change ‖(eval X Q : E) - (eval Y Q : E)‖ ≤ r at he
  rw [hEval, hEval] at he
  exact he.trans_lt hr1

/-- An integral polynomial whose reduction is nonzero at a residue tuple stays nonzero
throughout the corresponding open unit ball. -/
theorem eval_ne_zero_of_residue_ne_zero (hv : ComplexResidue ν)
    (hnorm : ∀ x : K, ‖algebraMap K E x‖ = valueNorm ν x)
    (P : MvPolynomial σ (valInt ν)) (ρ : σ → ℂ) (x : σ → E)
    (hxy : ∀ i, ‖x i - algebraMap K E (algebraMap ℂ K (ρ i))‖ < 1)
    (hP : eval ρ (P.map hv.residue) ≠ 0) :
    eval₂ ((algebraMap K E).comp (valInt ν).subtype) x P ≠ 0 := by
  let f := (algebraMap K E).comp (valInt ν).subtype
  let z := hv.constInt ∘ ρ
  let y : σ → E := f ∘ z
  have hEval : f (eval z P) = eval₂ f y P := MvPolynomial.eval₂_comp f z P
  have hy (i : σ) : ‖y i‖ ≤ 1 := by
    change ‖algebraMap K E (z i : K)‖ ≤ 1
    rw [hnorm]
    exact (valueNorm_le_one_iff ν (z i)).mpr (z i).property
  have hvz : ν (eval z P : K) = 0 := (hv.value_eq_zero_iff_residue_ne _).mpr (by
    rwa [eval_constInt_residue])
  have hPy : ‖eval₂ f y P‖ = 1 := by
    rw [← hEval]
    change ‖algebraMap K E (eval z P : K)‖ = 1
    rw [hnorm, valueNorm_eq_one_iff ν, hvz]
  intro hz
  have h := norm_evalIntegral_sub_lt_one hnorm P x y hy hxy
  change ‖eval₂ f x P - eval₂ f y P‖ < 1 at h
  rw [hz, zero_sub, norm_neg, hPy] at h
  exact (lt_irrefl (1 : ℝ)) h

end Counting
