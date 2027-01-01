module

public import SchubertCounting.Paper.CountingGenTextGeneric
public import SchubertCounting.Paper.CountingGenRealDet

/-! # The determinant bound (5.30) in general, and the cyclic case

* `card_nsmul_le_det_gen`: `ν(det M) ≥ card c · min_{ij} ν(M_ij)` for values in any `Γ`.
* `generic_det_bound_gen`: **(5.30)** for an arbitrary central division algebra and `Γ`.
* `generic_text_gen`, `generic_det_bound_cyc`: `Counting.GaussSeries.generic_text` and
  `Counting.GaussSeries.generic_det_bound` are the cases `D = 𝒟` (Lemma 5.27, split by
  `cyclicSplitLeft`) and `Γ = ℝ` of `generic_gen` and `generic_det_bound_gen`.
-/

@[expose] public section

namespace Counting.GenText

open TensorProduct MvPolynomial CentralMultivar GaussSeries Matrix

noncomputable section

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Every product in the expansion of `det M` has `card c` entries, so
`ν(det M) ≥ card c · min_{ij} ν(M_ij)`, for a valuation with values in `Γ`. -/
theorem card_nsmul_le_det_gen {R c : Type*} [CommRing R] [Fintype c] [DecidableEq c]
    (ν : AddValuation R (WithTop Γ)) (M : Matrix c c R) :
    Fintype.card c • (Finset.univ.inf fun ij : c × c => ν (M ij.1 ij.2)) ≤ ν M.det := by
  set μ := Finset.univ.inf fun ij : c × c => ν (M ij.1 ij.2)
  have hprod (s : Finset c) (f : c → R) : ν (∏ i ∈ s, f i) = ∑ i ∈ s, ν (f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ν.map_mul, ih]
  rw [Matrix.det_apply']
  refine ν.map_le_sum fun σ _ => ?_
  have hs : ν ((Equiv.Perm.sign σ : ℤ) : R) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [ν.map_mul, hs, zero_add, hprod]
  calc Fintype.card c • μ = ∑ _i : c, μ := by rw [Finset.sum_const, Finset.card_univ]
    _ ≤ ∑ i, ν (M (σ i) i) := Finset.sum_le_sum fun i _ =>
        Finset.inf_le (f := fun ij : c × c => ν (M ij.1 ij.2)) (Finset.mem_univ (σ i, i))

variable {F D Fs ι : Type*} [Field F] [DivisionRing D] [Algebra F D] [Field Fs] [Algebra F Fs]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {h : ℕ}

/-- **(5.30)** For `A ∈ D(z)` with matrix `(A_ij)` (as in `generic_gen`),
`ν(det(A_ij)) ≥ h min_{ij} ν(A_ij) ≥ h μ(A)`. -/
theorem generic_det_bound_gen [FiniteDimensional F D]
    (e : Fs ⊗[F] D ≃ₐ[Fs] Matrix (Fin h) (Fin h) Fs) (γ : ι → Γ) (A : Frac D ι) :
    let μ := fractionGaussValue (D := D) (gaussCosts γ)
    let ν := weightedGaussFrac (zeroValuation (K := Fs)) (gaussCosts γ)
    let M := splitCentralFraction (splitRep e) A
    h • (Finset.univ.inf fun ij : Fin h × Fin h => ν (M ij.1 ij.2)) ≤ ν M.det ∧
      h • μ A ≤ h • (Finset.univ.inf fun ij : Fin h × Fin h => ν (M ij.1 ij.2)) := by
  intro μ ν M
  refine ⟨?_, ?_⟩
  · simpa only [Fintype.card_fin] using card_nsmul_le_det_gen ν M
  · rw [(generic_gen e γ A).1]

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Fintype ι] [WellFoundedLT ι] [LinearOrder ι] in
/-- Every additive cost on exponents is `gaussCosts` of its values on the variables. -/
theorem gaussCosts_single_eq (w : (ι →₀ ℕ) →+ Γ) :
    gaussCosts (fun i => w (Finsupp.single i 1)) = w :=
  Finsupp.addHom_ext fun i n => by
    rw [gaussCosts_single, ← map_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

section Cyclic

open CyclicText

variable (k : Type) [Field k] (m : ℕ) (T : Type)

/-- The splitting representation of `cyclicSplitLeft` is the inclusion `𝒟 ⊂ Mat_h(K)`. -/
theorem splitRep_cyc : splitRep (cyclicSplitLeft k m T) = textSplit k m T :=
  RingHom.ext fun d => by
    rw [splitRep_apply]
    exact (cyclicSplitHom_tmul k m T 1 d).trans (one_smul _ _)

/-- `Counting.GaussSeries.generic_text` (Proposition 5.29 for `𝒟` and real costs) is the case
`D = 𝒟`, `e = cyclicSplitLeft`, `Γ = ℝ`, `γ_i = w(z_i)` of `generic_gen`. -/
theorem generic_text_gen (w : (ι →₀ ℕ) →+ ℝ) (x : Frac (cycText k m T) ι) :
    let ν := weightedGaussFrac zeroConstantValuation w
    let M := splitCentralFraction (textSplit k m T) x
    (Finset.univ.inf fun ij : Fin (m + 1) × Fin (m + 1) => ν (M ij.1 ij.2)) =
        fractionGaussValue w x ∧
      ν M.det = Fintype.card (Fin (m + 1)) • fractionGaussValue w x := by
  have hx := generic_gen (cyclicSplitLeft k m T) (fun i => w (Finsupp.single i 1)) x
  dsimp only at hx
  rw [gaussCosts_single_eq, splitRep_cyc, zeroValuation_real] at hx
  intro ν M
  rw [Fintype.card_fin]
  exact ⟨hx.1.symm, hx.2⟩

/-- `Counting.GaussSeries.generic_det_bound` ((5.30) for `𝒟` and real costs) is the case
`D = 𝒟`, `e = cyclicSplitLeft`, `Γ = ℝ`, `γ_i = w(z_i)` of `generic_det_bound_gen`. -/
theorem generic_det_bound_cyc (w : (ι →₀ ℕ) →+ ℝ) (x : Frac (cycText k m T) ι) :
    let ν := Counting.weightedGaussFrac zeroConstantValuation w
    let M := splitCentralFraction (textSplit k m T) x
    (m + 1) • (Finset.univ.inf fun ij : Fin (m + 1) × Fin (m + 1) => ν (M ij.1 ij.2)) ≤
        ν M.det ∧
      (m + 1) • fractionGaussValue w x ≤
        (m + 1) • (Finset.univ.inf fun ij : Fin (m + 1) × Fin (m + 1) => ν (M ij.1 ij.2)) := by
  have hx := generic_det_bound_gen (cyclicSplitLeft k m T) (fun i => w (Finsupp.single i 1)) x
  dsimp only at hx
  rw [gaussCosts_single_eq, splitRep_cyc, zeroValuation_real] at hx
  exact hx

end Cyclic

end

end Counting.GenText
