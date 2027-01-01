module

public import SchubertCounting.Paper.CountingValueLatticeFiberRatio
public import SchubertCounting.Paper.CountingValueLatticeHomogeneous
public import SchubertCounting.Paper.CountingValueLatticeTameCoordinates

/-! # The tame torsor after scaling at a chart solution -/

@[expose] public section

namespace Counting

open Matrix IsLocalRing MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {K Γ₀ : Type*}
  [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
local notation "σ" => Fin (numParams a a' z)
local notation "O" => v.valuationSubring
local notation "κ" => ResidueField O

omit [IsAlgClosed K] in
/-- If the chart solutions `r x` with unit `x` are cut out by equations `E_i` whose residues are
`x^{lo_i} - u_i x^{hi_i}`, then every `u_i` is one. -/
theorem normalized_label_residue_constants (T : Matrix (Fin n) (Fin n) K) (r : σ → K)
    (hBase : ChartSolution a a' z T r) (E : σ → MvPolynomial σ O) (lo hi : σ → σ →₀ ℕ)
    (u : σ → κˣ)
    (hTerms : ∀ i, (E i).map (residue O) = monomial (lo i) 1 - monomial (hi i) (u i : κ))
    (hChart : ∀ x : σ → Oˣ, ChartSolution a a' z T (fun j => r j * (↑(x j) : O)) ↔
      ∀ i, eval (fun j => (x j : O)) (E i) = 0) :
    u = 1 := by
  have hQ := (hChart 1).mp (by simpa using hBase)
  funext i
  apply Units.ext
  have he : eval (fun _ => (1 : O)) (E i) = 0 := by simpa using hQ i
  have h := congrArg (residue O) he
  rw [eval₂_comp, map_zero] at h
  have h' : eval (fun _ => (1 : κ)) ((E i).map (residue O)) = 0 := by
    have hf : (residue O) ∘ (fun _ : σ => (1 : O)) = fun _ => (1 : κ) :=
      funext fun _ => map_one _
    rw [eval_map]
    rwa [hf] at h
  rw [hTerms, map_sub, eval_monomial, eval_monomial] at h'
  have hu : (1 : κ) - (u i : κ) = 0 := by simpa [Finsupp.prod] using h'
  exact (sub_eq_zero.mp hu).symm

/-- At a chart solution used as scaling tuple, tame reduction gives the homogeneous
roots and reads each coordinate as the residue of its ratio to that solution. -/
theorem exists_normalized_label_residue_equiv (L : Label n (numParams a a' z))
    (hA : (L.exponentMatrix.det : κ) ≠ 0)
    (T : Matrix (Fin n) (Fin n) K) (r : σ → K) (hBase : ChartSolution a a' z T r)
    (E : σ → MvPolynomial σ O) (lo hi : σ → σ →₀ ℕ) (u : σ → κˣ)
    (hTerms : ∀ i, (E i).map (residue O) = monomial (lo i) 1 - monomial (hi i) (u i : κ))
    (hExp : ∀ i, ordinaryLaurentExponent (hi i) = ordinaryLaurentExponent (lo i) +
      L.exponentMatrix i)
    (hChart : ∀ x : σ → Oˣ, ChartSolution a a' z T (fun j => r j * (↑(x j) : O)) ↔
      ∀ i, eval (fun j => (x j : O)) (E i) = 0) :
    let Fiber := LabelValueFiber (a := a) (a' := a') (z := z) v T r
    let base : Fiber := ⟨r, hBase, fun _ => rfl⟩
    ∃ e : Fiber ≃ Label.ExponentKernel L κ,
      ∀ q, (e q : σ → κˣ) = labelFiberResidueRatio v base q := by
  intro Fiber base
  have hOne := normalized_label_residue_constants v T r hBase E lo hi u hTerms hChart
  obtain ⟨eRed, heRed⟩ :=
    exists_tame_torus_coordinate_equiv v L.exponentMatrix hA E lo hi u hTerms hExp
  have hTerms₀ (i : σ) : (E i).map (residue O) = monomial (lo i) 1 - monomial (hi i) 1 := by
    rw [hTerms, hOne, Pi.one_apply, Units.val_one]
  obtain ⟨eTor, heTor⟩ := exists_homogeneous_residue_equiv L
    (fun i => (E i).map (residue O)) lo hi hTerms₀ hExp
  let eChart := labelFiberIntegralPointsEquiv v T r hBase.1 E hChart
  refine ⟨eChart.trans (eRed.trans eTor), ?_⟩
  intro q
  funext i
  apply Units.ext
  change ((eTor (eRed (eChart q))).val i : κ) = _
  rw [heTor, heRed]
  change residue O _ = residue O ((labelFiberRatioUnit v base q i : Oˣ) : O)
  apply congrArg (residue O)
  apply Subtype.ext
  exact (labelFiberIntegralPointsEquiv_coordinate v T r hBase.1 E hChart q i).trans
    (labelFiberRatioUnit_coe v base q i).symm

end Counting
