module

public import SchubertCounting.Paper.CountingSpanRealLabelEval
public import SchubertCounting.Paper.CountingSpanChartDescent
public import SchubertCounting.Paper.CountingSpanResidueCongruence

/-! # Unique real-valued lifts of the residue torus roots -/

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

omit [Algebra ℂ K] [Algebra ℂ E] [IsScalarTower ℂ K E] in
/-- A chart solution remains a chart solution after extending scalars. -/
private theorem chartSolution_algebraMap
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hT : ∀ i j, i < j → T i j = 0) (hTd : ∀ i, T i i ≠ 0)
    (hQ : ChartSolution a a' z T q) :
    ChartSolution a a' z (T.map (algebraMap K E)) (algebraMap K E ∘ q) := by
  let φ := algebraMap K E
  obtain ⟨hnz, s, hs⟩ := (chartSolution_iff ha ha' hT hTd).mp hQ
  apply (chartSolution_iff ha ha' (fun i j hij => by simp [hT i j hij])
    (fun i => (map_ne_zero φ).2 (hTd i))).mpr
  refine ⟨fun i => (map_ne_zero φ).2 (hnz i), φ ∘ s, fun e => ?_⟩
  have he := congrArg φ (hs e)
  rw [φ.map_mulVec, paramMatrix_map] at he
  exact he

namespace RealLabelEquations

variable (B : RealLabelEquations (a := a) (a' := a') (z := z) hv δ ω L T q)
variable [IsAlgClosed K] [IsUltrametricDist E] [CompleteSpace E]

/-- Each residue torus root has a unique chart lift over the algebraically closed base. -/
theorem existsUnique_chartSolution_at_residue
    (hnorm : ∀ x : K, ‖algebraMap K E x‖ = RealHensel.valueNorm ν x)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hT : ∀ i j, i < j → T i j = 0) (hTd : ∀ i, T i i ≠ 0)
    (hf : Finite {Q // ChartSolution a a' z T Q})
    (hA : IsConsistent a a' z ω L) (hω : LinearIndependent ℚ ω) (hq : ∀ i, q i ≠ 0)
    (ρ : σ → ℂ) (hρ : ∀ i, ρ i ≠ 0) (hZero : ∀ i, eval ρ ((B.system i).map hv.residue) = 0) :
    ∃! Q : σ → K, ChartSolution a a' z T Q ∧
      ∀ i, 0 < ν (Q i / q i - algebraMap ℂ K (ρ i)) := by
  let φ := algebraMap K E
  let ρK : σ → K := fun i => algebraMap ℂ K (ρ i)
  have hρnorm (i : σ) : ‖φ (ρK i)‖ = 1 := by
    rw [hnorm, RealHensel.valueNorm_eq_one_iff]
    exact hv.val_const _ (hρ i)
  have hDet : (SeriesFields.jacobianAt (fun i => (B.system i).map hv.residue) ρ).det ≠ 0 := by
    obtain ⟨hSys, hMat⟩ := B.system_reduction hA hω
    let C := fun k => B.anchorCoefficient (L.nonAnchorAt B.isLabel.card_nonAnchor k)
    have hSys' : (fun i => (B.system i).map hv.residue) =
        fun k => torusPoly 1 (C k) (liftβ ω L k) (liftγ ω B.isLabel k) := funext hSys
    rw [hSys']
    have hTorus (i : σ) :
        eval ρ (torusPoly 1 (C i) (liftβ ω L i) (liftγ ω B.isLabel i)) = 0 := by
      rw [← hSys i]
      exact hZero i
    exact isUnit_iff_ne_zero.mp (isUnit_det_jacobianAt _ C _ _ (fun _ => one_ne_zero)
      (hMat.symm ▸ B.isLabel.det_ne) hρ hTorus)
  have hDρ : eval ρ (B.denominator.normalized.map hv.residue) ≠ 0 := by
    rw [B.denominator.normalized_red, eval_monomial_fin, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hρ i)
  have hKeep (r : σ → E) (hr : ∀ i, ‖r i - φ (ρK i)‖ < 1) :
      (∀ i, r i ≠ 0) ∧ evalIntegral r B.denominator.normalized ≠ 0 := by
    refine ⟨fun i hi => ?_, eval_ne_zero_of_residue_ne_zero hv hnorm _ ρ r hr hDρ⟩
    have h := hr i
    rw [hi, zero_sub, norm_neg, hρnorm] at h
    exact lt_irrefl (1 : ℝ) h
  obtain ⟨r, ⟨hClose, hSol⟩, hUniq⟩ :=
    existsUnique_realResidue_lift hv hnorm B.system ρ hZero hDet
  have hr := hKeep r hClose
  have hChart : ChartSolution a a' z (T.map φ) (scaledParams q r) :=
    (B.chartSolution_iff_system ha ha' hT hTd hq r hr.1 hr.2).mpr hSol
  obtain ⟨Q, hQ, hbase⟩ := chartSolution_descend ha ha' hT hTd hf hChart
  let R (x : σ → K) : σ → E := fun i => φ (x i / q i)
  have hR (x : σ → K) (i : σ) : scaledParams q (R x) i = φ (x i) := by
    change φ (q i) * φ (x i / q i) = _
    rw [← map_mul, mul_comm, div_mul_cancel₀ _ (hq i)]
  have hRQ : R Q = r := by
    funext i
    apply mul_left_cancel₀ ((map_ne_zero φ).2 (hq i))
    exact (hR Q i).trans (hbase i)
  have hCloseK (x : σ → K) :
      (∀ i, 0 < ν (x i / q i - ρK i)) ↔ ∀ i, ‖R x i - φ (ρK i)‖ < 1 := by
    apply forall_congr'
    intro i
    change _ ↔ ‖φ (x i / q i) - φ (ρK i)‖ < 1
    rw [← map_sub, hnorm, RealHensel.valueNorm_lt_one_iff]
  refine ⟨Q, ⟨hQ, (hCloseK Q).mpr (hRQ.symm ▸ hClose)⟩, ?_⟩
  intro x hx
  have hxClose := (hCloseK x).mp hx.2
  have hxR := hKeep (R x) hxClose
  have hxChart := chartSolution_algebraMap (E := E) ha ha' hT hTd hx.1
  have hxScale : scaledParams q (R x) = φ ∘ x := funext (hR x)
  have hxSol := (B.chartSolution_iff_system ha ha' hT hTd hq (R x) hxR.1 hxR.2).mp
    (hxScale.symm ▸ hxChart)
  have hxEq : R x = r := hUniq _ ⟨hxClose, hxSol⟩
  funext i
  apply φ.injective
  rw [← hR x, ← hR Q, hxEq, hRQ]

end RealLabelEquations

end Counting
