module

public import SchubertCounting.Paper.CountingResidueNormalizedLift
public import SchubertCounting.Paper.CountingResidueScalarRigidity
public import SchubertCounting.Paper.CountingResidueTorusPoints

/-! # First-order rigidity of normalized integral chart points -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K : Type} [Field k] [IsAlgClosed k]
  [Field K] [IsAlgClosed K] [Algebra k K]
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring
local notation "σ" => Fin (numParams a a' z)

/-- The normalized equations of a generic lower target admit at most one dual-number
lift at each integral torus point. -/
theorem normalized_label_integral_dual_unique
    (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hdimThird : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a →
      Fintype.card (AllowedPos (Fin.revPerm * a')) +
        numParams a (Fin.revPerm * z) (Fin.revPerm * a') = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hind : AlgebraicIndependent k fun e : LowerPos n => T e.row e.col)
    (r : σ → K) (hr : ∀ i, r i ≠ 0) (E : σ → MvPolynomial σ O)
    (hD : aeval r (anchorDetOver a a' z k L) ≠ 0)
    (hEval : ∀ (i : σ) (x : σ → K),
      let p := L.nonAnchorAt hL.card_nonAnchor i
      let D := anchorDetOver a a' z k L
      let q j := r j * x j
      aeval x (E i) = (aeval q D - ∑ j : AllowedPos z,
        (T (anchorRows z L j).row (anchorRows z L j).col / T p.row p.col) *
          aeval q (cramerNumOver a a' z k L p j)) / aeval r D)
    (hChart : ∀ x : σ → Oˣ,
      let q : σ → K := fun j => r j * (↑(x j) : O)
      aeval q (anchorDetOver a a' z k L) ≠ 0 ∧
        (ChartSolution a a' z T q ↔ ∀ i, eval (fun j => (x j : O)) (E i) = 0)) :
    let F := polynomialToLaurentTorus O (ι := σ)
    let B := MonoidAlgebra O (Multiplicative (σ → ℤ)) ⧸ Ideal.ofList (List.ofFn (F ∘ E))
    ∀ f : B →ₐ[O] O, Subsingleton {g : B →ₐ[O] DualNumber K //
      ((TrivSqZeroExt.fstHom K K K).restrictScalars O).comp g = (Algebra.ofId O K).comp f} := by
  classical
  let F := polynomialToLaurentTorus O (ι := σ)
  let I := Ideal.ofList (List.ofFn (F ∘ E))
  let B := MonoidAlgebra O (Multiplicative (σ → ℤ)) ⧸ I
  let ρ := TrivSqZeroExt.fstHom K K K
  let G (f : B →ₐ[O] O) :=
    {g : B →ₐ[O] DualNumber K // (ρ.restrictScalars O).comp g = (Algebra.ofId O K).comp f}
  change ∀ f : B →ₐ[O] O, Subsingleton (G f)
  intro f
  let eo := laurentEquationPointsEquiv O O E
  let ed := laurentEquationPointsEquiv O (DualNumber K) E
  let u (i : σ) := ((eo f).val.property i).unit
  have hu (i : σ) : (u i : O) = (eo f).val.val i := IsUnit.unit_spec _
  let q (i : σ) := r i * (↑(u i) : O)
  have hZero (i : σ) : eval (fun j => (u j : O)) (E i) = 0 := by
    simpa only [hu, aeval_eq_eval] using (eo f).property i
  obtain ⟨hn, hSol⟩ := hChart u
  have hq : ChartSolution a a' z T q := hSol.mpr hZero
  obtain ⟨p, hp, hPt, hPx, hPy⟩ :=
    exists_scalarChartPoint_pairInjective hz hz' hdim hdimThird hT hind hq
  let y (g : G f) : σ → DualNumber K := (ed g.val).val.val
  have hBase (g : G f) (i : σ) : (y g i).fst = (↑(u i) : O) := by
    rw [hu i]
    exact DFunLike.congr_fun g.property (Ideal.Quotient.mk I (F (X i)))
  have hSnd (g : G f) (j : σ) : (y g j).snd = 0 := by
    let y' (i : σ) := algebraMap K (DualNumber K) (r i) * y g i
    let D := anchorDetOver a a' z k L
    have hy' (i : σ) : (y' i).fst = q i := by
      change ρ (_ * _) = _
      rw [map_mul, ρ.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      rw [show ρ (y g i) = _ from hBase g i]
    have hUnit : IsUnit (aeval y' D) := by
      apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      have he : (aeval y' D).fst = aeval q D := by
        change (ρ.restrictScalars k) (aeval y' D) = _
        rw [comp_aeval_apply]
        exact congrArg (fun t : σ → K => aeval t D) (funext hy')
      rw [he]
      exact isUnit_iff_ne_zero.mpr hn
    obtain ⟨b, hb, he⟩ := normalized_label_pair_over L hL hz hz' T hT hTn r E hD hEval
      (y g) (ed g.val).property hUnit
    have hs := fixed_scalar_pair_lift_snd_zero hz T q p hp hPt hPx hPy y' hy' b hb he j
    change (algebraMap K (DualNumber K) (r j) * y g j).snd = 0 at hs
    simpa [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul, hr j] using hs
  refine ⟨fun g g' => Subtype.ext ?_⟩
  apply ed.injective
  apply Subtype.ext
  apply Subtype.ext
  funext j
  exact TrivSqZeroExt.ext ((hBase g j).trans (hBase g' j).symm)
    ((hSnd g j).trans (hSnd g' j).symm)

end Counting
