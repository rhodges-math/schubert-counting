module

public import SchubertCounting.Paper.CountingCyclicRationalData
public import SchubertCounting.Paper.CountingCyclicReadChart

/-! # A rational pair of rotated flags shared by a label fiber -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SeriesFields IterPuiseux MvPolynomial

variable {n b D : ℕ}

private noncomputable def evalFracOverComplex {x : Fin D → IterPuiseux b}
    (hx : ∀ i, x i ≠ 0) (hI : LinearIndependent ℚ fun i => valVec b (x i)) :
    FractionRing (MvPolynomial (Fin D) ℂ) →ₐ[ℂ] IterPuiseux b where
  toRingHom := evalFrac hx hI
  commutes' c := by
    change evalFrac hx hI (algebraMap ℂ (FractionRing (MvPolynomial (Fin D) ℂ)) c) = _
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin D) ℂ)
      (FractionRing (MvPolynomial (Fin D) ℂ)), evalFrac, IsFractionRing.lift_algebraMap]
    exact aeval_C x c

private theorem factors_of_map {K K' : Type*} [Field K] [Field K'] (f : K →+* K')
    {A : Matrix (Fin n) (Fin n) K} {U τ V : Matrix (Fin n) (Fin n) K'}
    (h : IsFactor (A.map f) U τ V) :
    ∃ U₀ τ₀ V₀, IsFactor A U₀ τ₀ V₀ := by
  have hUpper := h.2.1.inUpperBorel.mul h.2.2.1.inUpperBorel
  apply exists_thirdFlag_factor
  intro j hj hz
  have hDet := bottomLeftMinor_ne_zero h.1 hUpper.1 (fun i => (hUpper.2 i).ne_zero) j hj
  rw [← mul_eq_upperUni_mul_permBlock h.2.2.2, bottomLeftMinor_eq, blMinor_map,
    ← bottomLeftMinor_eq A j hj, hz, map_zero] at hDet
  exact hDet rfl

variable {a a' z : Equiv.Perm (Fin n)}

local notation "ℓ" => numParams a a' z
local notation "N" => (ℓ + Fintype.card (AllowedPos z))
local notation "P" => MvPolynomial (Fin N) ℂ
local notation "R" => FractionRing P
local notation "K" => IterPuiseux b

/-- The rotated flag pair is given by one rational pair over the chart and anchor
coordinates. Embeddings for two points of the same label preserve the values of
all the rational functions in those coordinates. -/
theorem exists_common_rational_rotatedFlags
    {ω : LowerPos n → Fin b → ℚ} {L : Label n ℓ}
    (hL : L.IsLabel z) (hC : IsConsistent a a' z ω L) (hω : LinearIndependent ℚ ω)
    (hd : Fintype.card (AllowedPos z) + ℓ = numLower n)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    {g U τ V g' U' τ' V' : Matrix (Fin n) (Fin n) K}
    {q q' : Fin ℓ → K}
    (hg : IsValuedTarget ω g) (hg' : IsValuedTarget ω g')
    (hq : ChartSolution a a' z g q) (hq' : ChartSolution a a' z g' q')
    (hW : ∀ i, valVec b (q i) = L.values ω i)
    (hW' : ∀ i, valVec b (q' i) = L.values ω i)
    (hFac : IsFactor g U τ V) (hFac' : IsFactor g' U' τ' V') :
    ∃ (f f' : R →ₐ[ℂ] K) (A B : Matrix (Fin n) (Fin n) R),
      let p := rotatedFlagPair g U (chartMatrix a z (xPart (paramCount a z) q))
      let p' := rotatedFlagPair g' U' (chartMatrix a z (xPart (paramCount a z) q'))
      A.map f = p.1 ∧ B.map f = p.2 ∧ A.map f' = p'.1 ∧ B.map f' = p'.2 ∧
        ∀ x : R, valVec b (f x) = valVec b (f' x) := by
  let e : (Fin ℓ ⊕ AllowedPos z) ≃ Fin N :=
    (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv
  let obs (T : Matrix (Fin n) (Fin n) K) (j : AllowedPos z) :=
    T (anchorRows z L j).row (anchorRows z L j).col
  let x (T : Matrix (Fin n) (Fin n) K) (p : Fin ℓ → K) := Sum.elim p (obs T) ∘ e.symm
  let weights := Sum.elim (L.values ω) (ω ∘ anchorRows z L) ∘ e.symm
  have hValues {T : Matrix (Fin n) (Fin n) K} {p : Fin ℓ → K} (hT : IsValuedTarget ω T)
      (hp : ∀ i, valVec b (p i) = L.values ω i) : (fun i => valVec b (x T p i)) = weights := by
    funext i
    cases h : e.symm i with
    | inl j => simpa only [x, weights, Function.comp_apply, h, Sum.elim_inl] using hp j
    | inr j => simpa only [x, weights, obs, Function.comp_apply, h, Sum.elim_inr] using
        (hT.2 (anchorRows z L j)).2
  have hNZ {T : Matrix (Fin n) (Fin n) K} {p : Fin ℓ → K} (hT : IsValuedTarget ω T)
      (hp : ∀ i, p i ≠ 0) (i : Fin N) : x T p i ≠ 0 := by
    cases h : e.symm i with
    | inl j => simpa only [x, Function.comp_apply, h, Sum.elim_inl] using hp j
    | inr j => simpa only [x, obs, Function.comp_apply, h, Sum.elim_inr] using
        (hT.2 (anchorRows z L j)).1
  have hI : LinearIndependent ℚ weights :=
    (L.linearIndependent_values_and_anchors hL hω hd).comp e.symm e.symm.injective
  let f := evalFracOverComplex (hNZ hg hq.1) ((hValues hg hW).symm ▸ hI)
  let f' := evalFracOverComplex (hNZ hg' hq'.1) ((hValues hg' hW').symm ▸ hI)
  let coord (j : Fin ℓ ⊕ AllowedPos z) : R := algebraMap P R (X (e j))
  let q₀ := fun i => coord (Sum.inl i)
  let t₀ := fun i => coord (Sum.inr i)
  let g₀ := centerTarget a a' z L q₀ t₀
  let F₀ := chartMatrix a z (xPart (paramCount a z) q₀)
  have hCoord {T : Matrix (Fin n) (Fin n) K} {p : Fin ℓ → K}
      (hnz : ∀ i, x T p i ≠ 0) (hi : LinearIndependent ℚ fun i => valVec b (x T p i))
      (j : Fin ℓ ⊕ AllowedPos z) :
      evalFracOverComplex hnz hi (coord j) = Sum.elim p (obs T) j := by
    change evalFrac hnz hi (algebraMap P R (X (e j))) = _
    rw [evalFrac_X]
    exact congrArg (Sum.elim p (obs T)) (e.symm_apply_apply j)
  have hEval {T : Matrix (Fin n) (Fin n) K} {p : Fin ℓ → K}
      (hT : IsValuedTarget ω T) (hP : ChartSolution a a' z T p)
      (hv : ∀ i, valVec b (p i) = L.values ω i) :
      let φ := evalFracOverComplex (hNZ hT hP.1) ((hValues hT hv).symm ▸ hI)
      g₀.map φ = T ∧ F₀.map φ = chartMatrix a z (xPart (paramCount a z) p) := by
    dsimp only
    let φ := evalFracOverComplex (hNZ hT hP.1) ((hValues hT hv).symm ▸ hI)
    have hx : φ ∘ q₀ = p := funext fun i => hCoord _ _ (Sum.inl i)
    have ht : φ ∘ t₀ = obs T := funext fun i => hCoord _ _ (Sum.inr i)
    have hDet : aeval p (anchorDet a a' z L) ≠ 0 :=
      aeval_ne_zero hP.1 (by rw [funext hv]; exact L.linearIndependent_values hL hω) hC.1
    refine ⟨?_, ?_⟩
    · change (centerTarget a a' z L q₀ t₀).map φ = T
      rw [centerTarget_map_algebra, hx, ht]
      exact centerTarget_eq_of_chartSolution ha ha' hT.1
          (fun j => (hT.2 (LowerPos.mk j j le_rfl)).1) hP hDet
    · change (chartMatrix a z (xPart (paramCount a z) q₀)).map φ.toRingHom = _
      have hx' : φ.toRingHom ∘ q₀ = p := hx
      rw [chartMatrix_map_hom, xPart_map_hom, hx']
  have he : g₀.map f = g ∧ F₀.map f = chartMatrix a z (xPart (paramCount a z) q) := hEval hg hq hW
  have he' : g₀.map f' = g' ∧ F₀.map f' = chartMatrix a z (xPart (paramCount a z) q') :=
      hEval hg' hq' hW'
  obtain ⟨U₀, τ₀, V₀, h₀⟩ := factors_of_map f.toRingHom (he.1.symm ▸ hFac)
  have hU : U₀.map f = U := ((h₀.map f.toRingHom).unique (he.1.symm ▸ hFac)).1
  have hU' : U₀.map f' = U' := ((h₀.map f'.toRingHom).unique (he'.1.symm ▸ hFac')).1
  have hMapped (φ : R →ₐ[ℂ] K) :
      (rotatedFlagPair g₀ U₀ F₀).1.map φ = (rotatedFlagPair (g₀.map φ) (U₀.map φ) (F₀.map φ)).1 ∧
      (rotatedFlagPair g₀ U₀ F₀).2.map φ = (rotatedFlagPair (g₀.map φ) (U₀.map φ) (F₀.map φ)).2 :=
    rotatedFlagPair_map φ.toRingHom h₀.1
  have hRot := hMapped f
  have hRot' := hMapped f'
  rw [he.1, he.2, hU] at hRot
  rw [he'.1, he'.2, hU'] at hRot'
  refine ⟨f, f', (rotatedFlagPair g₀ U₀ F₀).1, (rotatedFlagPair g₀ U₀ F₀).2,
    hRot.1, hRot.2, hRot'.1, hRot'.2, fun x₀ => ?_⟩
  exact valVec_evalFrac_eq_of_values (hNZ hg hq.1) (hNZ hg' hq'.1)
    ((hValues hg hW).symm ▸ hI) ((hValues hg' hW').symm ▸ hI)
    ((hValues hg hW).trans (hValues hg' hW').symm) x₀

end Counting
