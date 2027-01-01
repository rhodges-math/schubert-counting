module

public import SchubertCounting.Paper.CountingPerturbConjRich
public import SchubertCounting.Paper.CountingPerturbCyclicRot
public import SchubertCounting.Paper.CountingPerturbCyclicPert
public import SchubertCounting.Paper.CountingPerturbCyclicInverse
public import SchubertCounting.Paper.CountingPerturbCyclicTarget
public import SchubertCounting.Paper.CountingGenericThirdChart

/-! # A cyclic change of the three flags

The cyclic change of the three flags as one theorem, **`rotation_lemma`**, with its four parts
as propositions:
* `RotationValues`: if the lower entries of `g` have independent strictly Monge values, the same
  holds for `R(g)` (with the values `ρ_{rs}`).
* `RotationTarget v`: the relative change of target is integral without constant term, it is the
  relative variation of `R(g̃)` at `R(g)`, its formal inverse is integral, and so are the relative
  series for `D_g` and `τ`.
* `RotationFlags v`: for a common flag of consecutive rows of the table of rotated flags (reversal
  `π = w₀`, or a diagonal `π = 1`), with the multipliers at their scalar centers, the change of
  chart and its inverse are integral and mutually inverse, their derivatives are integral and
  inverse, and the derivative carries the diagonal subspace onto the diagonal subspace; with the
  multipliers varying, the change of chart commutes with the relative diagonal actions.
* `RotationDiag v`: allowing the multipliers to vary adds only a vector in the diagonal subspace
  to the first variation (the relative diagonal action is the identity plus integral terms in
  the multipliers, with derivative `(l_c - l_p)` on the multipliers).
-/

@[expose] public section

universe u

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA SeriesFields

/-- **The values of the rotated target**: if the lower entries of `g` have independent strictly
Monge values, the same holds for `R(g) = P_{w₀} W P_{w₀} D_g`, with the values `ρ_{rs}`. -/
def RotationValues : Prop :=
  ∀ (n b : ℕ) (ω : LowerPos n → Fin b → ℚ), LinearIndependent ℚ ω → IsStrictMonge ω →
    IsStrictMonge (rotPosVal ω) ∧ LinearIndependent ℚ (rotPosVal ω) ∧
    ∀ g W D : Matrix (Fin n) (Fin n) (IterPuiseux b), IsValuedTarget ω g → IsUpperUni W →
      (∀ r c : Fin n, c.val + r.val + 1 < n → (W * g) r c = 0) →
      (∀ r c : Fin n, r ≠ c → D r c = 0) → (∀ k, D k k = g k k) →
      IsValuedTarget (rotPosVal ω) (rotTarget W D)

variable {K : Type u} [Field K] {Γ₀ : Type*} [LinearOrderedAddCommGroupWithTop Γ₀]

/-- **The change of target**: for a Monge target `T` (over a field in which nonzero integers have
value zero), the relative change of target `rotChange T h` is integral without constant term and
is the relative variation of `R(g̃)` at `R(g)`; it has an integral formal inverse; and the
relative series for `R(g̃)` and `τ̃` of the block factorization are integral. -/
def RotationTarget (v : AddValuation K Γ₀) : Prop :=
  ∀ (n h : ℕ) (T : Matrix (Fin n) (Fin n) K), IsMongeTarget v T →
    (∀ m : ℤ, m ≠ 0 → v (m : K) = 0) →
    (∀ p, rotChange T h p ∈ intSeries v _ ∧ constantCoeff (rotChange T h p) = 0) ∧
    (∀ (W₀ : Matrix (Fin n) (Fin n) K)
      (W : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h)
        (MvPowerSeries (LowerPos n × Fin h × Fin h) K))), IsUpperUni W₀ →
      (∀ r c : Fin n, c.val + r.val + 1 < n → (W₀ * T) r c = 0) → IsUpperUni W →
      (∀ r c : Fin n, c.val + r.val + 1 < n → (W * pertTarget T (varBlk h)) r c = 0) →
      ∀ (e : LowerPos n) (a b : Fin h),
        C (rotTarget W₀ (Matrix.diagonal fun k => T k k) e.row e.col)⁻¹ *
          rotTarget W (Matrix.diagonal fun k => pertTarget T (varBlk h) k k) e.row e.col a b -
        (1 : Matrix (Fin h) (Fin h) (MvPowerSeries (LowerPos n × Fin h × Fin h) K)) a b =
          rotChange T h (e, a, b)) ∧
    (linPart (rotChange T h) * rotInvLin T h = 1 ∧ (∀ p q, 0 ≤ v (rotInvLin T h p q)) ∧
      (∀ p, constantCoeff (formalInv (rotInvLin T h) (rotChange T h) p) = 0) ∧
      (∀ p, (rotChange T h p).subst (formalInv (rotInvLin T h) (rotChange T h)) = X p) ∧
      (∀ p, (formalInv (rotInvLin T h) (rotChange T h) p).subst (rotChange T h) = X p) ∧
      ∀ p, formalInv (rotInvLin T h) (rotChange T h) p ∈ intSeries v _) ∧
    ∀ {U₀ τ₀ V₀ W₀ : Matrix (Fin n) (Fin n) K}, IsUpperUni U₀ → IsDiagUnit τ₀ → IsUpperUni V₀ →
      T = U₀ * permBlock Fin.revPerm * τ₀ * V₀ → IsUpperUni W₀ → W₀ * U₀ = 1 →
      ∃ U τ V W : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h)
          (MvPowerSeries (LowerPos n × Fin h × Fin h) K)),
        IsUpperUni U ∧ IsDiagUnit τ ∧ IsUpperUni V ∧
        pertTarget T (varBlk h) = U * permBlock Fin.revPerm * τ * V ∧
        IsUpperUni W ∧ W * U = 1 ∧ U * W = 1 ∧
        (∀ i j : Fin n, j ≤ i → ∀ a b : Fin h,
          rotTarget W₀ (Matrix.diagonal fun k => T k k) i j ≠ 0 ∧
          C (rotTarget W₀ (Matrix.diagonal fun k => T k k) i j)⁻¹ *
            rotTarget W (Matrix.diagonal fun k => pertTarget T (varBlk h) k k) i j a b ∈
              intSeries v _) ∧
        ∀ (k : ℕ) (hk : k + 1 ≤ n) (a b : Fin h),
          C (τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩) * (τ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ a b ∈
            intSeries v _ ∧
          C (τ₀ ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ * τ ⟨k, by omega⟩ ⟨k, by omega⟩ a b ∈
            intSeries v _

/-- **Allowing the multipliers to vary**: on every chart the relative diagonal action is the
identity plus integral terms each involving a multiplier variable, and its derivative is the
identity on the chart variables and the diagonal subspace `(l_c - l_p)` on the multipliers. -/
def RotationDiag (v : AddValuation K Γ₀) : Prop :=
  ∀ (n h : ℕ) (a z : Equiv.Perm (Fin n)) (p : Fin (paramCount a z) × Fin h × Fin h),
    diagRel (K := K) a z h p - X (Sum.inl p) ∈ intSeries v _ ∧
    InvolvesDiag (diagRel (K := K) a z h p - X (Sum.inl p)) ∧
    (∀ p', derivMat (diagRel (K := K) a z h) p (Sum.inl p') = if p = p' then 1 else 0) ∧
    ∀ l : Fin n × Fin h × Fin h → K,
      ∑ t, derivMat (diagRel (K := K) a z h) p (Sum.inr t) * l t = diagVec a z h l p

/-- **The change of chart of a common flag.** A common flag of consecutive rows of the table of
rotated flags is `D P_π F` with `F` on the chart for `(a₁, z₁)`: reversal (`π = w₀`, new chart
`(w₀z₁, w₀a₁)`) or a diagonal (`π = 1`, same chart). With independent parameter values, the
scalar centers on both charts and `(D' P_{π'}) = (D P_π)⁻¹`, the change of chart `S` and its
inverse `S'` are integral without constant terms and mutually inverse, their derivatives are
integral and inverse, the derivative of `S` carries the diagonal subspace onto the diagonal
subspace (`l ↦ l ∘ π⁻¹`), and with the multipliers varying `S` commutes with the relative
diagonal actions. -/
def RotationFlags (v : AddValuation K Γ₀) : Prop :=
  ∀ (n h : ℕ) [NeZero h] (a₁ z₁ a₂ z₂ π π' : Equiv.Perm (Fin n))
    (hz₁ : (permutationCoxeterSystem n).BruhatLE z₁ a₁)
    (hz₂ : (permutationCoxeterSystem n).BruhatLE z₂ a₂) (d d' : Fin n → K) (q q' : ℕ → K)
    (b₀ b₀' : Matrix (Fin n) (Fin n) K),
    (π = Fin.revPerm ∧ π' = Fin.revPerm ∧ a₂ = Fin.revPerm * z₁ ∧ z₂ = Fin.revPerm * a₁) ∨
      (π = 1 ∧ π' = 1 ∧ a₂ = a₁ ∧ z₂ = z₁) →
    (∀ r, d r ≠ 0) → (∀ r, d' r ≠ 0) →
    IndepVals (fun j : Fin (paramCount a₁ z₁) => v (q j)) →
    IndepVals (fun j : Fin (paramCount a₂ z₂) => v (q' j)) →
    (∀ i, q i ≠ 0) → (∀ i, q' i ≠ 0) → InUpperBorel b₀ → InUpperBorel b₀' →
    diagonal d * permBlock π * chartMatrix a₁ z₁ q = chartMatrix a₂ z₂ q' * b₀ →
    diagonal d' * permBlock π' * chartMatrix a₂ z₂ q' = chartMatrix a₁ z₁ q * b₀' →
    diagonal d' * permBlock π' * (diagonal d * permBlock π) = 1 →
    diagonal d * permBlock π * (diagonal d' * permBlock π') = 1 →
    ((∀ p, flagChange hz₂ d π a₁ z₁ q q' h p ∈ intSeries v _ ∧
      constantCoeff (flagChange hz₂ d π a₁ z₁ q q' h p) = 0) ∧
    (∀ p, flagChange hz₁ d' π' a₂ z₂ q' q h p ∈ intSeries v _ ∧
      constantCoeff (flagChange hz₁ d' π' a₂ z₂ q' q h p) = 0) ∧
    (∀ p, MvPowerSeries.subst (flagChange hz₂ d π a₁ z₁ q q' h)
      (flagChange hz₁ d' π' a₂ z₂ q' q h p) = X p) ∧
    (∀ p, MvPowerSeries.subst (flagChange hz₁ d' π' a₂ z₂ q' q h)
      (flagChange hz₂ d π a₁ z₁ q q' h p) = X p) ∧
    derivMat (flagChange hz₁ d' π' a₂ z₂ q' q h) * derivMat (flagChange hz₂ d π a₁ z₁ q q' h) = 1 ∧
    derivMat (flagChange hz₂ d π a₁ z₁ q q' h) * derivMat (flagChange hz₁ d' π' a₂ z₂ q' q h) = 1 ∧
    (∀ p p', 0 ≤ v (derivMat (flagChange hz₂ d π a₁ z₁ q q' h) p p')) ∧
    ∀ p p', 0 ≤ v (derivMat (flagChange hz₁ d' π' a₂ z₂ q' q h) p p')) ∧
    (∀ (l : Fin n × Fin h × Fin h → K) p,
      ∑ k, derivMat (flagChange hz₂ d π a₁ z₁ q q' h) p k * diagVec a₁ z₁ h l k =
        diagVec a₂ z₂ h (fun t => l (π.symm t.1, t.2)) p) ∧
    (∀ m : Fin n × Fin h × Fin h → K, ∃ l : Fin n × Fin h × Fin h → K, ∀ p,
      ∑ k, derivMat (flagChange hz₂ d π a₁ z₁ q q' h) p k * diagVec a₁ z₁ h l k =
        diagVec a₂ z₂ h m p) ∧
    ∀ p, MvPowerSeries.subst (diagRel a₁ z₁ h) (flagChange hz₂ d π a₁ z₁ q q' h p) =
      MvPowerSeries.subst (diagChange hz₂ d π a₁ z₁ q q' h) (diagRel (K := K) a₂ z₂ h p)

/-- **A cyclic change of the three flags**: the assertion on the values of `R(g)`, the change of
target with its integral formal inverse and the integral series for `D_g` and `τ`, the changes
of chart of the common flags with their inverse derivatives preserving the diagonal subspace,
and the variation of the multipliers. -/
theorem rotation_lemma (v : AddValuation K Γ₀) :
    RotationValues ∧ RotationTarget v ∧ RotationFlags v ∧ RotationDiag v := by
  refine ⟨fun n b ω hω hM => ⟨rotPosVal_strictMonge hM, rotPosVal_linearIndependent hω,
    fun g W D hg hW hWg hD hDd => rotTarget_valued hg hM hW hWg hD hDd⟩, ?_, ?_, ?_⟩
  · intro n h T hT hZ
    exact ⟨fun p => ⟨rotChange_mem hT h p, constantCoeff_rotChange hT h p⟩,
      fun W₀ W hW₀ hW₀g hW hWg e a b => rotChange_eq hT h hW₀ hW₀g hW hWg e a b,
      rotChange_formal_inverse hT hZ h, fun hU₀ hτ₀ hV₀ hT₀ hW₀ hW₀U =>
        rotation_integral hT (fun r c a b => varBlk_mem h r c a b) (fun r c => varBlk_const h r c)
          hU₀ hτ₀ hV₀ hT₀ hW₀ hW₀U⟩
  · intro n h _ a₁ z₁ a₂ z₂ π π' hz₁ hz₂ d d' q q' b₀ b₀' hcase hd hd' hw hw' hq hq' hb₀ hb₀'
      hc hc' hMM hMM'
    have hRR : InRichardson a₂ z₂ (rotRep d π a₁ z₁ q (relVar (K := K) (paramCount a₁ z₁) h)) ∧
        InRichardson a₁ z₁ (rotRep d' π' a₂ z₂ q' (relVar (K := K) (paramCount a₂ z₂) h)) := by
      rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨inRichardson_rotRep_rev hz₁ hd (isUnit_C_smul_relVar hq), ?_⟩
        have := inRichardson_rotRep_rev hz₂ hd' (isUnit_C_smul_relVar (h := h)
          (p := paramCount (Fin.revPerm * z₁) (Fin.revPerm * a₁)) hq')
        rwa [rev_mul_rev_mul, rev_mul_rev_mul] at this
      · exact ⟨inRichardson_rotRep_one hz₁ hd (isUnit_C_smul_relVar hq),
          inRichardson_rotRep_one hz₂ hd' (isUnit_C_smul_relVar hq')⟩
    have hdv := flagChange_diagVec (v := v) hz₁ hz₂ hd hw hq' hb₀ hc hRR.1
    refine ⟨flagChange_inverse hz₁ hz₂ hd hd' hw hw' hq hq' hb₀ hb₀' hc hc' hMM hMM' hRR.1 hRR.2,
      hdv, fun m => ⟨fun t => m (π t.1, t.2), fun p => ?_⟩,
      flagChange_diag (v := v) hz₁ hz₂ hd hw hq' hb₀ hc hRR.1⟩
    rw [hdv]
    simp
  · intro n h a z p
    exact ⟨(diagRel_split (v := v) p).1, (diagRel_split (v := v) p).2, (derivMat_diagRel p).1,
      (derivMat_diagRel p).2⟩

end Counting
