module

public import SchubertCounting.Paper.CountingFormulaLiftData
public import SchubertCounting.Paper.CountingPuiseux

/-!
# The `|det 𝓔|` solutions of a consistent label (proof of Theorem 1.5)

Conversely, fix a consistent label and seek parameters `q` of values `W` satisfying the `ℓ(w)`
remaining equations. Substituting `q = s^W r` (`r` units of the valuation ring), the chart
solutions with values `W` correspond to the solutions of the normalized system
(`chartSolution_scaled_iff`); reducing, these correspond to the solutions on the torus of the
reduced equations, each lifting uniquely by Hensel lifting since the Jacobian there is
invertible; and there are `|det 𝓔|` of those (`card_torusZeros`).
* `card_labelSolutions`: the chart solutions with values `W` are `|det 𝓔|` in number.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux

/-- The residue of a value is the value of the reduction at the residues. -/
theorem residue_eval {b : ℕ} {σ : Type*} (F : MvPolynomial σ (integers b))
    (r : σ → integers b) :
    residue b (MvPolynomial.eval r F) =
      MvPolynomial.eval (fun i => residue b (r i)) (F.map (residue b)) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}
  {L : Label n (numParams a a' z)} (hL : L.IsLabel z) (hA : IsConsistent a a' z ω L)
  {T : Matrix (Fin n) (Fin n) (IterPuiseux b)} (hT : IsValuedTarget ω T)

/-- The `k`th equation of the normalized system: the equation at the `k`th nonanchor. -/
noncomputable def liftSystem (k : Fin (numParams a a' z)) :
    MvPolynomial (Fin (numParams a a' z)) (integers b) :=
  labelPoly hT.2 L (L.values ω) (L.nonAnchorAt hL.card_nonAnchor k)

/-- The first constant `A_k = g⁰_{e_k} c_Δ` of the `k`th reduced equation. -/
noncomputable def liftA (k : Fin (numParams a a' z)) : ℂ :=
  residue b (targetNorm hT.2 (L.nonAnchorAt hL.card_nonAnchor k)) *
    (anchorDet a a' z L).coeff (lowExp (L.values ω) (anchorDet a a' z L))

/-- The second constant `B_k = g⁰_{j(e_k)} c_D` of the `k`th reduced equation. -/
noncomputable def liftB (k : Fin (numParams a a' z)) : ℂ :=
  residue b (targetNorm hT.2 (L.anchor (L.nonAnchorAt hL.card_nonAnchor k))) *
    (cramerNum a a' z L (L.nonAnchorAt hL.card_nonAnchor k)
      (labelCol hL (L.nonAnchorAt hL.card_nonAnchor k))).coeff
      (lowExp (L.values ω) (cramerNum a a' z L (L.nonAnchorAt hL.card_nonAnchor k)
        (labelCol hL (L.nonAnchorAt hL.card_nonAnchor k))))

variable (ω L) in
/-- The exponent `β` of the lowest term of `det M_J`. -/
noncomputable def liftβ (_k : Fin (numParams a a' z)) : Fin (numParams a a' z) →₀ ℕ :=
  lowExp (L.values ω) (anchorDet a a' z L)

variable (ω) in
/-- The exponent `γ_k` of the lowest term of `D_{e_k j(e_k)}`. -/
noncomputable def liftγ (k : Fin (numParams a a' z)) : Fin (numParams a a' z) →₀ ℕ :=
  lowExp (L.values ω) (cramerNum a a' z L (L.nonAnchorAt hL.card_nonAnchor k)
    (labelCol hL (L.nonAnchorAt hL.card_nonAnchor k)))

include hA in
/-- **The reduced system** is `A_k r^β - B_k r^{γ_k}`. -/
theorem map_liftSystem (hω : LinearIndependent ℚ ω) (k : Fin (numParams a a' z)) :
    (liftSystem hL hT k).map (residue b) =
      torusPoly (liftA hL hT k) (liftB hL hT k) (liftβ ω L k) (liftγ ω hL k) :=
  map_residue_labelPoly hT.2 L (L.values ω) (Label.linearIndependent_values hL hω) hA.1
    (anchorRows_labelCol hL _) (cramerNum_labelCol_ne hL hA _) (labelShift_labelCol hL hA _)
    fun f hf hN => labelShift_pos hL hA _ f hf hN

include hA in
/-- The constants `A_k` are nonzero. -/
theorem liftA_ne (k : Fin (numParams a a' z)) : liftA hL hT k ≠ 0 :=
  mul_ne_zero (residue_targetNorm_ne hT.2 _)
    (MvPolynomial.mem_support_iff.1 (lowExp_mem _ hA.1))

include hA in
/-- The constants `B_k` are nonzero. -/
theorem liftB_ne (k : Fin (numParams a a' z)) : liftB hL hT k ≠ 0 :=
  mul_ne_zero (residue_targetNorm_ne hT.2 _)
    (MvPolynomial.mem_support_iff.1 (lowExp_mem _ (cramerNum_labelCol_ne hL hA _)))

include hA in
/-- **The exponent matrix of the reduced system is `𝓔`.** -/
theorem torusExp_eq_exponentMatrix (hω : LinearIndependent ℚ ω) :
    torusExp (liftβ ω L) (liftγ ω hL) = L.exponentMatrix := by
  refine Matrix.ext fun k j => ?_
  rw [Label.exponentMatrix_apply hL, ← lowExp_sub_eq_row hL hA hω]
  rfl

end Counting
