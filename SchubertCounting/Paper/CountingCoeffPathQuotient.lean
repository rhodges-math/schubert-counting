module

public import SchubertCounting.Paper.CountingCoeffPathObservable
public import SchubertCounting.Paper.CountingRankEvalDomainFactor

/-!
# Quotient pencils in coordinates

For equal-dimensional invariant source and target subspaces, choose coordinates on the two
quotients. The projected coefficient maps form a square pencil and commute with the two
quotient projections.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module MulOpposite

variable {E F : Type*} [DivisionRing E] {s n : ℕ}

private theorem mulVecRight_linMat {a b : Type*} [Fintype a] [DecidableEq a]
    (f : (a → E) →ₗ[Eᵐᵒᵖ] (b → E)) : mulVecRight (linMat f) = f :=
  LinearMap.ext fun x => linMat_mulVec f x

/-- A pair of equal-dimensional invariant subspaces admits compatible quotient coefficients. -/
theorem exists_quotient_pencil (C : F → Matrix (Fin s) (Fin s) E)
    (U V : Submodule Eᵐᵒᵖ (Fin s → E)) (hUV : finrank Eᵐᵒᵖ U = finrank Eᵐᵒᵖ V)
    (hC : ∀ f, U.map (mulVecRight (C f)) ≤ V) :
    let d := finrank Eᵐᵒᵖ ((Fin s → E) ⧸ U)
    ∃ (Q P : Matrix (Fin d) (Fin s) E) (C' : F → Matrix (Fin d) (Fin d) E),
      Function.Surjective (mulVecRight Q) ∧ Function.Surjective (mulVecRight P) ∧
      rightKer Q = U ∧ rightKer P = V ∧ ∀ f, C' f * Q = P * C f := by
  let d := finrank Eᵐᵒᵖ ((Fin s → E) ⧸ U)
  have hdim : finrank Eᵐᵒᵖ ((Fin s → E) ⧸ V) = d := by
    have hU := Submodule.finrank_quotient_add_finrank U
    have hV := Submodule.finrank_quotient_add_finrank V
    dsimp [d]
    omega
  let e : ((Fin s → E) ⧸ U) ≃ₗ[Eᵐᵒᵖ] (Fin d → E) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_columns, Fintype.card_fin])
  let e' : ((Fin s → E) ⧸ V) ≃ₗ[Eᵐᵒᵖ] (Fin d → E) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_columns, Fintype.card_fin, hdim])
  let q := e.toLinearMap.comp U.mkQ
  let p := e'.toLinearMap.comp V.mkQ
  let Q := linMat q
  let P := linMat p
  have hQ : mulVecRight Q = q := mulVecRight_linMat q
  have hP : mulVecRight P = p := mulVecRight_linMat p
  have hQU : rightKer Q = U := by
    rw [rightKer, hQ]
    ext x
    simp [q]
  have hPV : rightKer P = V := by
    rw [rightKer, hP]
    ext x
    simp [p]
  let L (f : F) := (mulVecRight P).comp (mulVecRight (C f))
  have hKill (f : F) : U ≤ LinearMap.ker (L f) := by
    intro x hx
    have hy : C f *ᵥ x ∈ V := hC f ⟨x, hx, rfl⟩
    rw [← hPV] at hy
    exact mem_rightKer.mp hy
  let c (f : F) := (U.liftQ (L f) (hKill f)).comp e.symm.toLinearMap
  refine ⟨Q, P, fun f => linMat (c f), ?_, ?_, hQU, hPV, fun f => ?_⟩
  · rw [hQ]
    exact e.surjective.comp U.mkQ_surjective
  · rw [hP]
    exact e'.surjective.comp V.mkQ_surjective
  · refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change mulVecRight (linMat (c f)) (mulVecRight Q x) = L f x
    rw [mulVecRight_linMat, hQ]
    change U.liftQ (L f) (hKill f) (e.symm (e (U.mkQ x))) = L f x
    rw [LinearEquiv.symm_apply_apply]
    exact Submodule.liftQ_apply U (L f) x

/-- A square quotient intertwined with a full square is full when its target projection is
surjective. -/
theorem quotient_pencil_isUnit {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] {L : Matrix a a E} (hL : IsUnit L)
    {Q P : Matrix b a E} (hP : Function.Surjective (mulVecRight P))
    {R : Matrix b b E} (hR : R * Q = P * L) : IsUnit R := by
  obtain ⟨A, rfl⟩ := hL
  have hsurj : Function.Surjective (mulVecRight R) := by
    intro x
    obtain ⟨y, rfl⟩ := hP x
    refine ⟨Q *ᵥ ((↑A⁻¹ : Matrix a a E) *ᵥ y), ?_⟩
    simp only [mulVecRight_apply, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc R, hR, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hinj := LinearMap.injective_iff_surjective.mpr hsurj
  exact (isUnit_iff_mulVec_eq_zero R).2 fun x hx =>
    hinj (hx.trans (Matrix.mulVec_zero R).symm)

/-- The projection of the full inverse is the quotient inverse applied to the projected target. -/
theorem quotient_pencil_inverse {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] {L Li : Matrix a a E} (hL : L * Li = 1)
    {R Ri : Matrix b b E} (hR : Ri * R = 1)
    {Q P : Matrix b a E} (he : R * Q = P * L) : Q * Li = Ri * P := by
  calc
    _ = Ri * (R * Q) * Li := by rw [← Matrix.mul_assoc Ri, hR, Matrix.one_mul]
    _ = _ := by rw [he, Matrix.mul_assoc Ri, Matrix.mul_assoc P, hL, Matrix.mul_one]

/-- A row vanishing on the kernel of a surjective projection factors through it. -/
theorem row_factors_through_quotient (Q : Matrix (Fin n) (Fin s) E)
    (hQ : Function.Surjective (mulVecRight Q)) (u : Fin s → E)
    (hu : rightKer Q ≤ rowKernel u) :
    ∃ u' : Fin n → E, replicateRow Unit u' * Q = replicateRow Unit u := by
  obtain ⟨f, hf⟩ := LinearMap.exists_rightInverse_of_surjective (mulVecRight Q)
    (LinearMap.range_eq_top.mpr hQ)
  let Qi := linMat f
  have hQi : Q * Qi = 1 := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [← Matrix.mulVec_mulVec, linMat_mulVec, Matrix.one_mulVec]
    exact congrArg (· x) hf
  refine ⟨u ᵥ* Qi, ?_⟩
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  have hz : x - Qi *ᵥ (Q *ᵥ x) ∈ rightKer Q := by
    have hy (z : Fin n → E) : Q *ᵥ (Qi *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, hQi, Matrix.one_mulVec]
    rw [mem_rightKer, Matrix.mulVec_sub, hy, sub_self]
  have hOut := hu hz
  change replicateRow Unit u *ᵥ (x - Qi *ᵥ (Q *ᵥ x)) = 0 at hOut
  rw [Matrix.mulVec_sub, sub_eq_zero] at hOut
  change ((replicateRow Unit u * Qi) * Q) *ᵥ x = _
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hOut.symm

/-- Quotient projections commute with every path when they commute with the corresponding
inverse copy blocks and coefficient maps. -/
theorem affinePath_quotient_intertwines {α : Type*}
    (C : F → Matrix (Fin s) (Fin s) E) (C' : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin s × α) (Fin s × α) E) (A' : Matrix (Fin n × α) (Fin n × α) E)
    (Q P : Matrix (Fin n) (Fin s) E) (hC : ∀ f, C' f * Q = P * C f)
    (hA : ∀ a b, Q * copyBlock A a b = copyBlock A' a b * P)
    (a b : α) (es : List (F × α × α)) :
    Q * affinePath C A a es b = affinePath C' A' a es b * P := by
  induction es generalizing a with
  | nil => exact hA a b
  | cons e es ih =>
    calc
      _ = (Q * copyBlock A a e.2.1) * C e.1 * affinePath C A e.2.2 es b := by
        simp only [affinePath, Matrix.mul_assoc]
      _ = copyBlock A' a e.2.1 * (P * C e.1) * affinePath C A e.2.2 es b := by
        rw [hA]
        simp only [Matrix.mul_assoc]
      _ = (copyBlock A' a e.2.1 * C' e.1) * (Q * affinePath C A e.2.2 es b) := by
        rw [← hC]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [ih]; simp only [affinePath, Matrix.mul_assoc]

/-- A scalar path is preserved by quotienting when both end maps factor through the
projections. -/
theorem affinePathValue_quotient {α : Type*}
    (C : F → Matrix (Fin s) (Fin s) E) (C' : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin s × α) (Fin s × α) E) (A' : Matrix (Fin n × α) (Fin n × α) E)
    (Q P : Matrix (Fin n) (Fin s) E) (hC : ∀ f, C' f * Q = P * C f)
    (hA : ∀ a b, Q * copyBlock A a b = copyBlock A' a b * P)
    (u : Fin n → E) (v : Fin s → E) (a b : α) (es : List (F × α × α)) :
    affinePathValue C A (u ᵥ* Q) v a es b = affinePathValue C' A' u (P *ᵥ v) a es b := by
  change (replicateRow Unit u * Q * affinePath C A a es b * replicateCol Unit v) () () =
    (replicateRow Unit u * affinePath C' A' a es b * (P * replicateCol Unit v)) () ()
  rw [Matrix.mul_assoc (replicateRow Unit u) Q, affinePath_quotient_intertwines C C' A A' Q P hC hA]
  simp only [Matrix.mul_assoc]

end Counting
