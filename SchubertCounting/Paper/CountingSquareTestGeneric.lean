module

public import SchubertCounting.Paper.CountingOrderPriceCentralLaur
public import SchubertCounting.Paper.CountingFixedJoinScalarCentralGeneric
public import SchubertCounting.Paper.CountingRankSecondTens
public import SchubertCounting.Paper.CountingRankSecondCentral

/-! # Generic evaluation at size `H`

For an affine pencil `L(X) = A_0 ⊗ Id_H + ∑_i A_i ⊗ X_i` over a division ring `E`, the generic
evaluation at size `H` is `L(X)` over `E(X)` (`Frac E ν`, `ν = Fin l × Fin H × Fin H`), where
`X_i` are the generic matrices of `scalarCentralTuple`. It is `sqGeneric A H`.

* `generic_of_specialization`: if `L(Y)` is invertible for a tuple `Y` of central `K`-matrices,
  then `L` is generically invertible at that size. This is the final step of (iii) ⇒ (i) of
  Proposition 7.40: translating `X ↦ Y + X` and grading by total degree turns `L(X)` into
  `L(Y) + z ∑_i A_i ⊗ X_i` over `E(X)((z))`, invertible since `L(Y)` is.
* `dimension_loss_rank` is Lemma 7.38 with (7.39): a dimension loss `b₀ > 0` over a division
  ring `E₁ ⊇ E` (the text's `𝔅_{K_1}`) gives `rank L(X) ≤ (a - b₀) H`.
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Module SkewFields FixedJoin

noncomputable section

variable {E : Type*} [DivisionRing E] {ν : Type*}

section Translate

/-- A constant polynomial with a central coefficient is central in the polynomial ring. -/
theorem sqConst_mem_center (c : E) (hc : c ∈ Subring.center E) :
    (AddMonoidAlgebra.single 0 c : Polys E ν) ∈ Subring.center (Polys E ν) := by
  rw [Subring.mem_center_iff]
  intro g
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, mul_add, hf, hg]
  | single e d =>
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero,
      zero_add, Subring.mem_center_iff.mp hc d]

/-- Each variable `X_v` is central in the polynomial ring. -/
theorem sqVar_mem_center (v : ν) :
    (AddMonoidAlgebra.single (Finsupp.single v 1) 1 : Polys E ν) ∈
      Subring.center (Polys E ν) := by
  rw [Subring.mem_center_iff]
  intro g
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, mul_add, hf, hg]
  | single e d =>
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, one_mul,
      add_comm]

/-- The central element `X_v + c_v` of the polynomial ring. -/
def sqShiftVar (c : ν → E) (hc : ∀ v, c v ∈ Subring.center E) (v : ν) :
    Subring.center (Polys E ν) :=
  ⟨AddMonoidAlgebra.single (Finsupp.single v 1) 1 + AddMonoidAlgebra.single 0 (c v),
    add_mem (sqVar_mem_center v) (sqConst_mem_center _ (hc v))⟩

/-- The monoid map sending the monomial `X^e` to the central product `∏_v (X_v + c_v)^{e_v}`. -/
def sqShiftMonomial (c : ν → E) (hc : ∀ v, c v ∈ Subring.center E) :
    Multiplicative (ν →₀ ℕ) →* Subring.center (Polys E ν) where
  toFun e := (Multiplicative.toAdd e).prod fun v k => sqShiftVar c hc v ^ k
  map_one' := Finsupp.prod_zero_index
  map_mul' _ _ := Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- Constants commute with the translated monomials. -/
theorem sqShift_commute (c : ν → E) (hc : ∀ v, c v ∈ Subring.center E) (x : E)
    (e : Multiplicative (ν →₀ ℕ)) :
    Commute (AddMonoidAlgebra.singleZeroRingHom x : Polys E ν)
      (((Subring.center (Polys E ν)).subtype.toMonoidHom.comp (sqShiftMonomial c hc)) e) :=
  Subring.mem_center_iff.mp (sqShiftMonomial c hc e).2 _

/-- The translation `X_v ↦ X_v + c_v` of the central polynomial ring. -/
def sqTranslatePoly (c : ν → E) (hc : ∀ v, c v ∈ Subring.center E) : Polys E ν →+* Polys E ν :=
  AddMonoidAlgebra.liftNCRingHom AddMonoidAlgebra.singleZeroRingHom
    ((Subring.center (Polys E ν)).subtype.toMonoidHom.comp (sqShiftMonomial c hc))
    (sqShift_commute c hc)

/-- The translation fixes the constants. -/
theorem sqTranslatePoly_const (c : ν → E) (hc : ∀ v, c v ∈ Subring.center E) (x : E) :
    sqTranslatePoly c hc (AddMonoidAlgebra.single 0 x) = AddMonoidAlgebra.single 0 x := by
  rw [sqTranslatePoly, AddMonoidAlgebra.liftNCRingHom_single]
  simp [sqShiftMonomial]

/-- The translation sends `X_v` to `X_v + c_v`. -/
theorem sqTranslatePoly_var (c : ν → E) (hc : ∀ v, c v ∈ Subring.center E) (v : ν) :
    sqTranslatePoly c hc (AddMonoidAlgebra.single (Finsupp.single v 1) 1) =
      AddMonoidAlgebra.single (Finsupp.single v 1) 1 + AddMonoidAlgebra.single 0 (c v) := by
  rw [sqTranslatePoly, AddMonoidAlgebra.liftNCRingHom_single]
  change AddMonoidAlgebra.single 0 1 *
    (((Finsupp.single v 1).prod fun v k => sqShiftVar c hc v ^ k : Subring.center _) :
      Polys E ν) = _
  rw [Finsupp.prod_single_index (h := fun v k => sqShiftVar c hc v ^ k) (pow_zero _), pow_one,
    ← AddMonoidAlgebra.one_def, one_mul]
  rfl

private theorem sqNeg_center (c : ν → E) (hc : ∀ v, c v ∈ Subring.center E) (v : ν) :
    -c v ∈ Subring.center E := neg_mem (hc v)

private theorem sqTranslate_inverse (c : ν → E) (hc : ∀ v, c v ∈ Subring.center E) :
    (sqTranslatePoly (fun v => -c v) (sqNeg_center c hc)).comp (sqTranslatePoly c hc) =
      RingHom.id _ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro b
    simp [sqTranslatePoly_const]
  · intro e
    induction e using Finsupp.induction with
    | zero =>
      rw [← AddMonoidAlgebra.one_def, map_one]
      rfl
    | single_add v k e _ _ ih =>
      have hs : (AddMonoidAlgebra.single (Finsupp.single v k + e) (1 : E) : Polys E ν) =
          AddMonoidAlgebra.single (Finsupp.single v 1) 1 ^ k * AddMonoidAlgebra.single e 1 := by
        rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one,
          Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_mul, map_pow]
      change _ * ((sqTranslatePoly (fun v => -c v) _).comp (sqTranslatePoly c hc)) _ = _
      rw [ih]
      simp only [RingHom.coe_comp, Function.comp_apply, sqTranslatePoly_var, map_add,
        sqTranslatePoly_const, RingHom.id_apply]
      rw [add_assoc, ← AddMonoidAlgebra.single_add, neg_add_cancel, AddMonoidAlgebra.single_zero,
        add_zero]

/-- The translation `X_v ↦ X_v + c_v` of the central polynomial ring is injective. -/
theorem sqTranslatePoly_injective (c : ν → E) (hc : ∀ v, c v ∈ Subring.center E) :
    Function.Injective (sqTranslatePoly c hc) := fun p q h => by
  have := congrArg (sqTranslatePoly (fun v => -c v) (sqNeg_center c hc)) h
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, sqTranslate_inverse] at this
  exact this

variable [Fintype ν]

/-- The translation `X_v ↦ X_v + c_v` of the central fractions `E(X)`. -/
def sqTranslate (c : ν → E) (hc : ∀ v, c v ∈ Subring.center E) : Frac E ν →+* Frac E ν :=
  lift (ofPoly.comp (sqTranslatePoly c hc)) fun _ hp => isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff (ofPoly.comp (sqTranslatePoly c hc))
      (ofPoly_injective.comp (sqTranslatePoly_injective c hc))).mpr hp)

/-- On polynomials the translation of fractions is the polynomial translation. -/
theorem sqTranslate_ofPoly (c : ν → E) (hc : ∀ v, c v ∈ Subring.center E) (p : Polys E ν) :
    sqTranslate c hc (ofPoly p) = ofPoly (sqTranslatePoly c hc p) := by
  rw [sqTranslate, lift_ofPoly]
  rfl

end Translate

variable {l a H : ℕ}

/-- The generic evaluation `L(X) = A_0 ⊗ Id_H + ∑_i A_i ⊗ X_i` over `E(X)` at size `H`. -/
def sqGeneric (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (H : ℕ) :
    Matrix (Fin a × Fin H) (Fin a × Fin H) (Frac E (FoldedPassiveVar l H)) :=
  divisionPencilTensor foldedFractionConst A (scalarCentralTuple E l H)

/-- The total degree of a monomial. -/
private def sqDegree : (FoldedPassiveVar l H →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom fun _ => Nat.castAddMonoidHom ℤ

private theorem sqDegree_single (v : FoldedPassiveVar l H) :
    sqDegree (Finsupp.single v 1) = 1 := by
  simp [sqDegree]

variable {K : Type*} [Field K] [Algebra K E]

/-- If `L(Y)` is invertible for central `K`-matrices `Y_i` of size `H`, then `L` is
generically invertible at size `H`. -/
theorem generic_of_specialization (A : Option (Fin l) → Matrix (Fin a) (Fin a) E)
    (Y : Fin l → Matrix (Fin H) (Fin H) K) (hY : IsUnit (tensMat A (optLetter Y))) :
    IsUnit (sqGeneric A H) := by
  classical
  let c : FoldedPassiveVar l H → E := fun v => algebraMap K E (Y v.1 v.2.1 v.2.2)
  have hc (v : FoldedPassiveVar l H) : c v ∈ Subring.center E :=
    Subring.mem_center_iff.mpr fun g => (Algebra.commutes _ g).symm
  let κ : E →+* Frac E (FoldedPassiveVar l H) := foldedFractionConst
  let W : Frac E (FoldedPassiveVar l H) →+* Laur (Frac E (FoldedPassiveVar l H)) :=
    OrderPrice.weightedCentralFraction sqDegree
  let Φ : Frac E (FoldedPassiveVar l H) →+* Laur (Frac E (FoldedPassiveVar l H)) :=
    W.comp (sqTranslate c hc)
  let P₀ := (tensMat A (optLetter Y)).map κ
  let P₁ := divisionPencilTensor κ (fun i => A (some i)) fun i => scalarCentralTuple E l H (some i)
  have hκ (x : E) : Φ (foldedFractionConst x) = MNSeries.C (κ x) := by
    change W (sqTranslate c hc (ofPoly (AddMonoidAlgebra.single 0 x))) = _
    rw [sqTranslate_ofPoly, sqTranslatePoly_const]
    exact OrderPrice.weightedCentralFraction_constant sqDegree x
  have hX (v : FoldedPassiveVar l H) :
      Φ (ofPoly (AddMonoidAlgebra.single (Finsupp.single v 1) (1 : E))) =
        MNSeries.C (κ (algebraMap K E (Y v.1 v.2.1 v.2.2))) + piPow 1 *
          MNSeries.C (ofPoly (AddMonoidAlgebra.single (Finsupp.single v 1) (1 : E))) := by
    change W (sqTranslate c hc _) = _
    rw [sqTranslate_ofPoly, sqTranslatePoly_var, map_add, map_add, add_comm]
    congr 1
    · exact OrderPrice.weightedCentralFraction_constant sqDegree (c v)
    · have h := OrderPrice.weightedCentralFraction_monomial (D := E) sqDegree (Finsupp.single v 1)
      rw [sqDegree_single] at h
      exact h
  have hone (r t : Fin H) : Φ ((1 : Matrix (Fin H) (Fin H) (Frac E (FoldedPassiveVar l H))) r t) =
      MNSeries.C (κ (algebraMap K E ((1 : Matrix (Fin H) (Fin H) K) r t))) := by
    by_cases hrt : r = t <;> simp [hrt, Matrix.one_apply]
  have hEq : (sqGeneric A H).map Φ = affZ P₀ P₁ := by
    refine Matrix.ext fun ⟨p, r⟩ ⟨q, t⟩ => ?_
    simp only [sqGeneric, divisionPencilTensor, Matrix.map_apply, affZ, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, P₀, P₁, tensMat, Fintype.sum_option, scalarCentralTuple,
      optLetter, Option.elim, Matrix.of_apply]
    simp only [map_add, map_mul, map_sum, hκ, hone, hX, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← piPow_comm]
  have h₀ : IsUnit P₀ := hY.map κ.mapMatrix
  have hZ : IsUnit (affZ P₀ P₁) :=
    isUnit_affZ_of_isUnit (K := Subring.center (Frac E (FoldedPassiveVar l H))) P₀ P₁ 0
      (by rwa [zero_smul, add_zero])
  rw [← hEq] at hZ
  exact (SkewFields.isUnit_map_iff Φ _).mp hZ

/-- Coefficient maps send generic evaluations to generic evaluations. -/
theorem sqGeneric_map {E₁ : Type*} [DivisionRing E₁] (f : E →+* E₁)
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) :
    (sqGeneric A H).map (mapCoeffs f) = sqGeneric (fun i => (A i).map f) H := by
  refine Matrix.ext fun ⟨p, r⟩ ⟨q, t⟩ => ?_
  simp only [sqGeneric, divisionPencilTensor, Matrix.map_apply, map_sum, map_mul,
    foldedFraction_map_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  cases i with
  | none =>
    by_cases hrt : r = t <;> simp [scalarCentralTuple, optLetter, hrt]
  | some i =>
    simp [scalarCentralTuple, optLetter, mapCoeffs_ofPoly, AddMonoidAlgebra.mapRingHom_single]

/-- **Lemma 7.38** with (7.39). If for a division ring `E₁ ⊇ E` some right subspace
`U ⊆ E₁^a` has `b₀ = dim U - dim(∑_i A_i U) > 0`, then for every `H` the generic evaluation of
`L(X) = A_0 + ∑_i A_i X_i` at size `H` has `rank L(X) ≤ (a - b₀) H`. -/
theorem dimension_loss_rank {E₁ : Type*} [DivisionRing E₁] (f : E →+* E₁)
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (U : Submodule E₁ᵐᵒᵖ (Fin a → E₁))
    (H : ℕ) :
    (rightRank (sqGeneric A H) : ℤ) ≤ (a - defect (fun i => (A i).map f) U) * H := by
  rw [← rightRank_map_ringHom (mapCoeffs f), sqGeneric_map]
  exact divisionPencilTensor_rank_bound _ _ _ (fun i p q x => scalarCentralTuple_comm i p q x) U

/-- Consequently a dimension loss over `E₁` prevents generic invertibility at every size
`H ≥ 1`. -/
theorem not_generic_of_loss {E₁ : Type*} [DivisionRing E₁] (f : E →+* E₁)
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (U : Submodule E₁ᵐᵒᵖ (Fin a → E₁))
    (hU : finrank E₁ᵐᵒᵖ (imgSum (fun i => (A i).map f) U) < finrank E₁ᵐᵒᵖ U) {H : ℕ}
    (hH : 0 < H) : ¬ IsUnit (sqGeneric A H) := by
  intro hu
  have hr := dimension_loss_rank f A U H
  have hn := (isUnit_iff_rightNullity_eq_zero _).mp hu
  have hs := rightRank_add_rightNullity (sqGeneric A H)
  rw [hn, add_zero, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hs
  rw [hs, defect] at hr
  have hb : (0 : ℤ) < finrank E₁ᵐᵒᵖ U - finrank E₁ᵐᵒᵖ (imgSum (fun i => (A i).map f) U) := by
    omega
  push_cast at hr
  nlinarith

end

end Counting
