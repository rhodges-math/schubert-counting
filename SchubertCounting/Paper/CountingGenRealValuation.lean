module

public import SchubertCounting.Paper.CountingGenRealField
public import SchubertCounting.Paper.CountingGenRealDet
public import SchubertCounting.Paper.CountingGaussTransferGaussSubstitution

/-! # Proposition 5.31(ii): the valuation on `D` is the least entry valuation

Let `ν` be the Gauss valuation on `K(q, Z)`, trivial on `K`, with `ν(q_j) = γq_j` and all entries
of `Z_i` of valuation `γZ_i`. Give `𝒟(q, z)` and `K(𝐜, s)(q, z)` the Gauss valuations trivial on
`𝒟` and `K(𝐜, s)` with `q_j ↦ γq_j` and `z_{i,b} ↦ γZ_i` (`realWeights`).

* `fracEmb`: the field isomorphism `K(𝐜, s)(q, z) → Ω`; `textFrac_eq_split`: it carries the
  split image of `A ∈ 𝒟(q, z)` (Proposition 5.29) to the matrix `A ∈ Mat_h(Ω)`.
* `coordEmb`: `K(q, Z) → K(𝐜, s)(q, z)`, the change of coordinates (5.32); `fracEmb_coordEmb`:
  it is `realEmb` followed by the inverse of `fracEmb`.
* `gauss_coordEmb`: the restriction of the Gauss valuation of `K(𝐜, s)(q, z)` to `K(q, Z)` is
  `ν` (the claim in the proof of Proposition 5.31).
* `generic_realization_valuation`: **Proposition 5.31(ii)**.
-/

@[expose] public section

namespace Counting.GenReal

open MvPolynomial Matrix CyclicText GaussSeries CentralMultivar

noncomputable section

variable (k : Type) [Field k] (m : ℕ) (σq ρ : Type)

local notation "Idx" => Fin (m + 1) × Fin (m + 1)
local notation "GV" => GVar m σq ρ
local notation "E" => genField k m σq ρ
local notation "K₀" => CycField k m Empty
local notation "Ω" => CycField k m (GVar m σq ρ)
local notation "MatΩ" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m (GVar m σq ρ))
local notation "RF₀" => FractionRing (MvPolynomial (GVar m σq ρ) (CycField k m Empty))
local notation "M₀" => textBasisCoeff k m Empty

/-- The field isomorphism `K(𝐜, s)(q, z) → Ω = K(𝐜, s, q, z)`. -/
def fracEmb : RF₀ →+* Ω := IsFractionRing.lift (evalK_injective k m (GVar m σq ρ))

/-- On polynomials, `fracEmb` is evaluation `evalK`. -/
theorem fracEmb_algebraMap (P : MvPolynomial GV K₀) :
    fracEmb k m σq ρ (algebraMap _ RF₀ P) = evalK k m _ P :=
  IsFractionRing.lift_algebraMap _ _

/-- The embedding `fracEmb` is injective. -/
theorem fracEmb_injective : Function.Injective (fracEmb k m σq ρ) := (fracEmb k m σq ρ).injective

/-- The change of coordinates `K(q, Z) → K(𝐜, s)(q, z)`, `(Z_i)_{pc} ↦ ∑_b B_b(p, c) z_{i,b}`. -/
def coordEmb : E →+* RF₀ :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial GV K₀) RF₀).comp
    ((realSubst k m σq ρ).toRingHom.comp (MvPolynomial.map (algebraMap k K₀))))
    ((IsFractionRing.injective (MvPolynomial GV K₀) RF₀).comp ((realSubst_injective k m σq ρ).comp
      (MvPolynomial.map_injective _ (algebraMap k K₀).injective)))

/-- On polynomials, `coordEmb` is the substitution `realSubst`. -/
theorem coordEmb_algebraMap (f : MvPolynomial GV k) :
    coordEmb k m σq ρ (algebraMap _ E f) =
      algebraMap _ RF₀ (realSubst k m σq ρ (MvPolynomial.map (algebraMap k K₀) f)) :=
  IsFractionRing.lift_algebraMap _ _

/-- `fracEmb ∘ coordEmb = realEmb`. -/
theorem fracEmb_coordEmb (x : E) :
    fracEmb k m σq ρ (coordEmb k m σq ρ x) = realEmb k m σq ρ x := by
  have h : (fracEmb k m σq ρ).comp (coordEmb k m σq ρ) = realEmb k m σq ρ := by
    refine IsFractionRing.ringHom_ext (A := MvPolynomial GV k) fun f => ?_
    rw [RingHom.comp_apply, coordEmb_algebraMap, fracEmb_algebraMap, realEmb_algebraMap]
    rfl
  exact RingHom.congr_fun h x

/-- The weights `q_j ↦ γq_j` and `z_{i,b} ↦ γZ_i` (equally, `(Z_i)_{pc} ↦ γZ_i`). -/
def realWeights (γq : σq → ℝ) (γZ : ρ → ℝ) : GV → ℝ := Sum.elim γq fun x => γZ x.1

variable [Fintype σq] [Fintype ρ]

private theorem zcv_nonneg {L : Type*} [Field L] (c : L) : 0 ≤ zeroConstantValuation c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [zeroConstantValuation_of_ne hc]

private theorem le_val_realSubstVar (γq : σq → ℝ) (γZ : ρ → ℝ)
    (sub : GV → MvPolynomial GV K₀)
    (hsub : sub = realSubstVar k m σq ρ ∨ sub = realSubstInvVar k m σq ρ) (x : GV) :
    (realWeights m σq ρ γq γZ x : WithTop ℝ) ≤
      weightedGaussVal zeroConstantValuation (gaussCosts (realWeights m σq ρ γq γZ)) (sub x) := by
  set v := weightedGaussVal (K := K₀) zeroConstantValuation (gaussCosts (realWeights m σq ρ γq γZ))
  rcases x with j | ⟨i, pc⟩
  · rcases hsub with rfl | rfl <;>
    · change _ ≤ v (X (Sum.inl j))
      rw [show v (X (Sum.inl j)) = _ from weightedGaussVal_X _ _ _]
  · have hterm (c : K₀) (b : Idx) : (γZ i : WithTop ℝ) ≤ v (C c * X (Sum.inr (i, b))) := by
      rw [v.map_mul, show v (C c) = _ from weightedGaussVal_C _ _ c,
        show v (X (Sum.inr (i, b))) = _ from weightedGaussVal_X _ _ _]
      exact le_add_of_nonneg_left (zcv_nonneg c)
    rcases hsub with rfl | rfl
    · exact v.map_le_sum fun b _ => hterm _ b
    · exact v.map_le_sum fun b _ => hterm _ b

/-- The change of coordinates preserves the Gauss valuation of polynomials. -/
theorem weightedGauss_realSubst (γq : σq → ℝ) (γZ : ρ → ℝ) (P : MvPolynomial GV K₀) :
    weightedGauss zeroConstantValuation (gaussCosts (realWeights m σq ρ γq γZ))
        (realSubst k m σq ρ P) =
      weightedGauss zeroConstantValuation (gaussCosts (realWeights m σq ρ γq γZ)) P :=
  weightedGaussVal_aeval_eq zeroConstantValuation (realWeights m σq ρ γq γZ) _ _
    (le_val_realSubstVar k m σq ρ γq γZ _ (Or.inl rfl))
    (le_val_realSubstVar k m σq ρ γq γZ _ (Or.inr rfl))
    (fun P => by
      change (realSubstInv k m σq ρ).comp (realSubst k m σq ρ) P = P
      rw [realSubstInv_comp]
      rfl) P

/-- Extending an injective coefficient map preserves the Gauss valuation trivial on the
coefficients. -/
theorem weightedGauss_map_zcv {L L' τ : Type*} [Field L] [Field L'] (φ : L →+* L')
    (w : (τ →₀ ℕ) →+ ℝ) (f : MvPolynomial τ L) :
    weightedGauss zeroConstantValuation w (MvPolynomial.map φ f) =
      weightedGauss zeroConstantValuation w f := by
  classical
  rw [weightedGauss, weightedGauss, support_map_of_injective _ φ.injective]
  refine Finset.inf_congr rfl fun e he => ?_
  have hc := mem_support_iff.mp he
  rw [weightedTerm, weightedTerm, coeff_map, zeroConstantValuation_of_ne hc,
    zeroConstantValuation_of_ne ((map_ne_zero φ).mpr hc)]

/-- **The claim in the proof of Proposition 5.31.** The Gauss valuation of `K(𝐜, s)(q, z)`
restricts to the Gauss valuation `ν` of `K(q, Z)`. -/
theorem gauss_coordEmb (γq : σq → ℝ) (γZ : ρ → ℝ) (x : E) :
    Counting.weightedGaussFrac zeroConstantValuation (gaussCosts (realWeights m σq ρ γq γZ))
        (coordEmb k m σq ρ x) =
      Counting.weightedGaussFrac zeroConstantValuation
        (gaussCosts (realWeights m σq ρ γq γZ)) x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial GV k) x
  simp only [div_eq_mul_inv, map_mul, map_inv₀, coordEmb_algebraMap, AddValuation.map_mul,
    AddValuation.map_inv, weightedGaussFrac_algebraMap, weightedGauss_realSubst,
    weightedGauss_map_zcv]

omit [Fintype σq] [Fintype ρ] in
/-- The entry polynomials of a polynomial with coefficients in `𝒟`. -/
theorem splitTensor_entry (P : Polys (cycText k m Empty) GV) (p c : Fin (m + 1)) :
    OrderPrice.splitTensorPolynomial (AddMonoidAlgebra.mapRingHom (GV →₀ ℕ)
      (textSplit k m Empty) P) p c = entryPoly k m GV p c P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero, Matrix.zero_apply]
    apply AddMonoidAlgebra.coeff_injective
    ext α
    rw [entryPoly, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]
    rfl
  | add P Q hP hQ =>
    rw [map_add, map_add, Matrix.add_apply, hP, hQ]
    apply AddMonoidAlgebra.coeff_injective
    ext α
    rw [entryPoly, entryPoly, entryPoly, AddMonoidAlgebra.coeff_ofCoeff,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_ofCoeff, AddMonoidAlgebra.coeff_ofCoeff,
      add_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
      AddMonoidAlgebra.coeff_add, add_apply]
    exact (textEntry_add k m p c _ _).symm
  | single α A =>
    rw [AddMonoidAlgebra.mapRingHom_single, OrderPrice.splitTensorPolynomial_single]
    simp only [entryPoly, AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single,
      AddMonoidAlgebra.ofCoeff_single]
    rfl

section Order

variable [ordG : LinearOrder (GVar m σq ρ)] [@WellFoundedLT (GVar m σq ρ) ordG.toLT]

/-- The entries of the split image of `P ∈ 𝒟[q, z]` are the polynomials `entryPoly`. -/
theorem split_ofPoly_entry (P : Polys (cycText k m Empty) GV) (p c : Fin (m + 1)) :
    splitCentralFraction (textSplit k m Empty) (ofPoly P) p c =
      algebraMap (MvPolynomial GV K₀) RF₀ (entryPoly k m GV p c P) := by
  rw [splitCentralFraction_ofPoly, splitCentralPolynomial, RingHom.comp_apply, RingHom.comp_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, splitTensor_entry]

/-- The split image of `P ∈ 𝒟[q, z]`, mapped into `Ω`, is the evaluation of `P` in `D`. -/
theorem split_map_ofPoly (P : Polys (cycText k m Empty) GV) :
    (splitCentralFraction (textSplit k m Empty) (ofPoly P)).map (fracEmb k m σq ρ) =
      (evalD k m GV P : MatΩ) := by
  ext p c
  rw [Matrix.map_apply, split_ofPoly_entry, fracEmb_algebraMap, evalD_apply]

/-- `fracEmb` carries the split image of `A ∈ 𝒟(q, z)` to the matrix `A ∈ Mat_h(Ω)`. -/
theorem textFrac_eq_split (x : Frac (cycText k m Empty) GV) :
    (splitCentralFraction (textSplit k m Empty) x).map (fracEmb k m σq ρ) =
      ((textFracHom k m GV x : cycText k m GV) : MatΩ) := by
  obtain ⟨P, Q, hQ, hx⟩ := exists_clear_left x
  have hQ' : (ofPoly Q : Frac (cycText k m Empty) GV) ≠ 0 :=
    (map_ne_zero_iff _ (CentralMultivar.ofPoly_injective (D := cycText k m Empty) (ι := GV))).mpr hQ
  have hq (R : Polys (cycText k m Empty) GV) :
      (splitCentralFraction (textSplit k m Empty) (ofPoly R)).map (fracEmb k m σq ρ) =
        ((textFracHom k m GV (ofPoly R) : cycText k m GV) : MatΩ) := by
    rw [split_map_ofPoly, textFracHom_ofPoly]
  have e1 := congrArg (fun y => (splitCentralFraction (textSplit k m Empty) y).map
    (fracEmb k m σq ρ)) hx
  simp only [map_mul, Matrix.map_mul, hq] at e1
  have e2 := congrArg ((cycText k m GV).val.toRingHom.comp (textFracHom k m GV)) hx
  rw [map_mul] at e2
  have e2' : ((textFracHom k m GV (ofPoly Q) : cycText k m GV) : MatΩ) *
      ((textFracHom k m GV x : cycText k m GV) : MatΩ) =
        ((textFracHom k m GV (ofPoly P) : cycText k m GV) : MatΩ) := e2
  have hne : ((textFracHom k m GV (ofPoly Q) : cycText k m GV) : MatΩ) ≠ 0 := by
    intro h0
    exact hQ' ((textFracHom_injective k m GV) (Subtype.ext (h0.trans
      (congrArg Subtype.val (map_zero (textFracHom k m GV))).symm)))
  have hu := isUnit_of_mem_cycText k m GV (textFracHom k m GV (ofPoly Q)).2 hne
  exact hu.mul_left_cancel (e1.trans e2'.symm)

end Order

/-- **Proposition 5.31(ii).** Let `ν` be the Gauss valuation on `K(q, Z)` trivial on `K` with
`ν(q_j) = γq_j` and every entry of `Z_i` of valuation `γZ_i`. There is a valuation `μ` on `D`
with `μ(A) = min_{ij} ν(A_ij)` for every `A ∈ D` whose entries are the images of
`(A_ij) ∈ Mat_h(K(q, Z))`. -/
theorem generic_realization_valuation (γq : σq → ℝ) (γZ : ρ → ℝ) :
    ∃ μ : AddValuation (cycText k m GV) (WithTop ℝ),
      ∀ (A : cycText k m GV) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) E),
        (A : MatΩ) = B.map (realEmb k m σq ρ) →
        μ A = Finset.univ.inf fun ij : Idx => Counting.weightedGaussFrac zeroConstantValuation
          (gaussCosts (realWeights m σq ρ γq γZ)) (B ij.1 ij.2) := by
  let _ : LinearOrder GV := LinearOrder.lift' (Fintype.equivFin GV) (Fintype.equivFin GV).injective
  have _ : WellFoundedLT GV := Finite.to_wellFoundedLT
  let w := gaussCosts (realWeights m σq ρ γq γZ)
  refine ⟨(fractionGaussValue w).comap (textFrac k m GV).symm.toRingHom, fun A B hAB => ?_⟩
  let x := (textFrac k m GV).symm A
  have hx : textFracHom k m GV x = A := (textFrac k m GV).apply_symm_apply A
  change fractionGaussValue w x = _
  rw [← (generic_text k m Empty w x).1]
  refine Finset.inf_congr rfl fun ij _ => ?_
  have hM := congrFun (congrFun (textFrac_eq_split k m σq ρ x) ij.1) ij.2
  rw [hx] at hM
  rw [hAB, Matrix.map_apply, Matrix.map_apply, ← fracEmb_coordEmb] at hM
  rw [fracEmb_injective k m σq ρ hM, gauss_coordEmb]

end

end Counting.GenReal
