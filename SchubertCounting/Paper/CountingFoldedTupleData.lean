module

public import SchubertCounting.Paper.CountingFoldedSquareModel
public import SchubertCounting.Paper.CountingFoldedTableEmbeddings

/-! # Concrete field and basis witnesses for the coded fixed tuple -/

@[expose] public section

namespace Counting.FoldedTupleShape

open Matrix Module FPFields FPLinearAlgebra Complexity LinearProgramming

noncomputable section

variable (R : FoldedTupleShape) (z : List Bool)

/-- A coefficient tower and the matching parameters of the fixed tuple program. -/
structure TupleDataOver (A W C F : FieldCode) where
  /-- The working field over the original one. -/
  kK : Algebra (A.K z) (W.K z)
  /-- The conjugation field over the working field. -/
  KL : Algebra (W.K z) (C.K z)
  /-- The wrap field over the conjugation field. -/
  LM : Algebra (C.K z) (F.K z)
  /-- The wrap field over the working field. -/
  KM : Algebra (W.K z) (F.K z)
  /-- The wrap field over the original field. -/
  kM : Algebra (A.K z) (F.K z)
  /-- The wrap inclusion factors through the conjugation field. -/
  towerKLM : @IsScalarTower (W.K z) (C.K z) (F.K z) KL.toSMul LM.toSMul KM.toSMul
  /-- The wrap inclusion factors through the working field. -/
  towerkKM : @IsScalarTower (A.K z) (W.K z) (F.K z) kK.toSMul KM.toSMul kM.toSMul
  /-- The exact square data of the interpolation and wrap theorem. -/
  square : @FoldedSquareData (W.K z) (C.K z) (F.K z) _ _ _ KL KM LM (R.sizeBound z) (R.letters z)
  /-- The relative basis used by the code for restriction of scalars. -/
  basis : @Basis (Fin (R.totalDegree z)) (A.K z) (F.K z) _ _ kM.toModule
  /-- The cycle size of the construction is the size used by the code. -/
  cycle_eq : square.m + 1 = R.cycle z
  /-- The input count of the construction is the count used by the code. -/
  inputs_eq : square.b = R.inputs z
  /-- The chosen stretch generator after embedding in the wrap field. -/
  gamma_enc : R.gammaCode z = F.enc z (KM.algebraMap square.γ)
  /-- The chosen last-step conjugation generator after embedding in the wrap field. -/
  alpha_enc : R.alphaCode z = F.enc z (LM.algebraMap square.α)
  /-- The chosen last-step wrap generator. -/
  beta_enc : R.betaCode z = F.enc z square.β
  /-- The coded action of the working-field Frobenius. -/
  tau_enc : ∀ x, R.tauCode z (F.enc z x) = F.enc z (square.τ x)
  /-- Coordinate vectors of the relative basis used to descend the tuple. -/
  basis_enc : ∀ j : Fin (R.totalDegree z),
    unitS 2 (R.wrap.dim z) (j.val * R.base.dim z) = F.enc z (basis j)
  /-- Reading relative coordinates of an encoded wrap element. -/
  coeff_enc : ∀ x (j : Fin (R.totalDegree z)),
    towerCoeffS 2 (R.base.dim z) j.val (F.enc z x) = A.enc z (basis.repr x j)

/-- The exact witness type for the tables used by the program. -/
abbrev TupleData :=
  TupleDataOver R z R.base.code R.working.code R.conjugate.code R.wrap.code

local notation "k" => R.base.code.K z
local notation "K" => R.working.code.K z
local notation "L" => R.conjugate.code.K z
local notation "M" => R.wrap.code.K z

attribute [local irreducible] working preConjugate conjugate preWrap wrap

/-- Every valid input table gives these data, using exactly the fields and parameters of the code.
-/
theorem tupleData_exists (hv : R.base.Valid z) (hs : 0 < R.sizeBound z) :
    Nonempty (R.TupleData z) := by
  let A := R.base
  let W := R.working
  let B := R.preConjugate
  let C := R.conjugate
  let G := R.preWrap
  let F := R.wrap
  obtain ⟨hw, hb, hc, hg, hf, ⟨V⟩⟩ := R.towerEmbeddings_exists z hv
  let e₀ := V.baseWorking
  let e₁ := V.workingPreConjugate
  let e₂ := V.preConjugateConjugate
  let e₃ := V.conjugatePreWrap
  let e₄ := V.preWrapWrap
  have he₀ := V.blocks_baseWorking
  have he₁ := V.blocks_workingPreConjugate
  have he₂ := V.blocks_preConjugateConjugate
  have he₃ := V.blocks_conjugatePreWrap
  have he₄ := V.blocks_preWrapWrap
  have hAW : A.dim z ≤ W.dim z := by
    rw [R.working_dim]
    exact Nat.le_mul_of_pos_left _ (foldedBinaryWorkingDegree_pos _ _ _)
  have hWB : W.dim z ≤ B.dim z := by
    rw [R.preConjugate_dim]
    exact Nat.le_mul_of_pos_left _ (by unfold preConjugateDegree; positivity)
  have hBC : B.dim z < C.dim z := by
    change R.preConjugate.dim z < R.conjugate.dim z
    rw [R.conjugate_dim]
    have := B.dim_pos z
    change 0 < R.preConjugate.dim z at this
    omega
  have hCG : C.dim z ≤ G.dim z := by
    rw [R.preWrap_dim]
    exact Nat.le_mul_of_pos_left _ (by unfold preWrapDegree; positivity)
  have hGF : G.dim z < F.dim z := by
    change R.preWrap.dim z < R.wrap.dim z
    rw [R.wrap_dim]
    have := G.dim_pos z
    change 0 < R.preWrap.dim z at this
    omega
  let eWC := e₁.comp e₂ hWB
  let eWG := eWC.comp e₃ (hWB.trans hBC.le)
  let eCF := e₃.comp e₄ hCG
  let eWF := eWC.comp eCF (hWB.trans hBC.le)
  let eAF := e₀.comp eWF hAW
  have heWC : eWC.HasBasisBlocks := e₁.comp_hasBasisBlocks e₂ he₁ he₂
    (show 0 < R.preConjugateDegree z by unfold preConjugateDegree; positivity)
    (R.preConjugate_dim z) hWB
  have heCF : eCF.HasBasisBlocks := e₃.comp_hasBasisBlocks e₄ he₃ he₄
    (show 0 < R.preWrapDegree z by unfold preWrapDegree; positivity) (R.preWrap_dim z) hCG
  have heWF : eWF.HasBasisBlocks := eWC.comp_hasBasisBlocks eCF heWC heCF
    (show 0 < R.cycle z by unfold cycle foldedCycle; positivity)
    (R.conjugate_dim_over_working hs) (hWB.trans hBC.le)
  have heAF : eAF.HasBasisBlocks := e₀.comp_hasBasisBlocks eWF he₀ heWF
    (foldedBinaryWorkingDegree_pos _ _ _) (R.working_dim z) hAW
  let AK : Algebra k K := e₀.hom.toRingHom.toAlgebra
  let _ := AK
  let _ : Algebra K (B.code.K z) := e₁.hom.toRingHom.toAlgebra
  let _ : Algebra (B.code.K z) L := e₂.hom.toRingHom.toAlgebra
  let _ : Algebra K L := eWC.hom.toRingHom.toAlgebra
  let _ : Algebra K (G.code.K z) := eWG.hom.toRingHom.toAlgebra
  let _ : Algebra (G.code.K z) M := e₄.hom.toRingHom.toAlgebra
  let _ : Algebra L M := eCF.hom.toRingHom.toAlgebra
  let _ : Algebra K M := eWF.hom.toRingHom.toAlgebra
  let _ : Algebra k M := eAF.hom.toRingHom.toAlgebra
  let _ : IsScalarTower K (B.code.K z) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower K (G.code.K z) M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Fintype K := Fintype.ofEquiv _ (W.absoluteBasis hw).equivFun.toEquiv.symm
  let _ : Fintype (B.code.K z) := Fintype.ofEquiv _ (B.absoluteBasis hb).equivFun.toEquiv.symm
  let _ : Fintype L := Fintype.ofEquiv _ (C.absoluteBasis hc).equivFun.toEquiv.symm
  let _ : Fintype (G.code.K z) := Fintype.ofEquiv _ (G.absoluteBasis hg).equivFun.toEquiv.symm
  let _ : Fintype M := Fintype.ofEquiv _ (F.absoluteBasis hf).equivFun.toEquiv.symm
  obtain ⟨γ, hγcode, hγ⟩ := R.workingGammaCode_spec hw
  let α : L := bv (C.absoluteBasis hc) (B.dim z)
  let β : M := bv (F.absoluteBasis hf) (G.dim z)
  have hα : α ∉ Set.range (algebraMap (B.code.K z) L) := B.basis_not_mem C hb hc e₂ hBC
  have hβ : β ∉ Set.range (algebraMap (G.code.K z) M) := G.basis_not_mem F hg hf e₄ hGF
  have hP : finrank K (B.code.K z) = R.preConjugateDegree z :=
    e₁.finrank (W.dim_pos z) (R.preConjugate_dim z)
  have hL : finrank (B.code.K z) L = 2 := e₂.finrank (B.dim_pos z) (R.conjugate_dim z)
  have hQ : finrank K (G.code.K z) = 2 ^ (R.preConjugateExponent z + 1 + R.preWrapExponent z) :=
    eWG.finrank (W.dim_pos z) (R.preWrap_dim_over_working hs)
  have hM : finrank (G.code.K z) M = 2 := e₄.finrank (G.dim_pos z) (R.wrap_dim z)
  let T := R.squareOfTower hs γ hγ α hα β hβ hP hL hQ hM
  have hCycle : T.m + 1 = R.cycle z := R.cycle_pred_succ z
  have hGamma : R.gammaCode z = F.code.enc z (algebraMap K M T.γ) := by
    unfold gammaCode
    rw [hγcode]
    exact W.lift_enc F hw hf eWF (hWB.trans (hBC.le.trans (hCG.trans hGF.le))) γ
  have hAlpha : R.alphaCode z = F.code.enc z (algebraMap L M T.α) := by
    have h := F.basis_enc hf (hBC.trans_le (hCG.trans hGF.le))
    have he := eCF.hom_bv (hCG.trans hGF.le) hBC
    exact h.trans (congrArg (F.code.enc z) he.symm)
  have hBeta : R.betaCode z = F.code.enc z T.β := F.basis_enc hf hGF
  have hTau (x : M) : R.tauCode z (F.code.enc z x) = F.code.enc z (T.τ x) := by
    have hCard : Fintype.card K = 2 ^ W.dim z := by
      rw [Fintype.card_eq_nat_card]; exact W.card_code hw
    change tfrob 2 (F.dim z) (F.table z) (F.code.enc z x) (W.dim z) =
      F.code.enc z (x ^ Fintype.card K)
    rw [hCard]
    exact F.frob_enc hf x (W.dim z)
  obtain ⟨b, hbasis, hCoeff⟩ := A.relativeBasis_code F hv hf eAF heAF (R.wrap_dim_over_base hs)
  exact ⟨⟨AK, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance,
    T, b, hCycle, rfl, hGamma, hAlpha, hBeta, hTau, hbasis, hCoeff⟩⟩

end
end Counting.FoldedTupleShape
