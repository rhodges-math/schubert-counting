module

public import SchubertCounting.Paper.CountingUniSquareRect
public import SchubertCounting.Paper.CountingUniversalTupleComputed

/-! # The tuple of Construction 7.36 is computed in polynomial time (Lemma 7.37)

The table program `FoldedTupleShape.tupleCode` runs in deterministic polynomial bit time
(`FoldedTupleShape.tupleCode_FP`). On every valid input table with size bound `s ≥ 1` its output
is the encoding of the tuple `T = ρ(T̃)` of a datum of Construction 7.36 over the coded field
`K`: the quadratic tower, the stretch generator `γ` of order `> b_γ` found among the first
`b_γ² + 1` nonzero trials, the generators of the last quadratic steps of `F^{(k)}` and
`F^{(d_z)}`, and the coded `K`-basis of `F^{(d_z)}` (`tupleCode_uniSquare`).
-/

@[expose] public section

namespace Counting.FoldedTupleShape

open Matrix Module FPFields FPLinearAlgebra Complexity LinearProgramming

noncomputable section

variable (R : FoldedTupleShape) (z : List Bool)

local notation "k" => R.base.code.K z
local notation "K" => R.working.code.K z
local notation "L" => R.conjugate.code.K z
local notation "M" => R.wrap.code.K z

attribute [local irreducible] working preConjugate conjugate preWrap wrap

/-- **Lemma 7.37** (the computed tuple). On a valid input table with `s ≥ 1`, the output of the
polynomial-time program `tupleCode` encodes the tuple of a datum `D` of Construction 7.36 over
the coded field, of size `h_* = k d_z [F : K]`. -/
theorem tupleCode_uniSquare (hv : R.base.Valid z) (hs : 0 < R.sizeBound z) :
    ∃ (_ : Fintype k) (F₁ L₁ M₁ : Type) (_ : Field F₁) (_ : Field L₁) (_ : Field M₁)
      (_ : Fintype F₁) (_ : Finite L₁) (_ : Finite M₁) (_ : Algebra k F₁) (_ : Algebra F₁ L₁)
      (_ : Algebra F₁ M₁) (_ : Algebra L₁ M₁) (_ : Algebra k M₁) (_ : IsScalarTower F₁ L₁ M₁)
      (_ : IsScalarTower k F₁ M₁) (D : UniSquareData k F₁ L₁ M₁ (R.sizeBound z) (R.active z)),
      D.size = R.tupleSize z ∧
        R.tupleCode z = FPNormRank.subCode R.base.code z (R.active z) D.size D.tuple := by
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
  let w : R.TupleData z := ⟨AK, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, T, b, hCycle, rfl, hGamma, hAlpha, hBeta, hTau, hbasis, hCoeff⟩
  have henc := TupleData.tuple_enc w hs
  let _ : Fintype k := Fintype.ofEquiv _ (A.absoluteBasis hv).equivFun.toEquiv.symm
  have hcardk : Fintype.card k = 2 ^ A.dim z := by
    rw [Fintype.card_eq_nat_card]
    exact A.card_code hv
  have hF : finrank k K = foldedWorkingDegree (Fintype.card k) (R.sizeBound z) (R.letters z) := by
    rw [e₀.finrank (A.dim_pos z) (R.working_dim z), hcardk]
    exact foldedBinaryWorkingDegree_eq (A.dim_pos z) _ _
  have hLK : finrank K L = T.m + 1 := by
    rw [hCycle, ← Module.finrank_mul_finrank K (B.code.K z) L, hP, hL, ← pow_succ,
      R.preConjugateExponent_succ hs]
    rfl
  have hMK : finrank K M = foldedOrbitCount (R.sizeBound z) (R.letters z) := by
    rw [← Module.finrank_mul_finrank K (G.code.K z) M, hQ, hM, ← pow_succ,
      R.preWrapExponent_add hs]
    rfl
  have hα' : IntermediateField.adjoin K {T.α} = ⊤ :=
    adjoin_eq_top_of_frob T.α hLK.symm T.distinct_α
  have hβ' : IntermediateField.adjoin K {T.β} = ⊤ :=
    adjoin_eq_top_of_frob T.β hMK.symm T.distinct_β
  let D := UniSquareData.ofSquare T hCycle hF hLK hMK hγ hα' hβ' b
  refine ⟨inferInstance, K, L, M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, D, ?_, ?_⟩
  · change (T.m + 1) * R.totalDegree z = R.cycle z * R.totalDegree z
    rw [hCycle]
  · rw [UniSquareData.tuple_ofSquare T hCycle hF hLK hMK hγ hα' hβ' b rfl]
    exact henc

end
end Counting.FoldedTupleShape
