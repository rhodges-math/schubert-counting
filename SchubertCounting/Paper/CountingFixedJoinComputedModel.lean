module

public import SchubertCounting.Paper.CountingUniversalTupleComputedFraction
public import SchubertCounting.Paper.CountingUniversalTupleComputedSplit
public import SchubertCounting.Paper.CountingUniversalTuplePassiveComputed
public import SchubertCounting.Paper.CountingFixedJoinComputedModelData

/-! # The signed product model for the computed binary tuples -/

@[expose] public section

namespace Counting.FoldedTupleShape

open CentralMultivar FixedJoin Matrix SkewFields

noncomputable section

attribute [local irreducible] cycS

/-- The cyclic coefficient ring with adjoined central rational variables is a division ring. -/
local instance fixedJoinModelCyclicFractionDivisionRing (k ι : Type*) [Field k] [Fintype ι]
    (m : ℕ) : DivisionRing (Frac (RationalCyclicDivision k m) ι) :=
  foldedFractionDivisionRing (RationalCyclicDivision k m) ι

private local instance splitLaurField (k : Type*) [Field k] (m : ℕ) :
    Field (Laur (RationalVarField k (Fin (m + 1)))) :=
  Laurent.instField (RationalVarField k (Fin (m + 1)))

private local instance splitVarField (k ι : Type*) [Field k] (m : ℕ) :
    Field (RationalVarField (Laur (RationalVarField k (Fin (m + 1)))) ι) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial ι (Laur (RationalVarField k (Fin (m + 1)))))))

/-- The exact coded two tuples admit the split model required by the signed product
algorithm. The passive generic field can use its own larger bound. -/
theorem exists_productScalarModel (RX RY : FoldedTupleShape) (z : List Bool)
    (hBase : RY.base = RX.base) (hv : RX.base.Valid z) {s : ℕ} (hs : 0 < s)
    (hXBound : s + 1 ≤ RX.sizeBound z)
    (hYBound : 4 * RX.tupleSize z * s + 1 ≤ RY.sizeBound z) :
    ∃ m : ℕ,
      let E := RX.base.code.K z
      let ν := FoldedPassiveVar (RY.active z) (m + 1)
      let D := Frac (RationalCyclicDivision E m) ν
      let K := RationalVarField (Laur (RationalVarField E (Fin (m + 1)))) ν
      letI := foldedCyclicFractionAlgebra (ι := ν) E m
      ∃ M : ProductScalarModel E D K (Fin (RX.active z)) (Fin (RY.active z))
          s (RX.tupleSize z) (RY.tupleSize z) (m + 1),
        RX.tupleCode z = FPNormRank.subCode RX.base.code z (RX.active z) (RX.tupleSize z) M.TX ∧
        RY.tupleCode z = FPNormRank.subCode RX.base.code z (RY.active z) (RY.tupleSize z) M.TY ∧
        M.eX.val = 0 ∧ M.eY.val = 0 ∧
        PreservesFullness (RingHom.id (FreeExtension E (Fin (RY.active z))))
          (fun l => (optLetter M.TX l).map FreeExtension.coeffIncl) (s + 1) := by
  rcases RY with ⟨B, nY, rY, hnY, hrY⟩
  change B = RX.base at hBase
  subst B
  let RY : FoldedTupleShape := ⟨RX.base, nY, rY, hnY, hrY⟩
  let E := RX.base.code.K z
  let RG : FoldedTupleShape :=
    { RY with
      sizeBound := fun _ => 7 * RX.tupleSize z * s + 1
      sizeBound_unary := Complexity.UnaryFn.const _ }
  obtain ⟨m, _, hPassive⟩ := RG.exists_cyclicPassiveGeneric z hv (by
    change 0 < 7 * RX.tupleSize z * s + 1
    omega) 1 Nat.zero_lt_one
  obtain ⟨hX, TX, hXPos, hXEq, hTX, hRational, hSplit⟩ :=
    RX.tupleCode_split_fraction_fullness z hv (by omega)
  obtain ⟨hY, TY, hYPos, hYEq, hTY, hFixed, _⟩ :=
    RY.tupleCode_split_fullness z hv (by
      change 0 < nY z
      change 4 * RX.tupleSize z * s + 1 ≤ nY z at hYBound
      omega)
  subst hX
  subst hY
  let ν := FoldedPassiveVar (RY.active z) (m + 1)
  let o : LinearOrder ν := LinearOrder.lift' (Fintype.equivFin ν) (Fintype.equivFin ν).injective
  let wf : @WellFoundedLT ν o.toLT :=
    @Finite.to_wellFoundedLT ν inferInstance o.toPartialOrder.toPreorder
  let D := Frac (RationalCyclicDivision E m) ν
  let K := RationalVarField (Laur (RationalVarField E (Fin (m + 1)))) ν
  let _ := foldedCyclicFractionAlgebra (ι := ν) E m
  let ρ : D →+* Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    foldedPassiveSplit (l := RY.active z) (rationalCyclicSplit E m)
  let ψ := foldedCyclicFractionSplitConst (ι := ν) E m
  let Y := foldedCyclicPassiveGeneric E m (RY.active z)
  have hConst (a : E) : ρ ((algebraMap E D) a) = Matrix.scalar (Fin (m + 1)) (ψ a) :=
    @foldedCyclicFractionSplit_const ν inferInstance o wf E inferInstance m a
  have hSplit' : SplitPreservesFullness ρ (optLetter fun l => (TX l).map ψ) (s + 1) :=
    fun hs' => (@hSplit m ν inferInstance o wf) (hs'.trans hXBound)
  let M := ProductScalarModel.ofFixedSplit ρ ψ hConst Y (Nat.succ_pos m) TX TY
    ⟨0, hXPos⟩ ⟨0, hYPos⟩ hs hPassive hSplit' (fun hs' => hFixed (hs'.trans hYBound))
  exact ⟨m, M, hTX, hTY, rfl, rfl, fun hs' => hRational _ (hs'.trans hXBound)⟩

end

end Counting.FoldedTupleShape
