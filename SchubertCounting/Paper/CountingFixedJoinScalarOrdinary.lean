module

public import SchubertCounting.Paper.CountingFixedJoinScalarOrdinaryCoordinates
public import SchubertCounting.Paper.CountingFixedJoinScalarOrdinaryModel

/-! # Uniform ordinary stabilization at the computed scalar size -/

@[expose] public section

namespace Counting.FixedJoin

open CentralMultivar Complexity GaussSeries Matrix SkewFields

noncomputable section

attribute [local irreducible] cycS
attribute [local instance] scalarCoordinateOrder scalarCoordinateWF

/-- The cyclic coefficient ring with adjoined central rational variables is a division ring. -/
local instance scalarOrdinaryCyclicFractionDivisionRing (k ι : Type*) [Field k] [Fintype ι]
    (m : ℕ) : DivisionRing (Frac (RationalCyclicDivision k m) ι) :=
  foldedFractionDivisionRing (RationalCyclicDivision k m) ι

private local instance splitLaurField (k : Type*) [Field k] (m : ℕ) :
    Field (Laur (RationalVarField k (Fin (m + 1)))) :=
  Laurent.instField (RationalVarField k (Fin (m + 1)))

private local instance splitVarField (k ι : Type*) [Field k] (m : ℕ) :
    Field (RationalVarField (Laur (RationalVarField k (Fin (m + 1)))) ι) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial ι (Laur (RationalVarField k (Fin (m + 1)))))))

private theorem scalarOrdinarySquare_map_cyclic {k : Type} [Field k] {g r s a m : ℕ}
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k) (cost : Fin g ⊕ Fin r → ℤ) :
    let b := m + 1
    let F := RationalVarField (Laur (RationalVarField k (Fin b))) (FoldedPassiveVar r b)
    let K := RationalVarField F (FoldedPassiveVar g a)
    let ψ := foldedCyclicFractionSplitConst (ι := FoldedPassiveVar r b) k m
    (scalarOrdinarySquare C cost a b).map (mapL (scalarCyclicOrdinaryMap k g r a m)) =
      twoGroupTensorLaur (fun l => (OrderPrice.valuedCoefficients C cost l).map
        (mapL ((algebraMap F K).comp ψ))) (genMatrix F g a)
        (fun j => (foldedPassiveSplit (rationalCyclicSplit k m)
            (foldedCyclicPassiveGeneric k m r j)).map
          (algebraMap F K)) := by
  dsimp only
  unfold scalarOrdinarySquare
  rw [scalarTwoGroupTensor_map,
    funext (scalarCyclicOrdinaryMap_first k g r a m),
        funext (scalarCyclicOrdinaryMap_second k g r a m)]
  congr 1
  funext l
  rw [Matrix.map_map, ← RingHom.coe_comp, scalarMapL_comp]
  let F := RationalVarField (Laur (RationalVarField k (Fin (m + 1)))) (FoldedPassiveVar r (m + 1))
  let K := RationalVarField F (FoldedPassiveVar g a)
  have he : (scalarCyclicOrdinaryMap k g r a m).comp (algebraMap k _) =
      (algebraMap F K).comp
          (foldedCyclicFractionSplitConst (ι := FoldedPassiveVar r (m + 1)) k m) :=
    RingHom.ext fun x => scalarCyclicOrdinaryMap_const k g r a m x
  rw [he]

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

local notation "RX" => FoldedTupleShape.pairFirst B hG hN
local notation "RY" => FoldedTupleShape.pairSecond B hG hR hN

/-- At every positive multiple of the single computed dimension, the ordinary
generic determinant order is its tensor dimension times the intrinsic order.
For every row of a full inverse its ordinary block has the intrinsic order,
and the initial block is invertible whenever the output is nonzero. -/
theorem productScalarOrdinaryStable (z : List Bool) (hv : B.Valid z) {s h : ℕ}
    (hNPos : 0 < N z) (hsN : s ≤ N z) (hh : 0 < h) (hH : productScalarH0 B hG hR hN z ∣ h)
    (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin s) (Fin s) (B.code.K z))
    (cost : Fin (G z) ⊕ Fin (R z) → ℤ) :
    ScalarOrdinaryAgreement C cost h h := by
  have hDX : (RX).tupleSize z ∣ h := dvd_trans
    ⟨2 * (RY).tupleSize z, by unfold productScalarH0; ring⟩ hH
  obtain ⟨q, hq⟩ : (RY).tupleSize z ∣ h := dvd_trans
    ⟨2 * (RX).tupleSize z, by unfold productScalarH0; ring⟩ hH
  have hqPos : 0 < q := by
    by_contra! hn
    have hz : q = 0 := by omega
    exact hh.ne' (by simpa [hz] using hq)
  obtain ⟨m, hm, hPassive⟩ := (RY).exists_cyclicPassiveGeneric z hv (Nat.zero_lt_succ _) q hqPos
  have hb : m + 1 = h := hm.trans hq.symm
  rw [← hb] at hDX ⊢
  let b := m + 1
  let k := B.code.K z
  let ν := FoldedPassiveVar (R z) b
  let F := RationalVarField (Laur (RationalVarField k (Fin b))) ν
  let D := Frac (RationalCyclicDivision k m) ν
  let _ : Algebra k D := foldedCyclicFractionAlgebra (ι := ν) k m
  let _ : Finite k :=
    Finite.of_injective (B.absoluteBasis hv).equivFun (B.absoluteBasis hv).equivFun.injective
  let ρ : D →+* Matrix (Fin b) (Fin b) F := foldedPassiveSplit (rationalCyclicSplit k m)
  let ψ := foldedCyclicFractionSplitConst (ι := ν) k m
  let Y := foldedCyclicPassiveGeneric k m (R z)
  have hbPos : 0 < b := Nat.succ_pos m
  have hφ (x : k) : ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x) :=
    @foldedCyclicFractionSplit_const ν inferInstance (scalarCoordinateOrder (R z) b)
      (scalarCoordinateWF (R z) b) k inferInstance m x
  obtain ⟨x, TX, hx, hxEq, _, hRational, hSplit⟩ :=
    (RX).tupleCode_split_fraction_fullness z hv (Nat.zero_lt_succ _)
  have hSplitX : SplitPreservesFullness ρ
      (optLetter (fun l : Fin (G z) => (TX l).map ψ)) (N z + 1) :=
    @hSplit m ν inferInstance (scalarCoordinateOrder (R z) b) (scalarCoordinateWF (R z) b)
  have hActive : PreservesFullness (RingHom.id D)
      (fun l : Option (Fin (G z)) => (optLetter TX l).map (algebraMap k D)) (N z + 1) := by
    refine preservesFullness_of_split ρ _ _ (fun l p q => ?_) hSplitX
    have he : (optLetter TX l).map ψ = optLetter (fun l => (TX l).map ψ) l := by
      cases l
      · exact ψ.mapMatrix.map_one
      · rfl
    change ρ (algebraMap k D (optLetter TX l p q)) = _
    exact (hφ _).trans (congrArg (Matrix.scalar (Fin b))
      (congrArg (fun M : Matrix (Fin x) (Fin x) F => M p q) he))
  have hPassBound (t : ℕ) (ht : t ≤ s + 1) : t * x ≤ 4 * (RX).tupleSize z * N z + 1 := by
    rw [← hxEq]
    have ht' : t ≤ 2 * N z := by omega
    calc
      t * x ≤ (2 * N z) * x := Nat.mul_le_mul_right x ht'
      _ ≤ 4 * x * N z + 1 := by
        rw [show 2 * N z * x = 2 * (x * N z) by ring,
          show 4 * x * N z = 4 * (x * N z) by ring]
        omega
  have hCompare {t : ℕ} (ht : t ≤ s + 1)
      (T : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin t) (Fin t) (Laur k)) :
      detOrder (letterPencilLaur (activeXCoeffs T Y)) = detOrder (twoGroupPencilLaur T) := by
    have ht' := ht.trans (Nat.succ_le_succ hsN)
    exact (detOrder_activeXCoeffs_eq_twoGroup_swap ρ ψ hφ Y hbPos hx hPassive (hPassBound t ht)
      T TX hActive ht' (hRational (R z)) ht').trans (detOrder_twoGroupPencilLaur_swap T)
  have hGeneric {a : ℕ} (ha : x ∣ a) :
      PreservesFullness (foldedFractionConst (ι := FoldedPassiveVar (G z) a))
        (scalarCentralTuple D (G z) a) (N z + 1) := by
    obtain ⟨j, rfl⟩ := ha
    exact scalarCentralTuple_preservesFullness ρ _ hSplitX j
  let ξ := FoldedPassiveVar (G z) b
  have hCentral : PreservesFullness (foldedFractionConst (ι := ξ))
      (scalarCentralTuple D (G z) b) (N z + 1) :=
    hGeneric (show x ∣ b from hxEq.symm ▸ hDX)
  let K := RationalVarField F ξ
  let χ : TensorGenField k (Fin (G z)) (Fin (R z)) b b →+* K :=
    scalarCyclicOrdinaryMap k (G z) (R z) b m
  have hχ : ∀ x : k, χ (algebraMap k _ x) = algebraMap F K (ψ x) :=
    scalarCyclicOrdinaryMap_const k (G z) (R z) b m
  exact scalarOrdinary_of_activeData hbPos hbPos ρ ψ hφ χ hχ Y C cost
    (scalarOrdinarySquare_map_cyclic C cost) hCompare hCentral (Nat.succ_le_succ hsN)

end

end Counting.FixedJoin
