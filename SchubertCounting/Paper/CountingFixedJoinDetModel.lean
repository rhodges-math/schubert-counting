module

public import SchubertCounting.Paper.CountingFixedJoinDetWeighted
public import SchubertCounting.Paper.CountingFixedJoinDetScalarEntry
public import SchubertCounting.Paper.CountingFixedJoinProductScalarModel

/-! # Applying signed scalar correctness to every determinant prefix -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open Matrix SkewFields

variable {E D K : Type} [Field E] [DecidableEq E] [Finite E]
  [DivisionRing D] [Field K] [Algebra E D] {g r s hX hY h : ℕ}

local notation "G" => MNSeries (CostGroup (Fin g) 0) D

/-- Signed scalar correctness at smaller positive state sizes proves the determinant
algorithm correct for the full model. All prefix queries use the original tuples. -/
theorem detOrder_correct_of_scalarQuery
    (M : ProductScalarModel E D K (Fin g) (Fin r) s hX hY h)
    (hRational : PreservesFullness (RingHom.id (FreeExtension E (Fin r)))
      (fun l => (optLetter M.TX l).map FreeExtension.coeffIncl) (s + 1))
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) E)
    (width : ℕ) (costX : Fin g → ℤ) (costY : Fin r → ℤ)
    (hQuery : ∀ {j : ℕ} (hj : 0 < j) (hjs : j ≤ s)
      (B : Option (Fin g ⊕ Fin r) → Matrix (Fin j) (Fin j) E)
      (u v : Fin j → E) (J : (Matrix (Fin j) (Fin j) (Laur G))ˣ),
      J.val = (M.restrict hj hjs).square (OrderPrice.valuedCoefficients B (Sum.elim costX costY)) →
      productBaseFull B M.TX M.TY M.eX M.eY = true →
      productScalarOrders B M.TX M.TY M.eX M.eY width costX costY v [u] =
        some [ordL (genericScalarOutput J (mapL (algebraMap E D) ∘ MNSeries.C ∘ u)
          (mapL (algebraMap E D) ∘ MNSeries.C ∘ v))]) :
    productDetOrder C M.TX M.TY M.eX M.eY width costX costY =
      some (detOrder (twoGroupCostedPencil C (Sum.elim costX costY))) := by
  have hp : s * hX ≤ 7 * hX * s + 1 := by
    rw [Nat.mul_comm s hX, Nat.mul_assoc]
    omega
  have hf : s * hX ≤ 4 * hX * s + 1 := by
    rw [Nat.mul_comm s hX, Nat.mul_assoc]
    omega
  apply productDetOrder_weighted_correct M.split M.constMap M.split_const M.Y M.split_pos C
    M.TX M.TY M.eX M.eY costX costY M.active (Nat.le_succ s) M.passive hp M.fixed hf
    hRational (Nat.le_succ s) width
  intro j pre hRow _ I hI
  have hj : j + 1 ≤ s := by simpa using Fintype.card_le_of_injective pre.row hRow
  let L := OrderPrice.valuedCoefficients C (Sum.elim costX costY)
  let L' := OrderPrice.valuedCoefficients (pre.coefficients C) (Sum.elim costX costY)
  let A := (M.square L).submatrix pre.row pre.col
  let J : (Matrix (Fin (j + 1)) (Fin (j + 1)) (Laur G))ˣ :=
    ⟨A, I, hI, mul_eq_one_comm.mp hI⟩
  have hL (l : Option (Fin g)) : activeXCoeffs L' M.Y l =
      (activeXCoeffs L M.Y l).submatrix pre.row pre.col := by cases l <;> rfl
  have hJ : J.val = (M.restrict (Nat.succ_pos j) hj).square L' := by
    change A = letterPencilLaur (activeXCoeffs L' M.Y)
    rw [funext hL]
    rfl
  have hBase : productBaseFull (pre.coefficients C) M.TX M.TY M.eX M.eY = true :=
    (productBaseFull_prefix_iff_activeCosted M.split M.constMap M.split_const M.Y M.split_pos C
      M.TX M.TY M.eX M.eY costX costY M.active (Nat.le_succ s) M.passive hp M.fixed hf
      hRational (Nat.le_succ s) pre hj).mpr J.isUnit
  let v : Fin (j + 1) → E := Pi.single (Fin.last j) 1
  have hRead := genericScalarOutput_basis_of_mul_eq_one (E := E) J (Fin.last j) (Fin.last j) I hI
  exact (hQuery (Nat.succ_pos j) hj (pre.coefficients C) v v J hJ hBase).trans
    (congrArg (fun z => some [ordL z]) hRead)

end Counting.FixedJoin.ProductScalarModel
