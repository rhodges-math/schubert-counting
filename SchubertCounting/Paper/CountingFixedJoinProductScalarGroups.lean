module

public import SchubertCounting.Paper.CountingFixedJoinProductScalarModel
public import SchubertCounting.Paper.CountingFixedJoinProductXCorrect
public import SchubertCounting.Paper.CountingFixedJoinProductYBitOrder
public import SchubertCounting.Paper.CountingFixedJoinProductGroupOrder

/-! # The exact typed group updates of the signed scalar algorithm -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open Matrix SkewFields

variable {E D S ι κ : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h N : ℕ}

variable (M : ProductScalarModel E D S ι κ s hX hY h)

local notation "Coeffs" => Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)
local notation "base" => ((JoinPoint.base, JoinPoint.base) : JoinPoint ι × JoinPoint κ)
local notation "budget" => (2 * hX * s)
local notation "G" => MNSeries (CostGroup ι 0) D

/-- The full family of fixed product squares remains invertible at a raw first-list
digit. The base zero status and the intrinsic first-list order bound persist. -/
theorem compareX (C : Coeffs) (u v : Fin s → Laur E) (bit : Option ι → Bool)
    (hC : IsUnit (M.square C)) :
    (∀ p, IsUnit (productLaurPencil (productXBitCoeffs bit C) M.TX M.TY M.eX M.eY p)) ∧
    (M.output (productXBitCoeffs bit C) u v base = 0 ↔ M.output C u v base = 0) ∧
    (∀ a d, ProductHasOrder (M.output C u v) a →
      ProductHasOrder (M.output (productXBitCoeffs bit C) u v) d → |d - a| ≤ (s : ℤ)) := by
  have : Nonempty (Fin h) := ⟨⟨0, M.split_pos⟩⟩
  obtain ⟨J, hJ⟩ := hC
  let uD := mapL (algebraMap E D) ∘ u
  let vD := mapL (algebraMap E D) ∘ v
  obtain ⟨J', hJ', hz, hd⟩ := intrinsicScalar_bit_bound M.split M.hX_pos M.states_pos M.activeSplit
    le_rfl bit (activeXCoeffs C M.Y) (replicateRow Unit uD) (replicateCol Unit vD) J hJ
  let R := productXBitCoeffs bit C
  have hR : J'.val = M.square R := by
    change J'.val = letterPencilLaur (activeXCoeffs (productXBitCoeffs bit C) M.Y)
    rw [activeXCoeffs_bit]
    exact hJ'
  have hzero : genericScalarOutput J' uD vD = 0 ↔ genericScalarOutput J uD vD = 0 := hz
  refine ⟨M.pointUnit R (hR ▸ J'.isUnit), ?_, ?_⟩
  · exact (M.base_zero_iff R u v J' hR).trans (hzero.trans (M.base_zero_iff C u v J hJ).symm)
  · intro a d hOld hNew
    have hne : genericScalarOutput J uD vD ≠ 0 :=
      fun h => (ProductHasOrder.base_ne_zero hOld) ((M.base_zero_iff C u v J hJ).mpr h)
    have hne' : genericScalarOutput J' uD vD ≠ 0 := fun hz => hne (hzero.mp hz)
    rw [hOld.unique (M.hasOrder C u v J hJ hne), hNew.unique (M.hasOrder R u v J' hR hne')]
    exact hd hne

variable [DecidableEq E]

/-- The full family remains invertible at a raw second-list digit, with the
least coefficient order controlled by the size of a base section. -/
theorem compareY (C : Coeffs) (u v : Fin s → Laur E) (bit : Option κ → Bool)
    (hC : IsUnit (M.square C)) :
    (∀ p, IsUnit (productLaurPencil (productYBitCoeffs bit C) M.TX M.TY M.eX M.eY p)) ∧
    (M.output (productYBitCoeffs bit C) u v base = 0 ↔ M.output C u v base = 0) ∧
    (∀ a d, ProductHasOrder (M.output C u v) a →
      ProductHasOrder (M.output (productYBitCoeffs bit C) u v) d → |d - a| ≤
          ((s * hX : ℕ) : ℤ)) := by
  have hSize : budget + 1 ≤ 4 * hX * s + 1 := by simp only [Nat.mul_assoc]; omega
  have hInt (p : JoinPoint ι × JoinPoint κ) : IsIntMat (M.output C 0 0 p) := by
    intro i j
    have hR : repeatRow (α := ProductJoinIndex hX hY p) (0 : Fin s → Laur E) = 0 := by
      ext a b : 1
      simp [repeatRow]
    simp only [productLaurOutput, hR, Matrix.zero_mul]
    exact isIntL_zero
  have hNew := (updateYTables_of_fixedFullness (N := 1) C M.TX M.TY M.eX M.eY 0 0
      M.fixed M.states_pos
    hSize bit budget le_rfl (M.pointUnit C hC) hInt).1
  have hsz : s * hX + 1 ≤ 4 * hX * s + 1 := by rw [Nat.mul_comm s]; simp only [Nat.mul_assoc]; omega
  exact ⟨hNew, productYBit_compare C M.TX M.TY M.eX M.eY u v bit M.fixed M.states_pos
    hsz (M.pointUnit C hC base) (hNew base)⟩

omit [DecidableEq E] in
private theorem shiftedRow (C : Coeffs) (u v : Fin s → Laur E) (a : ℤ) :
    M.output C (fun i => piPow a * u i) v = fun p => piScale a (M.output C u v p) :=
  funext (productLaurOutput_rowScale a C M.TX M.TY M.eX M.eY u v)

omit [DecidableEq E] in
private theorem updateOfNormalized (C R : Coeffs) (u v : Fin s → Laur E) (a : ℤ)
    (state : ProductOrderState ι κ E hX hY N) (hs : state.Represents a (M.output C u v))
    (update : ProductJoinTables ι κ E hX hY N → ProductJoinTables ι κ E hX hY N)
    (hUpdate : update (productLaurentWindows N (M.output C (fun i => piPow (-a) * u i) v)) =
      productLaurentWindows N (fun p =>
        piScale (2 * (budget : ℤ)) (M.output R (fun i => piPow (-a) * u i) v p))) :
    update state.table =
      productLaurentWindows N (fun p => piScale (2 * (budget : ℤ) - a) (M.output R u v p)) := by
  have hT : state.table = productLaurentWindows N (M.output C (fun i => piPow (-a) * u i) v) := by
    rw [M.shiftedRow]
    exact hs.2
  rw [hT, hUpdate, M.shiftedRow]
  funext p
  refine congrArg (truncColumns N) (Matrix.ext fun i j => ?_)
  change piPow (2 * (budget : ℤ)) * (piPow (-a) * M.output R u v p i j) =
    piPow (2 * (budget : ℤ) - a) * M.output R u v p i j
  rw [← mul_assoc, piPow_mul, sub_eq_add_neg]

/-- The blocked finite first-list solve satisfies the signed group readback contract. -/
theorem readX (C : Coeffs) (u v : Fin s → Laur E) (bit : Option ι → Bool) (a d c : ℤ)
    (hC : IsUnit (M.square C)) (hO : ProductHasOrder (M.output C u v) a)
    (hP : ProductHasOrder (M.output (productXBitCoeffs bit C) u v) d)
    (state : ProductOrderState ι κ E hX hY N) (hs : state.Represents a (M.output C u v)) :
    GroupUpdateCorrect base budget c (d + c) state (some (updateXTables M.TX M.eX budget bit))
      (M.output (fun l => piScale (-c) (productXBitCoeffs bit C l)) u v) := by
  have hSize : 4 * hX * s ≤ 4 * hX * s + 1 := Nat.le_succ _
  have hInt : ∀ p, IsIntMat (M.output C (fun i => piPow (-a) * u i) v p) := by
    rw [M.shiftedRow]
    exact hO.1
  obtain ⟨hU, hRead⟩ :=
      updateXTables_of_splitFullness M.split M.constMap M.split_const M.Y M.split_pos
    M.passive le_rfl C M.TX M.TY M.eX M.eY (fun i => piPow (-a) * u i) v bit budget M.states_pos
    M.states_le_budget M.active M.activeSplit le_rfl M.fixed hSize (M.pointUnit C hC) hInt
  have hd := (M.compareX C u v bit hC).2.2 a d hO hP
  exact productGroup_readCorrect M.TX M.TY M.eX M.eY u v (productXBitCoeffs bit C) hU
      budget a d c state
    hs.1 _ (M.updateOfNormalized C (productXBitCoeffs bit C) u v a state hs _ hRead)
    (hd.trans (by exact_mod_cast M.states_le_budget)) hP

/-- The finite second-list solve satisfies the signed group readback contract. -/
theorem readY (C : Coeffs) (u v : Fin s → Laur E) (bit : Option κ → Bool) (a d c : ℤ)
    (hC : IsUnit (M.square C)) (hO : ProductHasOrder (M.output C u v) a)
    (hP : ProductHasOrder (M.output (productYBitCoeffs bit C) u v) d)
    (state : ProductOrderState ι κ E hX hY N) (hs : state.Represents a (M.output C u v)) :
    GroupUpdateCorrect base budget c (d + c) state (some (updateYTables M.TY M.eY budget bit))
      (M.output (fun l => piScale (-c) (productYBitCoeffs bit C l)) u v) := by
  have hSize : budget + 1 ≤ 4 * hX * s + 1 := by simp only [Nat.mul_assoc]; omega
  have hInt : ∀ p, IsIntMat (M.output C (fun i => piPow (-a) * u i) v p) := by
    rw [M.shiftedRow]
    exact hO.1
  obtain ⟨hU, hRead⟩ := updateYTables_of_fixedFullness C M.TX M.TY M.eX M.eY
    (fun i => piPow (-a) * u i) v M.fixed M.states_pos hSize bit budget le_rfl
        (M.pointUnit C hC) hInt
  have hd := (M.compareY C u v bit hC).2.2 a d hO hP
  have hb : s * hX ≤ budget := by rw [Nat.mul_comm s]; simp only [Nat.mul_assoc]; omega
  exact productGroup_readCorrect M.TX M.TY M.eX M.eY u v (productYBitCoeffs bit C) hU
      budget a d c state
    hs.1 _ (M.updateOfNormalized C (productYBitCoeffs bit C) u v a state hs _ hRead)
    (hd.trans (by exact_mod_cast hb)) hP

end Counting.FixedJoin.ProductScalarModel
