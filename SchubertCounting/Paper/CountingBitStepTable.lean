module

public import SchubertCounting.Paper.CountingBitStepProducts

/-! # The products are integral and read from the table

If `A(𝖦)` is invertible and `f(𝖦)` is integral, Proposition 7.48 makes `f(S)` integral at every
`S ∈ 𝒯`; then `η_r R`, `C η_c` and `C A_i R` are integral, equal to explicit expressions in the
table `(f(S))_{S ∈ 𝒯}`, and their reductions modulo `π^k` are read from the table modulo `π^k`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m a n H : ℕ}

/-- A matrix is integral exactly when its minimum entry order is nonnegative. -/
theorem isIntMat_iff_minOrd {S : Type*} [DivisionRing S] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ (Laur S)) : IsIntMat M ↔ 0 ≤ minOrd M := by
  unfold minOrd
  rw [Finset.le_inf_iff]
  constructor
  · intro h x _
    exact isIntL_iff_ordL.mp (h x.1 x.2)
  · intro h i j
    exact isIntL_iff_ordL.mpr (h (i, j) (Finset.mem_univ _))

/-- An upper block of an integral matrix is integral. -/
theorem upperBlock_int {M : Matrix (Fin (n + n)) (Fin (n + n)) (Laur D)} (hM : IsIntMat M) :
    IsIntMat (upperBlock M) :=
  fun _ _ => hM _ _

/-- Proposition 7.48 makes the table entries integral when `f(𝖦)` is integral. -/
theorem table_int {T : Fin m → Matrix (Fin n) (Fin n) K} (hO : OutputOrders D T H a)
    {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)} (hA : IsUnit (genEval A H))
    {ηr ηc : Fin a → Laur D} (hf : IsIntMat (genOut A H ηr ηc)) :
    IsIntMat (tupOut A T ηr ηc) ∧
      ∀ B : Fin m → Matrix (Fin n) (Fin n) K, IsIntMat (tupOut A (constJoin T B) ηr ηc) := by
  have hf' := (isIntMat_iff_minOrd _).mp hf
  refine ⟨(isIntMat_iff_minOrd _).mpr ?_, fun B => (isIntMat_iff_minOrd _).mpr ?_⟩
  · rw [← ((hO A hA).2 ηr ηc 0).1]
    exact hf'
  · rw [← ((hO A hA).2 ηr ηc B).2.1]
    exact hf'

/-- **The product readback.** Let `A(𝖦)` be invertible and `f(𝖦)` integral. Then `η_r R`, `C η_c`
and `C A_i R` (`0 ≤ i ≤ m`) are integral; `η_r R` and `C η_c` are row and column `e` of `f(T)`,
and `C A_i R` is the readback `tableRead` of the table `(f(S))_{S ∈ 𝒯}`. -/
theorem bit_products {T : Fin m → Matrix (Fin n) (Fin n) K} (hO : OutputOrders D T H a)
    {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)} (hA : IsUnit (genEval A H))
    {ηr ηc : Fin a → Laur D} (hf : IsIntMat (genOut A H ηr ηc)) (e : Fin n) :
    (∀ j, IsIntL ((ηr ᵥ* rowBlock A T ηc e) j)) ∧ (∀ i, IsIntL ((colBlock A T ηr e *ᵥ ηc) i)) ∧
      (∀ i, IsIntMat (colBlock A T ηr e * A i * rowBlock A T ηc e)) ∧
      (ηr ᵥ* rowBlock A T ηc e = fun j => tupOut A T ηr ηc e j) ∧
      (colBlock A T ηr e *ᵥ ηc = fun i => tupOut A T ηr ηc i e) ∧
      ∀ i, colBlock A T ηr e * A i * rowBlock A T ηc e = tableRead T e A ηr ηc i := by
  obtain ⟨hT, hJ⟩ := table_int hO hA hf
  have hUnit := (hO A hA).1
  refine ⟨fun j => ?_, fun i => ?_, fun i => ?_, vecMul_rowBlock A T ηr ηc e,
    colBlock_mulVec A T ηr ηc e, fun i => (tableRead_eq T e A hUnit ηr ηc i).symm⟩
  · rw [vecMul_rowBlock]
    exact hT e j
  · rw [colBlock_mulVec]
    exact hT i e
  · rw [← tableRead_eq T e A hUnit ηr ηc i]
    exact contractedCoeffs_integral _ _ _ e hT (fun l => upperBlock_int (hJ _))
      (upperBlock_int (hJ _)) i

/-- **The product readback** modulo `π^k`: replacing the table entries by matrices congruent
modulo `π^k` changes each product `C A_i R` only modulo `π^k` (`η_r R` and `C η_c` are a row and
a column of `f(T)`). -/
theorem bit_products_modPi {T : Fin m → Matrix (Fin n) (Fin n) K} (hO : OutputOrders D T H a)
    {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)} (hA : IsUnit (genEval A H))
    (ηr ηc : Fin a → Laur D) (e : Fin n) (k : ℤ) (base : Matrix (Fin n) (Fin n) (Laur D))
    (indiv : Fin m → Matrix (Fin n) (Fin n) (Laur D)) (sim : Matrix (Fin n) (Fin n) (Laur D))
    (hb : ModPi k (tupOut A T ηr ηc) base)
    (hi : ∀ i, ModPi k (upperBlock (tupOut A (constJoin T (individual i e)) ηr ηc)) (indiv i))
    (hs : ModPi k (upperBlock (tupOut A (constJoin T (simUpper T e)) ηr ηc)) sim)
    (i : Option (Fin m)) :
    ModPi k (colBlock A T ηr e * A i * rowBlock A T ηc e)
      (contractedCoeffs base indiv sim e i) := by
  rw [← tableRead_eq T e A (hO A hA).1 ηr ηc i]
  exact contractedCoeffs_modPi hb hi hs e i

end

end Counting.BitStep
