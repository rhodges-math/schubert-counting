module

public import SchubertCounting.Paper.CountingSpanChartForm
public import SchubertCounting.Paper.CountingTriangleLatticeGlobal

/-! # Deodhar omission traces along column prefixes -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

/-- The matrix after a prefix of adjacent column exchanges. -/
def columnPrefixMatrix (A : U) (word : List (Fin m)) (i : ℕ) : U :=
  A * permMatrixUnit K (m + 1) (wordPerm (word.take i))

omit [Module ℚ V] in
private theorem columnPrefixMatrix_zero (A : U) (word : List (Fin m)) :
    columnPrefixMatrix A word 0 = A := by simp [columnPrefixMatrix, wordPerm]

omit [Module ℚ V] in
private theorem columnPrefixMatrix_cons (A : U) (j : Fin m) (word : List (Fin m)) (i : ℕ) :
    columnPrefixMatrix A (j :: word) (i + 1) =
      columnPrefixMatrix (A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) j)) word i := by
  simp only [columnPrefixMatrix, List.take_succ_cons, wordPerm_cons, map_mul, mul_assoc]

/-- The sum of the lower-pivot edge contributions through a sequence of column exchanges. -/
noncomputable def columnLowerCost (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (word : List (Fin m)) : V ⊗[ℚ] V :=
  ∑ i ∈ Finset.range word.length,
    pivotStepCost (matrixPivotValues ν ψ (columnPrefixMatrix A word i))
      (matrixPivotValues ν ψ (columnPrefixMatrix A word (i + 1)))

private theorem columnLowerCost_cons (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (j : Fin m) (word : List (Fin m)) :
    let A₁ := A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) j)
    columnLowerCost ν ψ A (j :: word) =
      pivotStepCost (matrixPivotValues ν ψ A) (matrixPivotValues ν ψ A₁) +
        columnLowerCost ν ψ A₁ word := by
  intro A₁
  unfold columnLowerCost
  simp only [List.length_cons, Finset.sum_range_succ', columnPrefixMatrix_zero,
    columnPrefixMatrix_cons, add_comm]
  rfl

namespace LowerBruhatForm

/-- Reading a word in column order produces a distinguished chart with a trace of its
omission values. The lower-pivot edge sum is the pairing of the two increment lists. -/
theorem exists_columnOmissionTrace (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (word : List (Fin m)) {A : U} (F : LowerBruhatForm (m := m) (K := K) A) :
    ∃ (s : List DeodharStep) (q : ℕ → K) (B : U) (η : List V),
      s.length = word.length ∧ DeodharValid F.perm word s ∧ DeodharStayNonzero s q ∧
      InUpperBorel B.val ∧
      F.upper.val * permBlock (wordPerm (n := m + 1) word) =
        deodharProd (n := m + 1) word s q * B.val ∧
      PivotTrace (F.pivotValues ν ψ)
        (matrixPivotValues ν ψ (A * permMatrixUnit K (m + 1) (wordPerm (n := m + 1) word)))
        (chartOmissionValues ν ψ s q) η ∧
      columnLowerCost ν ψ A word =
        (List.zipWith (fun u v => u ⊗ₜ[ℚ] v) (chartOmissionValues ν ψ s q) η).sum := by
  induction word generalizing A with
  | nil =>
    refine ⟨[], fun _ => 1, F.upper, [], rfl, trivial, trivial, F.upperBorel, ?_, ?_, ?_⟩
    · simp [wordPerm, deodharProd, permBlock_one]
    · simpa [wordPerm, matrixPivotValues_eq ν ψ F, chartOmissionValues, omissionCoeffs] using
        PivotTrace.nil (F.pivotValues ν ψ)
    · simp [columnLowerCost, chartOmissionValues, omissionCoeffs]
  | cons i word ih =>
    let P := permMatrixUnit K (m + 1)
    let a := adjSwap (n := m + 1) i
    let t := upperColumnRatio F.upper i
    let A₁ := A * P a
    have hEnd :
      A * P (wordPerm (n := m + 1) (i :: word)) = A₁ * P (wordPerm (n := m + 1) word) := by
      rw [wordPerm_cons, map_mul, mul_assoc]
    have hsplit : F.upper.val * permBlock (wordPerm (n := m + 1) (i :: word)) =
        (F.upper.val * permBlock a) * permBlock (wordPerm (n := m + 1) word) := by
      rw [wordPerm_cons, ← permBlock_mul, Matrix.mul_assoc]
    have hne := F.perm.injective.ne (letterLeft_ne_letterRight (n := m + 1) i)
    rcases lt_or_gt_of_ne hne with hasc | hdesc
    · by_cases ht : t = 0
      · obtain ⟨G, hπ, _, hcol, hv⟩ := F.column_select_factors ν ψ i (.inr ht)
        obtain ⟨s, q, B, η, hlen, hvalid, hstay, hB, hprod, htrace, hcost⟩ := ih G
        refine ⟨.up :: s, q, B, η, by simp [hlen], ⟨hasc, hπ ▸ hvalid⟩,
          hstay, hB, ?_, ?_, ?_⟩
        · have hx := congrArg Units.val hcol
          change F.upper.val * permBlock a =
            shear (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i) t *
              permBlock a * G.upper.val at hx
          rw [hsplit, hx, ht, shear_zero, Matrix.one_mul, Matrix.mul_assoc, hprod]
          simp only [deodharProd, Matrix.mul_assoc]
          rfl
        · rw [hEnd]
          exact hv ▸ htrace
        · rw [columnLowerCost_cons, matrixPivotValues_eq ν ψ F, matrixPivotValues_eq ν ψ G,
            hv, hcost]
          simp [pivotStepCost, chartOmissionValues, omissionCoeffs]
      · obtain ⟨G, hπ, _, hcol, η₀, ex, _, _⟩ := F.column_omit_factors ν ψ i hasc ht
        obtain ⟨s, q, B, η, hlen, hvalid, hstay, hB, hprod, htrace, hcost⟩ := ih G
        refine ⟨.stay :: s, consParam t⁻¹ q, B, η₀ :: η, by simp [hlen],
          ⟨hasc, hπ ▸ hvalid⟩, ?_, hB, ?_, ?_, ?_⟩
        · simpa [DeodharStayNonzero, consParam] using And.intro (inv_ne_zero ht) hstay
        · have hx := congrArg Units.val hcol
          change F.upper.val * permBlock a =
            shear (letterRight (n := m + 1) i) (letterLeft (n := m + 1) i) t⁻¹ *
              G.upper.val at hx
          rw [hsplit, hx, Matrix.mul_assoc, hprod]
          simp [deodharProd, consParam, Matrix.mul_assoc]
        · rw [hEnd]
          simpa [chartOmissionValues, omissionCoeffs, consParam] using PivotTrace.cons ex htrace
        · rw [columnLowerCost_cons, matrixPivotValues_eq ν ψ F, matrixPivotValues_eq ν ψ G,
            ex.stepCost, hcost]
          simp [chartOmissionValues, omissionCoeffs, consParam, t]
    · obtain ⟨G, hπ, _, hcol, hv⟩ := F.column_select_factors ν ψ i (.inl hdesc)
      obtain ⟨s, q, B, η, hlen, hvalid, hstay, hB, hprod, htrace, hcost⟩ := ih G
      refine ⟨.down :: s, consParam t q, B, η, by simp [hlen], ⟨hdesc, hπ ▸ hvalid⟩,
        ?_, hB, ?_, ?_, ?_⟩
      · simpa [DeodharStayNonzero, consParam] using hstay
      · have hx := congrArg Units.val hcol
        change F.upper.val * permBlock a =
          shear (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i) t *
            permBlock a * G.upper.val at hx
        rw [hsplit, hx, Matrix.mul_assoc, hprod]
        simp [deodharProd, consParam, Matrix.mul_assoc]
        rfl
      · rw [hEnd]
        simpa [chartOmissionValues, omissionCoeffs, consParam, hv] using htrace
      · rw [columnLowerCost_cons, matrixPivotValues_eq ν ψ F, matrixPivotValues_eq ν ψ G,
          hv, hcost]
        simp [pivotStepCost, chartOmissionValues, omissionCoeffs, consParam]

end LowerBruhatForm
end Counting
