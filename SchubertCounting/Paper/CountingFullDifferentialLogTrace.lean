module

public import SchubertCounting.Paper.CountingFullDifferentialPivotFactors
public import SchubertCounting.Paper.CountingFullDifferentialLogGlobal
public import SchubertCounting.Paper.CountingTriangleLatticeTrace

/-! # Logarithmic omission traces of column words -/

@[expose] public section

namespace Counting

open Matrix FullDifferential
open scoped TensorProduct

variable {m : ℕ} {k K V : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V]
local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

/-- The omission coordinates after applying logarithmic differentiation. -/
noncomputable def chartOmissionLogs (D : Derivation k K V)
    (s : List DeodharStep) (q : ℕ → K) : List V :=
  (omissionCoeffs s q).map (logDerivative D)

/-- An omission contributes the pure tensor of its two increments. -/
theorem PivotExchange.logStepCost {a b : Fin (m + 1) → V} {ξ η : V}
    (e : PivotExchange a b ξ η) :
    logStepCost (R := K) a b = ξ ⊗ₜ[K] η := by
  have hSum : b e.left + b e.right = a e.left + a e.right := by
    rw [e.left_eta, e.right_eta]
    abel
  rw [logStepCost_eq_pair e.distinct e.fixed hSum]
  have hp : (b e.left, b e.right) = pivotReflect ξ (a e.left, a e.right) :=
    Prod.ext e.left_xi e.right_xi
  have he : a e.left + ξ - a e.right = η := by
    rw [← e.right_xi, e.right_eta, add_sub_cancel_left]
  rw [hp, logEdgeCost_reflect, he]

private theorem log_columnPrefixMatrix_zero (A : U) (word : List (Fin m)) :
    columnPrefixMatrix A word 0 = A := by simp [columnPrefixMatrix, wordPerm]

private theorem log_columnPrefixMatrix_cons (A : U) (j : Fin m) (word : List (Fin m)) (i : ℕ) :
    columnPrefixMatrix A (j :: word) (i + 1) =
      columnPrefixMatrix (A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) j)) word i := by
  simp only [columnPrefixMatrix, List.take_succ_cons, wordPerm_cons, map_mul, mul_assoc]

/-- The sum of the lower-pivot edge contributions through a sequence of column exchanges. -/
noncomputable def columnLowerLogCost (D : Derivation k K V)
    (A : U) (word : List (Fin m)) : V ⊗[K] V :=
  ∑ i ∈ Finset.range word.length,
    logStepCost (R := K) (matrixLogPivots D (columnPrefixMatrix A word i))
      (matrixLogPivots D (columnPrefixMatrix A word (i + 1)))

private theorem columnLowerLogCost_cons (D : Derivation k K V)
    (A : U) (j : Fin m) (word : List (Fin m)) :
    let A₁ := A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) j)
    columnLowerLogCost D A (j :: word) =
      logStepCost (R := K) (matrixLogPivots D A) (matrixLogPivots D A₁) +
        columnLowerLogCost D A₁ word := by
  intro A₁
  unfold columnLowerLogCost
  simp only [List.length_cons, Finset.sum_range_succ', log_columnPrefixMatrix_zero,
    log_columnPrefixMatrix_cons, add_comm]
  rfl

namespace LowerBruhatForm

/-- Reading a word in column order produces a distinguished chart with a trace of its
omission values. The lower-pivot edge sum is the pairing of the two increment lists. -/
theorem exists_columnLogOmissionTrace (D : Derivation k K V)
    (word : List (Fin m)) {A : U} (F : LowerBruhatForm (m := m) (K := K) A) :
    ∃ (s : List DeodharStep) (q : ℕ → K) (B : U) (η : List V),
      s.length = word.length ∧ DeodharValid F.perm word s ∧ DeodharStayNonzero s q ∧
      InUpperBorel B.val ∧
      F.upper.val * permBlock (wordPerm (n := m + 1) word) =
          deodharProd (n := m + 1) word s q * B.val ∧
      PivotTrace (F.logPivots D)
        (matrixLogPivots D (A * permMatrixUnit K (m + 1) (wordPerm (n := m + 1) word)))
        (chartOmissionLogs D s q) η ∧
      columnLowerLogCost D A word =
        (List.zipWith (fun u v => u ⊗ₜ[K] v) (chartOmissionLogs D s q) η).sum := by
  induction word generalizing A with
  | nil =>
    refine ⟨[], fun _ => 1, F.upper, [], rfl, trivial, trivial, F.upperBorel, ?_, ?_, ?_⟩
    · simp [wordPerm, deodharProd, permBlock_one]
    · simpa [wordPerm, matrixLogPivots_eq D F, chartOmissionLogs, omissionCoeffs] using
        PivotTrace.nil (F.logPivots D)
    · simp [columnLowerLogCost, chartOmissionLogs, omissionCoeffs]
  | cons i word ih =>
    let P := permMatrixUnit K (m + 1)
    let a := adjSwap (n := m + 1) i
    let t := upperColumnRatio F.upper i
    let A₁ := A * P a
    have hEnd : A * P (wordPerm (n := m + 1) (i :: word)) = A₁ *
        P (wordPerm (n := m + 1) word) := by
      rw [wordPerm_cons, map_mul, mul_assoc]
    have hsplit : F.upper.val * permBlock (wordPerm (n := m + 1) (i :: word)) =
        (F.upper.val * permBlock a) * permBlock (wordPerm (n := m + 1) word) := by
      rw [wordPerm_cons, ← permBlock_mul, Matrix.mul_assoc]
    have hne := F.perm.injective.ne (letterLeft_ne_letterRight (n := m + 1) i)
    rcases lt_or_gt_of_ne hne with hasc | hdesc
    · by_cases ht : t = 0
      · obtain ⟨G, hπ, hcol, hv⟩ := F.log_column_select_factors D i (.inr ht)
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
        · rw [columnLowerLogCost_cons, matrixLogPivots_eq D F, matrixLogPivots_eq D G,
            hv, hcost]
          simp [chartOmissionLogs, omissionCoeffs]
      · obtain ⟨G, hπ, hcol, η₀, ⟨ex⟩⟩ := F.log_column_omit_factors D i hasc ht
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
          simpa [chartOmissionLogs, omissionCoeffs, consParam] using PivotTrace.cons ex htrace
        · rw [columnLowerLogCost_cons, matrixLogPivots_eq D F, matrixLogPivots_eq D G,
            ex.logStepCost, hcost]
          simp [chartOmissionLogs, omissionCoeffs, consParam, t]
    · obtain ⟨G, hπ, hcol, hv⟩ := F.log_column_select_factors D i (.inl hdesc)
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
        simpa [chartOmissionLogs, omissionCoeffs, consParam, hv] using htrace
      · rw [columnLowerLogCost_cons, matrixLogPivots_eq D F, matrixLogPivots_eq D G,
          hv, hcost]
        simp [chartOmissionLogs, omissionCoeffs, consParam]

end LowerBruhatForm
end Counting
