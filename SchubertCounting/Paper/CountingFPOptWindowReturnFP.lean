module

public import SchubertCounting.Paper.CountingFPOptWindowInteriorFP
public import SchubertCounting.Paper.CountingFPOptWindowLiftSum
public import SchubertCounting.Paper.CountingFPOptCoeffSum
public import SchubertCounting.Paper.CountingFPCanonMatrix

/-!
# Coding the coefficient sum of a chosen lift

The first pivot selects one column of the reduced window matrix. Its coordinate entries
in all degree slots give the summands of the returned rational entry.
-/

@[expose] public section

namespace Counting.OptFP

open CanonFP Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP FPNormRank

variable {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)

/-- Sum the entries of the chosen column in coordinate `i`, selecting the first pivot in `j`. -/
def windowReturnEntryS (z : List Bool) (ent : ℕ → ℕ → List Bool) (rows : ℕ → ℕ)
    (l k i j : ℕ) : List Bool :=
  let w := canonW F z (G z) (D z)
  let c := windowFirstCol rows l k j
  coeffSumS O z ((List.range (2 * l)).flatMap fun b =>
    fitTo w (ent (windowLowRow l i + b) c)) (2 * l)

/-- Reading and summing the normalized window entries is polynomial-time. -/
theorem windowReturnEntryS_FP (hG : UnaryFn G) (hD : UnaryFn D)
    {Z : List Bool → List Bool} {Ent : List Bool → ℕ → ℕ → List Bool}
    {Rows : List Bool → ℕ → ℕ} {L K I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hEnt : EntriesFP Ent) (hL : UnaryFn L) (hK : UnaryFn K)
    (hI : UnaryFn I) (hJ : UnaryFn J)
    (hRows : UnaryFn fun w => Rows (pairFst w) (pairSnd w).length) :
    (fun w => windowReturnEntryS O (Z w) (Ent w) (Rows w) (L w) (K w) (I w) (J w)) ∈ FP := by
  have hl := (UnaryFn.const 2).mul hL
  have hc := windowFirstCol_unary hL hK hJ hRows
  have hw := canonW_unary (F := F) hZ (hG.comp hZ) (hD.comp hZ)
  refine coeffSumS_FP O hG hD hZ (flatMap_range_mem_FP' hl ?_) hl
  exact fitTo_mem_FP hw.lift (hEnt pairFst_mem_FP ((hI.mul hl).lift.add UnaryFn.idx) hc.lift)

/-- Reading all degree slots at the chosen column gives precisely the coefficient sum
of the normalized lift, with the bound used by the canonical arithmetic. -/
theorem windowReturnEntryS_spec {z : List Bool} {s l k R : ℕ}
    (B : Matrix (Fin s × Fin (2 * l)) (Fin k) (SkewD (F.K z) (G z)))
    (p : Fin s → Fin (2 * l)) (cols : Fin s → Fin k) (i j : Fin s)
    (ent : ℕ → ℕ → List Bool) (rows : ℕ → ℕ)
    (hc : windowFirstCol rows l k j.val = (cols j).val) (hD : 2 + (R + 2) * (2 * l) ≤ D z)
    (hEnt : ∀ b : Fin (2 * l), ∃ X, X.dim ≤ R ∧ X.dim ≤ D z ∧
      IsCanonOf 0 X (skewInc _ _ (B (i, b) (cols j))) ∧
      ent (windowLowRow l i.val + b.val) (cols j).val = canonCode F z (G z) (D z) X) :
    ∃ X, X.dim ≤ 2 + (R + 2) * (2 * l) ∧
      IsCanonOf 0 X (skewInc _ _
        (∑ a ∈ Finset.Ico (-(p j : ℤ)) ((2 * l : ℕ) - (p j : ℤ)),
          coeffL (windowLiftBasis B p cols i j) a)) ∧
      windowReturnEntryS O z ent rows l k i.val j.val = canonCode F z (G z) (D z) X := by
  classical
  choose X hXR hXD hX hcode using hEnt
  let Y := fun a : ℕ => if h : a < 2 * l then X ⟨a, h⟩ else CanonOps.nilCanon _ _
  let f := fun a : ℕ => if h : a < 2 * l then skewInc _ _ (B (i, ⟨a, h⟩) (cols j)) else 0
  let w := canonW F z (G z) (D z)
  let E := fun a : ℕ => fitTo w (ent (windowLowRow l i.val + a) (cols j).val)
  let C := (List.range (2 * l)).flatMap E
  have hC (a : ℕ) (ha : a < 2 * l) :
      blockOf w C a = canonCode F z (G z) (D z) (Y a) := by
    rw [show blockOf w C a = E a from blockOf_flatMap (fun a => length_fitTo _ _) _ _ ha]
    rw [show E a = fitTo w (ent (windowLowRow l i.val + a) (cols j).val) from rfl,
      hcode ⟨a, ha⟩, fitTo_of_length (length_canonCode _ (hXD ⟨a, ha⟩)), show Y a = X ⟨a, ha⟩
        from dite_eq_left ha]
  obtain ⟨Y', hYD, hCan, hOut⟩ := coeffSumS_spec O (C := C) hD Y f (fun a ha =>
    ⟨by simpa only [Y, dite_eq_left ha] using hXR ⟨a, ha⟩,
      by simpa only [Y, f, dite_eq_left ha] using hX ⟨a, ha⟩, hC a ha⟩)
  refine ⟨Y', hYD, ?_, ?_⟩
  · rw [← Fin.sum_univ_eq_sum_range f] at hCan
    rw [windowLift_coeff_sum, map_sum]
    simpa only [f, dite_eq_left (Fin.isLt _)] using hCan
  · rw [windowReturnEntryS]
    dsimp only
    rw [hc]
    exact hOut

end Counting.OptFP

