module

public import SchubertCounting.Paper.CountingRankUpdates
public import SchubertCounting.Paper.CountingRankInterleavedSchedule
public import SchubertCounting.Paper.CountingFormulaSpace
public import SchubertCounting.Paper.CountingRankExhaustion

/-! # Incidence outputs of the rank-fourteen recorded equations -/

@[expose] public section

namespace Counting.RankExample

open BruhatIntervals.TypeA Incidence Matrix MulOpposite

local notation "a" => Fin.revPerm * exampleU
local notation "a'" => Fin.revPerm * exampleV
local notation "z" => exampleZ

variable {R : Type*} [Field R]

private theorem scheduleRight_eq {n : ℕ} (P : Matrix (Fin n) (Fin n) R)
    (u z₀ : Equiv.Perm (Fin n)) (Y : ℕ → R) :
    ((P.map op) * shearXInv u z₀ (op ∘ Y)).map unop = P * shearXInv u z₀ Y := by
  let f := (RingEquiv.toOpposite R).symm.toRingHom
  change ((P.map op) * shearXInv u z₀ (op ∘ Y)).map f = _
  have hP : (P.map op).map f = P := by ext i j; rfl
  have hY : (shearXInv u z₀ (op ∘ Y)).map f = shearXInv u z₀ Y := by
    ext i j
    change columnCoeffs u z₀ Y i j = _
    exact congrFun (congrFun (columnCoeffs_eq u z₀ Y) i) j
  rw [Matrix.map_mul, hP, hY]

/-- Any assignment satisfying the recorded equations gives a vector in the
incidence image, with the exact final variables from the appendix. -/
theorem exampleUpdates_incidence {d : ℕ} (q : Fin d → R) (v : ℕ → R)
    (hEq : ∀ u ∈ exampleUpdates,
      u.Holds (xPart (paramCount a z) q) (yPart (paramCount a z) q) v) :
    ∃ s : AllowedPos z → R, ∀ e,
      (paramMatrix a a' z q *ᵥ s) e = exampleFinalRead v e := by
  let X := xPart (paramCount a z) q
  let Y := yPart (paramCount a z) q
  let s : AllowedPos z → R := fun f => exampleSourceRead v f.val
  have hSource : exampleSourceRead v = lowerEntries (spaceElem s) := by
    funext e
    by_cases he : exampleZ.symm e.row ≤ exampleZ.symm e.col
    · exact (spaceElem_apply_allowed s ⟨e, he⟩).symm
    · rw [exampleSourceRead_eq_zero v e he, lowerEntries, spaceElem]
      symm
      apply Finset.sum_eq_zero
      intro f _
      apply ite_eq_right
      rintro ⟨hr, hc⟩
      exact he (hr ▸ hc ▸ f.property)
  have hz : (permutationCoxeterSystem 14).BruhatLE z a :=
    bruhatLE_rev_mul_iff.mpr example_bruhat.1
  have hz' : (permutationCoxeterSystem 14).BruhatLE z a' :=
    bruhatLE_rev_mul_iff.mpr example_bruhat.2
  have hRead := exampleUpdates_readback X Y v hEq
  rw [hSource] at hRead
  have hSchedule := apply_interleaved_chart_schedule hz hz' 10 X Y
    (spaceElem s) (spaceElem_lower s)
  dsimp only at hSchedule
  change exampleFinalRead v = _ at hRead
  rw [exampleSchedule, hSchedule, apply_schedule_matrix hz hz' X Y _ (spaceElem_lower s)] at hRead
  rw [scheduleRight_eq (spaceElem s) a' z Y] at hRead
  refine ⟨s, fun e => ?_⟩
  let L : Matrix (Fin 14) (Fin 14) R := shearX a z X
  let Q : Matrix (Fin 14) (Fin 14) R := shearXInv a' z Y
  calc
    (paramMatrix a a' z q *ᵥ s) e = ((L * spaceElem s) * Q) e.row e.col :=
      (mul_spaceElem_mul_eq L Q s e).symm
    _ = (L * (spaceElem s * Q)) e.row e.col :=
      congrArg (fun M : Matrix (Fin 14) (Fin 14) R => M e.row e.col) (Matrix.mul_assoc _ _ _)
    _ = exampleFinalRead v e := (congrFun hRead e).symm

end Counting.RankExample
