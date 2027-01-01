module

public import SchubertCounting.Paper.CountingFPOptWindowInterior
public import SchubertCounting.Paper.CountingFPOptWindowFirst

/-!
# The interior test on window codes

Read the pivot row of each reduced column and test the entries for zero. A highest-slot
column must have zeros off its own pivot. Every lowest-slot row must vanish.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity LinearProgramming

/-- The first numbered row in coordinate `i`. -/
abbrev windowLowRow (l i : ℕ) : ℕ := i * (2 * l)

/-- The last numbered row in coordinate `i`. -/
abbrev windowHighRow (l i : ℕ) : ℕ := windowLowRow l i + (2 * l - 1)

/-- The coordinate test of the interior condition, using a reduced basis and a test for zero
entries. -/
def windowInteriorS (rows : ℕ → ℕ) (zero : ℕ → ℕ → Bool) (s l k : ℕ) : Bool :=
  decide ((∀ i < s, ∃ j < k, rows j = windowHighRow l i ∧
            ∀ r < s * (2 * l), r ≠ windowHighRow l i → zero r j = true) ∧
    ∀ i < s, ∀ j < k, zero (windowLowRow l i) j = true)

private theorem windowUnitColumn_fpPred {Zero : List Bool → ℕ → ℕ → Bool}
    {X : List Bool → List Bool} {N R J : List Bool → ℕ}
    (hX : X ∈ FP) (hN : UnaryFn N) (hR : UnaryFn R) (hJ : UnaryFn J)
    (hZero : ∀ {C : List Bool → List Bool} {I K : List Bool → ℕ}, C ∈ FP →
      UnaryFn I → UnaryFn K → FPPred fun w => Zero (C w) (I w) (K w) = true) :
    FPPred fun w => ∀ r < N w, r ≠ R w → Zero (X w) r (J w) = true := by
  have hz := hZero (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx hJ.lift
  refine (FPPred.forall_lt hN ((FPPred.eq UnaryFn.idx hR.lift).or hz)).of_iff fun w => ?_
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  constructor
  · intro h r hr hne
    exact (h r hr).resolve_left hne
  · intro h r hr
    by_cases he : r = R w
    · exact Or.inl he
    · exact Or.inr (h r hr he)

private theorem windowHasUnitColumn_fpPred {Rows : List Bool → ℕ → ℕ}
    {Zero : List Bool → ℕ → ℕ → Bool} {X : List Bool → List Bool}
    {N R K : List Bool → ℕ} (hX : X ∈ FP) (hN : UnaryFn N) (hR : UnaryFn R) (hK : UnaryFn K)
    (hRows : ∀ {C : List Bool → List Bool} {J : List Bool → ℕ}, C ∈ FP →
      UnaryFn J → UnaryFn fun w => Rows (C w) (J w))
    (hZero : ∀ {C : List Bool → List Bool} {I J : List Bool → ℕ}, C ∈ FP →
      UnaryFn I → UnaryFn J → FPPred fun w => Zero (C w) (I w) (J w) = true) :
    FPPred fun w => ∃ j < K w, Rows (X w) j = R w ∧
      ∀ r < N w, r ≠ R w → Zero (X w) r j = true := by
  have hx := mem_FP_comp pairFst_mem_FP hX
  refine (FPPred.exists_lt hK ((FPPred.eq (hRows hx UnaryFn.idx) hR.lift).and
    (windowUnitColumn_fpPred hx hN.lift hR.lift UnaryFn.idx hZero))).of_iff fun w => ?_
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The interior test takes polynomial time on the reduced basis. -/
theorem windowInteriorS_FP {Rows : List Bool → ℕ → ℕ} {Zero : List Bool → ℕ → ℕ → Bool}
    {S L K : List Bool → ℕ} (hS : UnaryFn S) (hL : UnaryFn L) (hK : UnaryFn K)
    (hRows : ∀ {C : List Bool → List Bool} {J : List Bool → ℕ}, C ∈ FP →
      UnaryFn J → UnaryFn fun w => Rows (C w) (J w))
    (hZero : ∀ {C : List Bool → List Bool} {I J : List Bool → ℕ}, C ∈ FP →
      UnaryFn I → UnaryFn J → FPPred fun w => Zero (C w) (I w) (J w) = true) :
    (fun w => [windowInteriorS (Rows w) (Zero w) (S w) (L w) (K w)]) ∈ FP := by
  have hL₂ := (UnaryFn.const 2).mul hL
  have hLow := UnaryFn.idx.mul hL₂.lift
  have hHigh := hLow.add (hL₂.lift.sub (UnaryFn.const 1))
  have hTop : FPPred fun w => ∀ i < S w, ∃ j < K w, Rows w j = windowHighRow (L w) i ∧
      ∀ r < S w * (2 * L w), r ≠ windowHighRow (L w) i → Zero w r j = true := by
    refine (FPPred.forall_lt hS (windowHasUnitColumn_fpPred pairFst_mem_FP
      (hS.mul hL₂).lift hHigh hK.lift hRows hZero)).of_iff fun w => ?_
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  have hX' := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hBot : FPPred fun w => ∀ i < S w, ∀ j < K w,
      Zero w (windowLowRow (L w) i) j = true := by
    refine (FPPred.forall_lt hS (FPPred.forall_lt hK.lift
      (hZero hX' hLow.lift UnaryFn.idx))).of_iff fun w => ?_
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  exact (hTop.and hBot).flag_mem_FP

end Counting.OptFP

