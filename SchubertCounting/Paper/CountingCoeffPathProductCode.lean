module

public import SchubertCounting.Paper.CountingFPLeadingJoinProd
public import SchubertCounting.LinearProgramming.Vectors.Loop
public import SchubertCounting.Paper.CountingPrimeDescStr

/-!
# Coded products along paths

A sequence of square matrix systems is multiplied by chaining its state spaces.
The state count grows linearly with the path length. Padding the intermediate
codes to the final width keeps the iteration polynomial-time.
-/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming SkewFields SkewFP
open LeadingCode PrimeChart

/-- A product of the initial system with `i` factors has one new factor and one connector
per step. -/
def coeffPathStates (base factor mid : ℕ) : ℕ → ℕ
  | 0 => base
  | i + 1 => coeffPathStates base factor mid i + (mid + factor)

/-- The chain state count is linear in the number of added factors. -/
theorem coeffPathStates_eq (base factor mid i : ℕ) :
    coeffPathStates base factor mid i = base + i * (mid + factor) := by
  induction i with
  | zero => simp [coeffPathStates]
  | succ i ih => simp only [coeffPathStates, ih, Nat.succ_mul, Nat.add_assoc]

/-- Width in bits of a coded square matrix output with the given number of states. -/
def coeffPathSystemWidth (F : FieldCode) (z : List Bool) (g m n : ℕ) : ℕ :=
  ((2 * g + 1) * ((m + n) * (m + n))) * F.w z

/-- Add a factor to the product system, retaining the padding used by the loop. -/
def coeffPathJoinStep (F : FieldCode) (z factor state : List Bool)
    (g base m n cap i : ℕ) : List Bool :=
  let states := coeffPathStates base m n i
  fitTo cap (joinCode F z (state.take (coeffPathSystemWidth F z g states n)) factor
    g states n m n n)

/-- The coded product of one initial square matrix system and a sequence of factors. -/
def coeffPathProductS (F : FieldCode) (z x : List Bool) (factor : ℕ → List Bool)
    (g base m n l : ℕ) : List Bool :=
  let cap := coeffPathSystemWidth F z g (coeffPathStates base m n l) n
  loopN (fun i state => coeffPathJoinStep F z (factor i) state g base m n cap i) l (fitTo cap x)

private theorem coeffPathStates_unary {A B N I : List Bool → ℕ}
    (hA : UnaryFn A) (hB : UnaryFn B) (hN : UnaryFn N) (hI : UnaryFn I) :
    UnaryFn (fun z => coeffPathStates (A z) (B z) (N z) (I z)) :=
  (hA.add (hI.mul (hN.add hB))).of_eq (fun _ => (coeffPathStates_eq _ _ _ _).symm)

private theorem coeffPathSystemWidth_unary {F : FieldCode} {Z : List Bool → List Bool}
    {G M N : List Bool → ℕ} (hZ : Z ∈ FP) (hG : UnaryFn G) (hM : UnaryFn M) (hN : UnaryFn N) :
    UnaryFn (fun z => coeffPathSystemWidth F (Z z) (G z) (M z) (N z)) :=
  ((((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul
    ((hM.add hN).mul (hM.add hN))).mul (F.w_unary.comp hZ)

/-- Chaining coded square systems takes polynomial time with a unary bound on the path length. -/
theorem coeffPathProductS_FP {F : FieldCode} {Z X : List Bool → List Bool}
    {A : List Bool → ℕ → List Bool} {G Base M N L : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hA : SFam A) (hG : UnaryFn G)
    (hBase : UnaryFn Base) (hM : UnaryFn M) (hN : UnaryFn N) (hL : UnaryFn L) :
    (fun z => coeffPathProductS F (Z z) (X z) (A z) (G z) (Base z) (M z) (N z) (L z)) ∈ FP := by
  have hSize := coeffPathStates_unary hBase hM hN hL
  have hCap := coeffPathSystemWidth_unary (F := F) hZ hG hSize hN
  have hz := mem_FP_comp ctx₂_mem_FP hZ
  have hg := hG.comp ctx₂_mem_FP
  have hb := hBase.comp ctx₂_mem_FP
  have hm := hM.comp ctx₂_mem_FP
  have hn := hN.comp ctx₂_mem_FP
  have hs := coeffPathStates_unary hb hm hn UnaryFn.idx
  have hStateWidth := coeffPathSystemWidth_unary (F := F) hz hg hs hn
  have hp := take_mem_FP (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) hStateWidth
  unfold coeffPathProductS
  exact loopN_mem_FP
    (step := fun z i state =>
      coeffPathJoinStep F (Z z) (A z i) state (G z) (Base z) (M z) (N z)
        (coeffPathSystemWidth F (Z z) (G z) (coeffPathStates (Base z) (M z) (N z) (L z)) (N z)) i)
    (fitTo_mem_FP (hCap.comp ctx₂_mem_FP)
      (joinCode_FP hz hp (hA.at ctx₂_mem_FP UnaryFn.idx) hg hs hn hm hn hn))
    (fitTo_mem_FP hCap hX) hL hCap
    (fun _ _ _ _ => length_fitTo _ _) (fun _ => length_fitTo _ _)

end Counting
