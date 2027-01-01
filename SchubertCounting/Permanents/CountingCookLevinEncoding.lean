module

public import SchubertCounting.Permanents.CountingCookLevinFP
public import SchubertCounting.Permanents.CountingCookLevinEquiv
public import Complexitylib.SAT.Verifier

/-!
# Bounded CNF counts and the parsimonious Cook-Levin map

The intermediate wire is `pair (replicate width true) formula.encode`. Its value counts precisely
the declared finite assignments, whose reads past that width are false; malformed wires return zero.
-/

@[expose] public section

noncomputable section

namespace Permanents

open Complexity
open Complexity.SAT
open scoped Classical

/-- Pair the explicit unary assignment width with the existing SAT formula encoding. -/
def boundedCNFCode (width : ℕ) (formula : CNF) : List Bool :=
  pair (List.replicate width true) (CNF.encode formula)

/-- Count declared finite assignments of a canonical bounded-CNF wire, rejecting malformed data. -/
def boundedCNFCount (code : List Bool) : ℕ :=
  match CNF.decode? (pairSnd code) with
  | none => 0
  | some formula =>
      if code = boundedCNFCode (pairFst code).length formula then
        countCNF (pairFst code).length formula
      else 0

/-- A bounded-CNF wire counts exactly its declared finite satisfying assignments. -/
theorem boundedCNFCount_code (width : ℕ) (formula : CNF) :
    boundedCNFCount (boundedCNFCode width formula) = countCNF width formula := by
  simp only [boundedCNFCount, boundedCNFCode, pairSnd_pair, CNF.decode?_encode,
    pairFst_pair, List.length_replicate, ↓reduceIte]

/-- The counting reduction query, retaining the whole deterministic tableau box. -/
def countingCookLevinQuery (machine : TM 1) (budget witnessBound : Polynomial ℕ)
    (input : List Bool) : List Bool :=
  boundedCNFCode
    (cookLevinWitnessVariables (Fintype.card machine.Q) budget
      (delimit input) (witnessBound.eval input.length))
    (freeTableauCNF machine.toNTM
      (cookLevinSteps budget (delimit input) (witnessBound.eval input.length))
      (delimit input) (witnessBound.eval input.length))

/-- Machine-defined witness counts admit finite formulas with uniform FP encodings and widths. -/
theorem sharpP_parsimonious_formula {f : List Bool → ℕ} (hf : f ∈ RelativizedClasses.SharpP) :
    ∃ width : List Bool → ℕ, UnaryFn width ∧ ∃ formula : List Bool → CNF,
      (fun input => (formula input).encode) ∈ FP ∧
      ∀ input, countCNF (width input) (formula input) = f input := by
  obtain ⟨witnessBound, verifier, hverifier, hcount⟩ := hf
  obtain ⟨machine, budget, hmachine, _⟩ := exists_singleTape_verifier hverifier
  have hprefix : delimit ∈ FP := mem_FP_of_eq
    (mem_FP_pair id_mem_FP (constFn_mem_FP [])) fun input => by
      simp only [pair, List.append_nil, id_eq]
  have hwidth := RelativizedClasses.polynomialLength_unary witnessBound
  refine ⟨(fun input => cookLevinWitnessVariables (Fintype.card machine.Q) budget
      (delimit input) (witnessBound.eval input.length)),
    cookLevinWitnessVariables_unary (Fintype.card machine.Q) budget hprefix hwidth,
    (fun input => freeTableauCNF machine.toNTM
      (cookLevinSteps budget (delimit input) (witnessBound.eval input.length))
      (delimit input) (witnessBound.eval input.length)),
    freeTableauCode_mem_FP machine.toNTM budget hprefix hwidth, ?_⟩
  intro input
  exact (freeTableau_count_witnessCount machine budget hmachine input _).trans
    (hcount input).symm

end Permanents
