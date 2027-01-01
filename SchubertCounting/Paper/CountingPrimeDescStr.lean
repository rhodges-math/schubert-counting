module

public import SchubertCounting.Paper.CountingPrimeChartRead
public import SchubertCounting.Paper.CountingPrimeDescShear

/-! # String codes for the acyclic descriptions of the data at one prime

A list code concatenates the delimited codes of its entries in index order.
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming

/-- A string-valued family polynomial-time in a context and a unary index. -/
def SFam (F : List Bool → ℕ → List Bool) : Prop :=
  (fun q => F (pairFst q) (pairSnd q).length) ∈ FP

/-- Evaluate a string-valued family at a polynomial-time context and index. -/
theorem SFam.at {F : List Bool → ℕ → List Bool} {X : List Bool → List Bool} {I : List Bool → ℕ}
    (hF : SFam F) (hX : X ∈ FP) (hI : UnaryFn I) : (fun z => F (X z) (I z)) ∈ FP :=
  mem_FP_of_eq (mem_FP_comp (mem_FP_pair hX hI) hF) fun z => by
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Framing a string by its delimiter is polynomial-time. -/
theorem delimit_FP : delimit ∈ FP :=
  mem_FP_of_eq (mem_FP_pair id_mem_FP (constFn_mem_FP [])) fun z => by
    simp only [pair, id_eq, List.append_nil]

/-- Encode the strings with indices below `m` as a list of delimited entries. -/
def rangeListEnc (m : ℕ) (g : ℕ → List Bool) : List Bool :=
  (List.range m).flatMap fun i => delimit (g i)

/-- The string code of an edge labelled by a constant or a letter. -/
def edgeStr (src dst : ℕ) (letter : Bool) (label : ℕ) : List Bool :=
  pair (List.replicate src true)
    (pair (List.replicate dst true) (pair [letter] (List.replicate label true)))

/-- Coding an edge from unary numbers is polynomial-time. -/
theorem edgeStr_FP {S D L : List Bool → ℕ} (letter : Bool)
    (hS : UnaryFn S) (hD : UnaryFn D) (hL : UnaryFn L) :
    (fun y => edgeStr (S y) (D y) letter (L y)) ∈ FP :=
  mem_FP_pair hS (mem_FP_pair hD (mem_FP_pair (constFn_mem_FP [letter]) hL))

/-- The code of a description with one constant edge. -/
def constDescStr (c : ℕ) : List Bool :=
  pair (List.replicate 2 true) (delimit (edgeStr 0 1 false c))

/-- The code of a description with no edges. -/
def zeroDescStr : List Bool := pair (List.replicate 2 true) []

end Counting.PrimeChart
