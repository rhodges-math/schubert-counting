module

public import SchubertCounting.Encodings.PermutationCodeWrite

/-! # Binary records of indexed natural values -/

@[expose] public section

namespace Encodings

open Complexity

/-- Write the unary field count followed by the ordered self-delimiting field values. -/
def naturalRecordCode (count : ℕ) (entry : ℕ → ℕ) : List Bool :=
  pair (List.replicate count true) (positiveListCode ((List.range count).map entry))

/-- The count header reads back exactly. -/
@[simp] theorem naturalRecordCode_count (count : ℕ) (entry : ℕ → ℕ) :
    (pairFst (naturalRecordCode count entry)).length = count := by
  simp only [naturalRecordCode, pairFst_pair, List.length_replicate]

/-- Read the selected field, with values clipped at the given computational cap. -/
def naturalRecordAt (cap : ℕ) (code : List Bool) (i : ℕ) : ℕ :=
  positiveValueBound cap (tokenTail (pairSnd code) i)

/-- A unary polynomial-time count and field reader give a polynomial-time record writer. -/
theorem naturalRecordCode_mem_FP {N : List Bool → ℕ} {F : List Bool → ℕ → ℕ}
    (hN : UnaryFn N) (hF : UnaryFn (fun z => F (pairFst z) (pairSnd z).length)) :
    (fun z => naturalRecordCode (N z) (F z)) ∈ FP :=
  mem_FP_pair hN.mem_FP (positiveListCode_range_mem_FP hN hF)

end Encodings
