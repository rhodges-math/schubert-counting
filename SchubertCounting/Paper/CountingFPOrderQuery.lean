module

public import SchubertCounting.Paper.CountingFPOrderSystemFP

/-!
# Primary order queries for signed linear systems

The first nonzero terminal coefficient determines the least primary value. A zero series
returns a one-bit code, and a nonzero series returns the finite value as a signed word.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module FPLinearAlgebra LinearProgramming Complexity CanonFP

/-- A state word is shorter than the dimension of the full canonical form. -/
theorem IsCanonOf.word_length_lt {K : Type*} [Field K] {g : ℕ} {a : Fin g → ℤ}
    {X : CanonData (Fin g × Bool) K} {f : SeriesField K (Fin g) a}
    (hf : IsCanonOf a X f) (i : Fin X.dim) : (X.words i).length < X.dim := by
  change IsFullCanon _ _ _ _ _ _ at hf
  have hr := hf.range
  have hfin : (canonSet ((CentralCoeffs.free K a).wordCoeff f) (wordPrec a)).Finite :=
    hr ▸ Set.finite_range _
  have hlen := length_lt_ncard_canonSet (hR_wordPrec a) hfin (hr ▸ Set.mem_range_self i)
  rw [← hr, Set.ncard_range_of_injective hf.injective, Nat.card_fin] at hlen
  exact hlen

namespace SkewFP

variable (F : FieldCode) (z : List Bool)

/-- The primary order code from a full canonical form. -/
def canonOrderS (W g D : ℕ) (A X : List Bool) : List Bool :=
  let j := firstTermS F z X g D
  if j < uval X then true :: canonWeightS W g D A X j else [false]

/-- The primary order code gives the least primary value, or records that the series is zero. -/
theorem canonOrderS_spec {W g D : ℕ} (a : Fin g → ℤ) (X : CanonData (Fin g × Bool) (F.K z))
    (f : SeriesField (F.K z) (Fin g) a) (hf : IsCanonOf a X f) (hX : X.dim ≤ D) :
    let ans := canonOrderS F z W g D (vecStr W (padVec a) g) (canonCode F z g D X)
    (f = 0 ∧ ans = [false]) ∨
      ∃ m, IsLeast {d | valPart a d f ≠ 0} m ∧ ans = true :: word W m := by
  dsimp only
  cases hj : firstTerm X.rep.term with
  | none =>
    rw [canonOrderS]
    dsimp only
    rw [firstTermS_none X hX hj, uval_canonCode X hX, ite_eq_right (lt_irrefl _)]
    exact Or.inl ⟨full_firstTerm_none a f hf hj, rfl⟩
  | some j =>
    refine Or.inr ⟨wordPot a X.words j, isLeast_valPart f hf hj, ?_⟩
    rw [canonOrderS]
    dsimp only
    rw [firstTermS_some X hX hj, uval_canonCode X hX, ite_eq_left j.2,
      canonWeightS_code a X hX j ((hf.word_length_lt j).le.trans hX)]

/-- The primary order query for a canonical code is polynomial-time. -/
theorem canonOrderS_FP {Z A X : List Bool → List Bool} {W G D : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : A ∈ FP) (hX : X ∈ FP)
    (hW : UnaryFn W) (hG : UnaryFn G) (hD : UnaryFn D) :
    (fun q => canonOrderS F (Z q) (W q) (G q) (D q) (A q) (X q)) ∈ FP := by
  have hj := firstTermS_unary (F := F) hZ hX hG hD
  unfold canonOrderS
  exact FPPred.ite_mem_FP (FPPred.lt hj (uval_unary hX))
    (mem_FP_comp (canonWeightS_FP hW hG hD hj hA hX) (Cobham.cons_mem_FP true))
    (constFn_mem_FP [false])

/-- Test whether a shifted primary order is nonnegative on codes. -/
def nonnegOrderS (W g D : ℕ) (A X shift : List Bool) : Bool :=
  let j := firstTermS F z X g D
  if j < uval X then !msb (wadd (canonWeightS W g D A X j) shift) else true

namespace CanonOps

variable {F} {G D : List Bool → ℕ} {A : (z : List Bool) → Fin (G z) → ℤ}
  (O : CanonOps F G D A)

/-- The order query for an output entry of a signed linear system. -/
def outputOrderS (z σ costs : List Bool) (W nm np nq i j : ℕ) : List Bool :=
  canonOrderS F z W (G z) (D z) costs (O.outputEntryS z σ nm np nq i j)

end CanonOps

end SkewFP

end Counting
