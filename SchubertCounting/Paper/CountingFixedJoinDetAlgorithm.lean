module

public import SchubertCounting.Paper.CountingFixedJoinProductInitial

/-! # Building full nested squares and reading the last inverse diagonal block -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {E : Type} [Field E] [DecidableEq E]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s hX hY : ℕ}

/-- The row and column orders of a square prefix. -/
structure OrderPrefix (s j : ℕ) where
  /-- The rows of the prefix, in order. -/
  row : Fin j → Fin s
  /-- The columns of the prefix, in order. -/
  col : Fin j → Fin s

/-- Add the selected row and column as the last positions. -/
def OrderPrefix.extend {j : ℕ} (pre : OrderPrefix s j) (p : Fin s × Fin s) :
    OrderPrefix s (j + 1) :=
  ⟨Fin.snoc pre.row p.1, Fin.snoc pre.col p.2⟩

/-- Restrict each affine coefficient to the same selected rows and columns. -/
def OrderPrefix.coefficients {j : ℕ} (pre : OrderPrefix s j)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E) :
    Option (ι ⊕ κ) → Matrix (Fin j) (Fin j) E :=
  fun l => (C l).submatrix pre.row pre.col

/-- A candidate extension is full and chooses unused row and column indices. -/
def fullPrefixExtension {j : ℕ} (pre : OrderPrefix s j)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (p : Fin s × Fin s) : Bool :=
  decide (∀ i : Fin j, pre.row i ≠ p.1 ∧ pre.col i ≠ p.2) &&
    productBaseFull ((pre.extend p).coefficients C) TX TY eX eY

/-- Try every row and column pair until a full next square is found. -/
def selectFullPrefix {j : ℕ} (pre : OrderPrefix s j)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) : Option (Fin s × Fin s) :=
  ((List.finRange s).flatMap fun i => (List.finRange s).map fun j => (i, j)).find?
    (fullPrefixExtension pre C TX TY eX eY)

/-- A returned extension uses a full square at the base tuples. -/
theorem selectFullPrefix_full {j : ℕ} (pre : OrderPrefix s j)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) {p : Fin s × Fin s}
    (hp : selectFullPrefix pre C TX TY eX eY = some p) :
    (∀ i : Fin j, pre.row i ≠ p.1 ∧ pre.col i ≠ p.2) ∧
      productBaseFull ((pre.extend p).coefficients C) TX TY eX eY = true := by
  unfold selectFullPrefix at hp
  simpa only [fullPrefixExtension, Bool.and_eq_true, decide_eq_true_eq] using List.find?_some hp

/-- The finite search succeeds whenever an unused full extension exists. -/
theorem selectFullPrefix_exists {j : ℕ} (pre : OrderPrefix s j)
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY)
    (h : ∃ p, fullPrefixExtension pre C TX TY eX eY p = true) :
    ∃ p, selectFullPrefix pre C TX TY eX eY = some p := by
  cases he : selectFullPrefix pre C TX TY eX eY with
  | some p => exact ⟨p, rfl⟩
  | none =>
      unfold selectFullPrefix at he
      obtain ⟨p, hp⟩ := h
      have hm : p ∈ (List.finRange s).flatMap (fun i => (List.finRange s).map fun j => (i, j)) :=
        List.mem_flatMap.mpr
            ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩
      exact ((List.find?_eq_none.mp he) p hm hp).elim

/-- Extend nested squares and subtract the order of each last inverse diagonal block. -/
def productDetOrderLoop (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (width : ℕ) (costX : ι → ℤ) (costY : κ → ℤ) :
    (j : ℕ) → Option (OrderPrefix s j × ℤ)
  | 0 => some (⟨Fin.elim0, Fin.elim0⟩, 0)
  | j + 1 => do
      let (pre, order) ← productDetOrderLoop C TX TY eX eY width costX costY j
      let p ← selectFullPrefix pre C TX TY eX eY
      let next := pre.extend p
      let pivot : Fin (j + 1) → E := Pi.single (Fin.last j) 1
      let orders ← productScalarOrders (next.coefficients C) TX TY eX eY width costX
          costY pivot [pivot]
      match orders with
      | [x] => x.recTopCoe none fun d => some (next, order - d)
      | _ => none

/-- First test fullness, then compute the normalized determinant order from the full squares. -/
def productDetOrder (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (width : ℕ) (costX : ι → ℤ) (costY : κ → ℤ) :
    Option (WithTop ℤ) :=
  if productBaseFull C TX TY eX eY then
    (productDetOrderLoop C TX TY eX eY width costX costY s).map fun x => ↑x.2
  else some ⊤

/-- When the base pencil is singular the determinant order is infinite. -/
theorem productDetOrder_eq_top_of_singular (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (width : ℕ) (costX : ι → ℤ) (costY : κ → ℤ)
    (h : productBaseFull C TX TY eX eY = false) :
    productDetOrder C TX TY eX eY width costX costY = some ⊤ := by
  simp [productDetOrder, h]

end Counting.FixedJoin
