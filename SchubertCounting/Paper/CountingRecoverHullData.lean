module

public import SchubertCounting.Paper.CountingLatticeSquareLabel
public import SchubertCounting.Paper.CountingLatticeProblem

/-!
# The square containing all the minors, as data of an order problem

For the triple `(a, a'; z)` (first chart `X` for `(a, z)`, column system `C` of the square system
for the second chart `(a', z)`), the square has
* rows: the update rows of `C` and **all** `N` observation rows (`Counting.HullRow`);
* columns: the variable coordinates of `C` and `ℓ(w)` new columns (`Counting.HullCol`);
* entries (`Counting.hullSq X y β B`): the update rows `D` with zeros in the new columns, and the
  observation rows `diag(β_e) E` on the original columns with the block `B` in the new ones.

Its **incidences** (`Counting.HullInc`) are the pairs (row block, version) of the original
columns, the row blocks being the update blocks and the single observation rows, and one incidence
for each entry of `B`; `Counting.hullBlk M f` is the block of `f`.

`Counting.hullData p κ β` is the square as data of an order problem (`OptData`): the letters
are the parameters `x_i` (`U_i` replacing `x_i`), the polynomial matrices `B_f` are the blocks of
the square at `x_i = U_i`, `y_g = 1`, `β = 1` and `B = (1)`, and the costs are: `a_i` for the
letters, `a_g` (the cost of `y_g`) on the marked incidence of update `g` (the block of the source
column, which carries `y_g`), `-β_e` on the observation incidence of position `e`, and `0` on every
other incidence; `Σ` is the identity.
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- The number of steps of the column system of the second chart. -/
abbrev hullG : ℕ := (chartSteps a' z).length

/-- Rows of the square: the update rows and all observation rows. -/
abbrev HullRow : Type := (chartCols a' z).NewIdx ⊕ LowerPos n

/-- Columns of the square: the variable coordinates and `ℓ(w)` new columns. -/
abbrev HullCol : Type :=
  ((chartCols a' z).InitIdx ⊕ (chartCols a' z).NewIdx) ⊕ Fin (numParams a a' z)

/-- The incidences of the square: (row block, version) pairs of the original columns, and the
entries of the new columns. -/
abbrev HullInc : Type :=
  ((Fin (hullG a' z) ⊕ LowerPos n) × ColSystem.Ver n (hullG a' z)) ⊕
    (LowerPos n × Fin (numParams a a' z))

section Square

variable {Q : Type*} [Ring Q]

/-- **The square**: update rows `D` with zeros in the new columns; observation rows
`diag(β_e) E` with the block `B` in the new columns. -/
def hullSq (X : Matrix (Fin n) (Fin n) Q) (y : Fin (hullG a' z) → Q) (β : LowerPos n → Q)
    (B : Matrix (LowerPos n) (Fin (numParams a a' z)) Q) :
    Matrix (HullRow a' z) (HullCol a a' z) Q
  | .inl u, .inl v => (chartCols a' z).sq X y (fun w => w.1.1) (fun w => w.1.1) (.inr u) v
  | .inl _, .inr _ => 0
  | .inr e, .inl v => β e * (chartCols a' z).obs X LowerPos.row LowerPos.col e v
  | .inr e, .inr c => B e c

/-- The row block of a row of the square. -/
def hullRowBlk : HullRow a' z → Fin (hullG a' z) ⊕ LowerPos n
  | .inl u => .inl u.1.1
  | .inr e => .inr e

/-- The version of an original column of the square (`none` for a new column). -/
def hullColVer : HullCol a a' z → Option (ColSystem.Ver n (hullG a' z))
  | .inl v => some ((chartCols a' z).verOf v)
  | .inr _ => none

/-- Whether the entry `(r, c)` lies in the block of the incidence `f`. -/
def InHullBlk : HullInc a a' z → HullRow a' z → HullCol a a' z → Prop
  | .inl (bk, v), r, c => hullRowBlk a' z r = bk ∧ hullColVer a a' z c = some v
  | .inr (e, j), r, c => r = .inr e ∧ c = .inr j

/-- Membership in the block of an incidence is decidable. -/
instance (f : HullInc a a' z) (r : HullRow a' z) (c : HullCol a a' z) :
    Decidable (InHullBlk a a' z f r c) := by
  rcases f with ⟨bk, v⟩ | ⟨e, j⟩ <;> unfold InHullBlk <;> infer_instance

/-- **The block `A_f`** of the incidence `f` in a matrix of the shape, with zeros
elsewhere. -/
def hullBlk (M : Matrix (HullRow a' z) (HullCol a a' z) Q) (f : HullInc a a' z) :
    Matrix (HullRow a' z) (HullCol a a' z) Q :=
  fun r c => if InHullBlk a a' z f r c then M r c else 0

/-- An entry lies in a block exactly when the block is that of its incidence, except for the
entries of the update rows in the new columns, which lie in no block. -/
theorem inHullBlk_iff (f : HullInc a a' z) (r : HullRow a' z) (c : HullCol a a' z) :
    InHullBlk a a' z f r c ↔
      (∃ v, c = .inl v ∧ f = .inl (hullRowBlk a' z r, (chartCols a' z).verOf v)) ∨
      (∃ e j, r = .inr e ∧ c = .inr j ∧ f = .inr (e, j)) := by
  rcases f with ⟨bk, w⟩ | ⟨e, j⟩ <;> rcases c with v | j' <;>
    simp [InHullBlk, hullColVer, eq_comm, and_comm]

end Square

section Data

/-- The marked incidence of the update `g`: its row block with the version of the source column,
whose block carries `y_g`. -/
def markedInc (g : Fin (hullG a' z)) : HullInc a a' z :=
  .inl (.inl g, (chartCols a' z).hold g ((chartCols a' z).c g))

/-- The observation incidence of the position `e`: its row with the final version of its column. -/
def obsInc (e : LowerPos n) : HullInc a a' z :=
  .inl (.inr e, (chartCols a' z).hold (hullG a' z) e.col)

/-- The index in `q = (x, y)` of the parameter `y_g` of the update `g` (§2.6: `y` follows `x`). -/
def yParIdx (g : Fin (hullG a' z)) : ℕ := paramCount a z + ((chartSteps a' z).get g).2.2

/-- The cost of the parameter `y_g`: the entry of `κ` at its index (`0` beyond `ℓ(w)`). -/
def yCostOf (κ : Fin (numParams a a' z) → ℤ) (g : Fin (hullG a' z)) : ℤ :=
  if h : yParIdx a a' z g < numParams a a' z then κ ⟨_, h⟩ else 0

/-- **The incidence costs of the square**: `a_g` on the marked incidence of update `g`, `-β_e` on
the observation incidence of position `e`, `0` elsewhere. -/
def hullCost (κ : Fin (numParams a a' z) → ℤ) (β : LowerPos n → ℤ) : HullInc a a' z → ℤ
  | .inl (.inl g, v) => if v = (chartCols a' z).hold g ((chartCols a' z).c g) then
      yCostOf a a' z κ g else 0
  | .inl (.inr e, v) => if v = (chartCols a' z).hold (hullG a' z) e.col then -β e else 0
  | .inr _ => 0

variable (k : Type*) [Field k]

/-- The first factor at the letters: `x_i ↦ U_i` (extended by `1`). -/
noncomputable def xLetter : ℕ → NCPoly k (paramCount a z) := fun j =>
  if h : j < paramCount a z then MonoidAlgebra.single (FreeMonoid.of ⟨j, h⟩) 1 else 1

/-- The square at `x_i = U_i`, `y_g = 1`, `β = 1` and all new entries `1`. -/
noncomputable def hullPoly : Matrix (HullRow a' z) (HullCol a a' z) (NCPoly k (paramCount a z)) :=
  hullSq a a' z (shearX a z (xLetter a z k)) (fun _ => 1) (fun _ => 1) (fun _ _ => 1)

end Data

end Counting
