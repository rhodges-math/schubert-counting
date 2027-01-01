module

public import SchubertCounting.Paper.CountingRankSevenIncidence
public import SchubertCounting.Paper.CountingRankLaplace

/-!
# The four labels of Remark 5.26

Each label is given by its anchor partition (one-based positions `ij`, nonanchor `↦` anchor):
* `L₁ = sevenLabel 0`: 21, 31 ↦ 11; 52 ↦ 32; 54, 55 ↦ 53; 64, 74 ↦ 33; 65, 66 ↦ 51; 75 ↦ 41;
  77 ↦ 76.
* `L₂ = sevenLabel 1`: 21, 31 ↦ 11; 43, 74 ↦ 33; 52 ↦ 32; 54, 55 ↦ 53; 65 ↦ 44; 66 ↦ 51;
  75, 77 ↦ 41.
* `L₃ = sevenLabel 2`: 21, 31 ↦ 11; 42 ↦ 32; 53, 63 ↦ 43; 55 ↦ 54; 65, 66 ↦ 51; 74 ↦ 73;
  75 ↦ 41; 77 ↦ 76.
* `L₄ = sevenLabel 3`: as `L₁`, except 64 ↦ 43.

The exponent row of a position `p` is `𝓔_p = V_p - V_{a(p)}`, with the potentials `V` of the
two charts. The weights are one, one, one and two (`sevenLabel_weight`).
-/

@[expose] public section

namespace Counting.RankSeven

open RankExample

/-- The anchor partitions of the four labels: for each position in row order, the row-order index
of its anchor. -/
def anchorTable : Fin 4 → List ℕ := ![
  [0, 0, 2, 0, 4, 5, 6, 7, 8, 9, 10, 4, 12, 12,
   12, 15, 16, 17, 5, 10, 10, 21, 22, 23, 5, 6, 26, 26],
  [0, 0, 2, 0, 4, 5, 6, 7, 5, 9, 10, 4, 12, 12,
   12, 15, 16, 17, 18, 9, 10, 21, 22, 23, 5, 6, 26, 6],
  [0, 0, 2, 0, 4, 5, 6, 4, 8, 9, 10, 11, 8, 13,
   13, 15, 16, 8, 18, 10, 10, 21, 22, 23, 23, 6, 26, 26],
  [0, 0, 2, 0, 4, 5, 6, 7, 8, 9, 10, 4, 12, 12,
   12, 15, 16, 17, 8, 10, 10, 21, 22, 23, 5, 6, 26, 26]]

private def detPlan : Fin 4 → List (Bool × ℕ) := ![
  [(false, 0), (false, 0), (false, 1), (false, 1), (false, 4), (true, 5),
   (false, 4), (false, 1), (false, 1), (true, 0), (false, 0)],
  [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0),
   (false, 0), (false, 1), (false, 1), (false, 0), (false, 0)],
  [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0),
   (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)],
  [(false, 0), (false, 0), (false, 1), (false, 1), (false, 1), (false, 3),
   (true, 4), (false, 3), (false, 0), (false, 0), (false, 0)]]

/-- The anchor of a position in the label `sevenLabel k`. -/
def sevenAnchor (k : Fin 4) (e : LowerPos 7) : LowerPos 7 :=
  posList.getD ((anchorTable k).getD (pidx e) 0) e

/-- **The four labels of Remark 5.26**: the anchor partitions above, with the exponent rows
`𝓔_p = V_p - V_{a(p)}`. -/
def sevenLabel (k : Fin 4) : Label 7 sevenD :=
  ⟨sevenAnchor k, fun e => sevenExp e - sevenExp (sevenAnchor k e)⟩

/-- The nonanchor positions of a label, in order. -/
def nonList (k : Fin 4) : List (sevenLabel k).NonAnchor :=
  posList.filterMap fun e => if h : sevenAnchor k e ≠ e then some ⟨e, h⟩ else none

/-- Each of the four labels has `sevenD` nonanchor positions. -/
theorem nonList_length (k : Fin 4) : (nonList k).length = sevenD := by
  revert k
  decide +kernel

private theorem nonList_chain (k : Fin 4) : (nonList k).IsChain (· < ·) := by
  revert k
  decide +kernel

private theorem card_nonAnchor (k : Fin 4) : Fintype.card (sevenLabel k).NonAnchor = sevenD := by
  revert k
  decide +kernel

private theorem nonAnchorAt_eq (k : Fin 4) (h : Fintype.card (sevenLabel k).NonAnchor = sevenD)
    (i : Fin sevenD) :
    (sevenLabel k).nonAnchorAt h i = ((nonList k).get (i.cast (nonList_length k).symm)).1 := by
  let I := (Fin.castOrderIso (nonList_length k)).trans (Fintype.orderIsoFinOfCardEq _ h)
  have hg := list_get_eq_orderIso (nonList k) (nonList_chain k) I (i.cast (nonList_length k).symm)
  rw [hg]
  rfl

/-- The exponent matrix of a label, read from the nonanchor list. -/
theorem sevenLabel_exponentMatrix (k : Fin 4) :
    (sevenLabel k).exponentMatrix =
      Matrix.of fun i j =>
        (sevenLabel k).row ((nonList k).get (i.cast (nonList_length k).symm)).1 j := by
  ext i j
  have e₁ : (sevenLabel k).exponentMatrix i j =
      (sevenLabel k).row ((sevenLabel k).nonAnchorAt (card_nonAnchor k) i) j := by
    unfold Label.exponentMatrix
    exact congrFun (congrFun (dite_eq_left (card_nonAnchor k)) i) j
  rw [e₁, nonAnchorAt_eq k (card_nonAnchor k) i]
  rfl

private theorem laplace_values (k : Fin 4) :
    laplaceDet sevenD (detPlan k) (Matrix.of fun i j =>
      (sevenLabel k).row ((nonList k).get (i.cast (nonList_length k).symm)).1 j) =
      ![1, 1, 1, 2] k := by
  revert k
  decide +kernel

/-- The exponent determinants are one, one, one and two. -/
theorem sevenLabel_det (k : Fin 4) : (sevenLabel k).exponentMatrix.det = ![1, 1, 1, 2] k := by
  rw [sevenLabel_exponentMatrix, ← laplaceDet_eq sevenD (detPlan k), laplace_values]

/-- The weights of the four labels are one, one, one and two. -/
theorem sevenLabel_weight (k : Fin 4) : (sevenLabel k).weight = ![1, 1, 1, 2] k := by
  rw [Label.weight, sevenLabel_det]
  revert k
  decide

/-- The four labels satisfy the conditions of Definition 2.34. -/
theorem sevenLabel_isLabel (k : Fin 4) : (sevenLabel k).IsLabel sevenZ where
  anchor_le := by
    revert k
    decide +kernel
  anchor_anchor := by
    revert k
    decide +kernel
  card_anchor := by
    rw [seven_card_allowedPos]
    revert k
    decide +kernel
  card_nonAnchor := card_nonAnchor k
  row_anchor e he := by
    change sevenAnchor k e = e at he
    change sevenExp e - sevenExp (sevenAnchor k e) = 0
    rw [he, sub_self]
  row_bound := by
    rw [seven_card_allowedPos]
    revert k
    decide +kernel
  det_ne := by
    rw [sevenLabel_det]
    revert k
    decide

/-- The four labels are distinct: their anchor partitions differ. -/
theorem sevenLabel_injective : Function.Injective sevenLabel := by
  intro k k' h
  have hp := congrArg (fun L : Label 7 sevenD => posList.map fun e => pidx (L.anchor e)) h
  clear h
  revert k k'
  decide +kernel

end Counting.RankSeven
