module

public import SchubertCounting.Paper.CountingLabelPositions
public import SchubertCounting.Paper.CountingLabelValue
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Labels (Definition 2.34) and their parameter values (2.37)

A partition of the lower positions is recorded by its anchor map `e ↦ j(e)`, the first
position of the class of `e` (`j(e) ≤ e`, `j(j(e)) = j(e)`); the classes are the fibres, and their
number is the number of anchors.
* `Label n d`: an anchor map and integer rows `α_e ∈ ℤ^ℓ(w)`.
* `Label.IsLabel z L`: the conditions of Definition 2.34, with `m = #AllowedPos z` classes, rows
  in `[-m, m]^ℓ(w)`, `α = 0` at the anchors and the matrix `𝓔` of nonanchor rows nonsingular.
* `Label.exponentMatrix` (the exponent matrix `𝓔`), `Label.weight = |det 𝓔|`, `Label.values ω`:
  the parameter values `W` (2.37).
* `rowVal_values`, `values_unique`: `W` solves (2.37), uniquely.
* `linearIndependent_values`: the values `W` are linearly independent when the `ω` are.
-/

@[expose] public section

namespace Counting

variable {n d b : ℕ}

/-- **A label** (Definition 2.34): a partition of the lower positions, recorded by the anchor
map `e ↦ j(e)` (the first position of the class of `e`), and an integer row `α_e ∈ ℤ^ℓ(w)` for
each position. -/
structure Label (n d : ℕ) where
  /-- The anchor `j(e)` of the class of `e`. -/
  anchor : LowerPos n → LowerPos n
  /-- The integer row `α_e`. -/
  row : LowerPos n → Fin d → ℤ

namespace Label

variable (L : Label n d)

/-- The anchors `J`: the first positions of the classes. -/
def Anchor : Type := {e : LowerPos n // L.anchor e = e}

/-- The positions other than the first of their class. -/
def NonAnchor : Type := {e : LowerPos n // L.anchor e ≠ e}

/-- The anchors are finitely many. -/
instance : Fintype L.Anchor := inferInstanceAs (Fintype {e : LowerPos n // L.anchor e = e})

/-- The anchors in the order of positions (the ordered list `J`). -/
instance : LinearOrder L.Anchor := inferInstanceAs (LinearOrder {e : LowerPos n // L.anchor e = e})

/-- The nonanchor positions are finitely many. -/
instance : Fintype L.NonAnchor := inferInstanceAs (Fintype {e : LowerPos n // L.anchor e ≠ e})

/-- The nonanchor positions in the order of positions (the rows of `𝓔`). -/
instance : LinearOrder L.NonAnchor :=
  inferInstanceAs (LinearOrder {e : LowerPos n // L.anchor e ≠ e})

/-- The `k`th nonanchor position in order, when there are `ℓ(w)` of them. -/
def nonAnchorAt (h : Fintype.card L.NonAnchor = d) (k : Fin d) : LowerPos n :=
  (Fintype.orderIsoFinOfCardEq L.NonAnchor h k).1

/-- The `k`th nonanchor position is not an anchor. -/
theorem anchor_nonAnchorAt_ne (h : Fintype.card L.NonAnchor = d) (k : Fin d) :
    L.anchor (L.nonAnchorAt h k) ≠ L.nonAnchorAt h k :=
  (Fintype.orderIsoFinOfCardEq L.NonAnchor h k).2

/-- Every nonanchor position occurs in the enumeration. -/
theorem exists_nonAnchorAt (h : Fintype.card L.NonAnchor = d) {e : LowerPos n}
    (he : L.anchor e ≠ e) : ∃ k, L.nonAnchorAt h k = e :=
  ⟨(Fintype.orderIsoFinOfCardEq L.NonAnchor h).symm (⟨e, he⟩ : L.NonAnchor),
    congrArg Subtype.val ((Fintype.orderIsoFinOfCardEq L.NonAnchor h).apply_symm_apply
      (⟨e, he⟩ : L.NonAnchor))⟩

/-- The enumeration of the nonanchor positions is injective. -/
theorem nonAnchorAt_injective (h : Fintype.card L.NonAnchor = d) :
    Function.Injective (L.nonAnchorAt h) := fun _ _ hk =>
  (Fintype.orderIsoFinOfCardEq L.NonAnchor h).injective (Subtype.ext hk)

open Classical in
/-- **The matrix `𝓔`** of Definition 2.34: the nonanchor rows `α_e` in order (`0` unless there are
exactly `ℓ(w)` nonanchor positions). -/
noncomputable def exponentMatrix : Matrix (Fin d) (Fin d) ℤ :=
  if h : Fintype.card L.NonAnchor = d then fun k i => L.row (L.nonAnchorAt h k) i else 0

/-- **The weight** `|det 𝓔|` of a label. -/
noncomputable def weight : ℕ := L.exponentMatrix.det.natAbs

/-- **Definition 2.34.** `L` is a label for the space `𝒮` of `z`, with `m = #AllowedPos z`: the
anchor map records a partition into `m` classes, the rows lie in `[-m, m]^ℓ(w)` and vanish at the
anchors, there are `ℓ(w)` nonanchor positions, and `𝓔` is nonsingular. -/
structure IsLabel (z : Equiv.Perm (Fin n)) (L : Label n d) : Prop where
  /-- The anchor `j(e)` is the first position of the class of `e`. -/
  anchor_le : ∀ e, L.anchor e ≤ e
  /-- The anchor of `e` is the anchor of its own class. -/
  anchor_anchor : ∀ e, L.anchor (L.anchor e) = L.anchor e
  /-- There are `m` classes. -/
  card_anchor : Fintype.card L.Anchor = Fintype.card (AllowedPos z)
  /-- There are `ℓ(w)` positions other than the anchors. -/
  card_nonAnchor : Fintype.card L.NonAnchor = d
  /-- `α_j = 0` on `J`. -/
  row_anchor : ∀ e, L.anchor e = e → L.row e = 0
  /-- `α_e ∈ [-m, m]^ℓ(w)`. -/
  row_bound : ∀ e i, |L.row e i| ≤ Fintype.card (AllowedPos z)
  /-- The exponent matrix `𝓔` is nonsingular. -/
  det_ne : L.exponentMatrix.det ≠ 0

/-- The anchor differences `ω_e - ω_{j(e)}` of the nonanchor positions in order. -/
noncomputable def anchorDiff (ω : LowerPos n → Fin b → ℚ) (h : Fintype.card L.NonAnchor = d)
    (k : Fin d) : Fin b → ℚ :=
  ω (L.nonAnchorAt h k) - ω (L.anchor (L.nonAnchorAt h k))

open Classical in
/-- **The parameter values `W`** of (2.37): the solution of `α_e W = ω_e - ω_{j(e)}` for
`e ∉ J`, namely `W = 𝓔⁻¹ (ω_e - ω_{j(e)})_e`. -/
noncomputable def values (ω : LowerPos n → Fin b → ℚ) : Fin d → Fin b → ℚ :=
  if h : Fintype.card L.NonAnchor = d then
    fun i => ∑ k, (L.exponentMatrix.map (Int.cast : ℤ → ℚ))⁻¹ i k • L.anchorDiff ω h k
  else 0

variable {L}

/-- The rational matrix of `𝓔` is invertible for a label. -/
theorem isUnit_det_exponentMatrix {z : Equiv.Perm (Fin n)} (hL : L.IsLabel z) :
    IsUnit (L.exponentMatrix.map (Int.cast : ℤ → ℚ)).det := by
  rw [isUnit_iff_ne_zero, ← Int.cast_det]
  exact_mod_cast hL.det_ne

/-- The rows of `𝓔` at the enumerated nonanchors. -/
theorem exponentMatrix_apply {z : Equiv.Perm (Fin n)} (hL : L.IsLabel z) (k i : Fin d) :
    L.exponentMatrix k i = L.row (L.nonAnchorAt hL.card_nonAnchor k) i := by
  simp only [exponentMatrix, hL.card_nonAnchor, ↓reduceDIte]

/-- **The values solve (2.37)**: `α_e W = ω_e - ω_{j(e)}` for every nonanchor position `e`. -/
theorem rowVal_values {z : Equiv.Perm (Fin n)} (hL : L.IsLabel z) (ω : LowerPos n → Fin b → ℚ)
    {e : LowerPos n} (he : L.anchor e ≠ e) :
    rowVal (L.values ω) (L.row e) = ω e - ω (L.anchor e) := by
  obtain ⟨k, rfl⟩ := L.exists_nonAnchorAt hL.card_nonAnchor he
  have hPP := Matrix.mul_nonsing_inv _ (isUnit_det_exponentMatrix hL)
  simp only [rowVal, values, hL.card_nonAnchor, ↓reduceDIte, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h1 : ∀ l, ∑ i, (L.row (L.nonAnchorAt hL.card_nonAnchor k) i : ℚ) *
      (L.exponentMatrix.map (Int.cast : ℤ → ℚ))⁻¹ i l =
      (L.exponentMatrix.map (Int.cast : ℤ → ℚ) *
        (L.exponentMatrix.map (Int.cast : ℤ → ℚ))⁻¹) k l := by
    intro l
    rw [Matrix.mul_apply]
    simp only [Matrix.map_apply, exponentMatrix_apply hL]
  simp only [h1, hPP, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, anchorDiff]

/-- **The values are the unique solution of (2.37).** -/
theorem values_unique {z : Equiv.Perm (Fin n)} (hL : L.IsLabel z) (ω : LowerPos n → Fin b → ℚ)
    {W : Fin d → Fin b → ℚ}
    (hW : ∀ e, L.anchor e ≠ e → rowVal W (L.row e) = ω e - ω (L.anchor e)) :
    W = L.values ω := by
  have hPP : (L.exponentMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *
      L.exponentMatrix.map (Int.cast : ℤ → ℚ) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det_exponentMatrix hL)
  funext i
  simp only [values, hL.card_nonAnchor, ↓reduceDIte, anchorDiff]
  have hk : ∀ k, ω (L.nonAnchorAt hL.card_nonAnchor k) -
      ω (L.anchor (L.nonAnchorAt hL.card_nonAnchor k)) =
      ∑ j, (L.exponentMatrix.map (Int.cast : ℤ → ℚ) k j) • W j := by
    intro k
    rw [← hW _ (L.anchor_nonAnchorAt_ne hL.card_nonAnchor k), rowVal]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply, exponentMatrix_apply hL]
  simp only [hk, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, hPP, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The anchor differences of the nonanchor positions are linearly independent when the `ω` are
(retaining the anchor values and subtracting each from the other values in its class is an
invertible change of basis). -/
theorem linearIndependent_anchorDiff_of (hcard : Fintype.card L.NonAnchor = d)
    (hanc : ∀ e, L.anchor (L.anchor e) = L.anchor e)
    {ω : LowerPos n → Fin b → ℚ} (hω : LinearIndependent ℚ ω) :
    LinearIndependent ℚ (L.anchorDiff ω hcard) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set c : LowerPos n → ℚ := fun p => ∑ k, g k *
    ((if L.nonAnchorAt hcard k = p then 1 else 0) -
      if L.anchor (L.nonAnchorAt hcard k) = p then 1 else 0)
  have hc : ∑ p, c p • ω p = 0 := by
    rw [← hg]
    simp only [c, Finset.sum_smul, mul_sub, sub_smul, mul_ite, mul_one, mul_zero, ite_smul,
      zero_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun p k => if L.anchor _ = p then _ else _)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, anchorDiff, smul_sub,
      Finset.sum_sub_distrib]
  have h0 := Fintype.linearIndependent_iff.1 hω c hc
  intro k
  have hk := h0 (L.nonAnchorAt hcard k)
  simp only [c] at hk
  rw [Finset.sum_eq_single k] at hk
  · have h1 : ¬ L.anchor (L.nonAnchorAt hcard k) = L.nonAnchorAt hcard k :=
      L.anchor_nonAnchorAt_ne hcard k
    simpa [h1] using hk
  · intro l _ hl
    have h1 : ¬ L.nonAnchorAt hcard l = L.nonAnchorAt hcard k := fun h =>
      hl (L.nonAnchorAt_injective hcard h)
    have h2 : ¬ L.anchor (L.nonAnchorAt hcard l) = L.nonAnchorAt hcard k := fun h =>
      L.anchor_nonAnchorAt_ne hcard k (by rw [← h, hanc])
    simp [h1, h2]
  · simp

/-- The anchor differences of a label are linearly independent when the `ω` are. -/
theorem linearIndependent_anchorDiff {z : Equiv.Perm (Fin n)} (hL : L.IsLabel z)
    {ω : LowerPos n → Fin b → ℚ} (hω : LinearIndependent ℚ ω) :
    LinearIndependent ℚ (L.anchorDiff ω hL.card_nonAnchor) :=
  L.linearIndependent_anchorDiff_of hL.card_nonAnchor hL.anchor_anchor hω

/-- **The values `W` are linearly independent** when the `ω` are: `W = 𝓔⁻¹ (ω_e - ω_{j(e)})`. -/
theorem linearIndependent_values {z : Equiv.Perm (Fin n)} (hL : L.IsLabel z)
    {ω : LowerPos n → Fin b → ℚ} (hω : LinearIndependent ℚ ω) :
    LinearIndependent ℚ (L.values ω) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set Pq := L.exponentMatrix.map (Int.cast : ℤ → ℚ)
  set g : Fin d → ℚ := fun k => ∑ i, c i * Pq⁻¹ i k
  have hg : ∑ k, g k • L.anchorDiff ω hL.card_nonAnchor k = 0 := by
    rw [← hc]
    simp only [g, values, hL.card_nonAnchor, ↓reduceDIte, Finset.sum_smul, Finset.smul_sum,
      smul_smul]
    exact Finset.sum_comm
  have hg0 := Fintype.linearIndependent_iff.1 (linearIndependent_anchorDiff hL hω) g hg
  have hcg : c = Matrix.vecMul g Pq := by
    have : Matrix.vecMul g Pq = Matrix.vecMul c (Pq⁻¹ * Pq) := by
      rw [← Matrix.vecMul_vecMul]
      rfl
    rw [this, Matrix.nonsing_inv_mul _ (isUnit_det_exponentMatrix hL), Matrix.vecMul_one]
  intro i
  rw [hcg, show g = 0 from funext hg0, Matrix.zero_vecMul]
  rfl

end Label

/-- The candidate labels: all anchor maps, and all rows with entries in `[-m, m]`. -/
def labelCandidates (n d m : ℕ) : Finset (Label n d) :=
  (Finset.univ ×ˢ Finset.Icc (fun _ _ => -(m : ℤ)) (fun _ _ => (m : ℤ))).map
    ⟨fun p => ⟨p.1, p.2⟩, fun p q h => by
      cases p; cases q; simp only [Label.mk.injEq] at h; rw [h.1, h.2]⟩

/-- A label satisfying the bounds of Definition 2.34 is a candidate. -/
theorem mem_labelCandidates {m : ℕ} {L : Label n d} (h : ∀ e i, |L.row e i| ≤ m) :
    L ∈ labelCandidates n d m := by
  refine Finset.mem_map.2 ⟨(L.anchor, L.row), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
  exact ⟨fun e i => (abs_le.1 (h e i)).1, fun e i => (abs_le.1 (h e i)).2⟩

end Counting
