module

public import SchubertCounting.Paper.CountingSkewSystemsElim
public import SchubertCounting.SkewFields.SystemsBorder

/-!
# Linear systems and their bordered matrices

A linear system is `Q y = B x` with output `C y`, where `Q = Q₀ + ∑_ℓ Q_ℓ [ℓ]` is a
square affine in the signed letters and `B`, `C` are constant (`LinSystem`; inverse letters are
allowed directly, which covers their replacement by equations `Uᵢ v = u`). Its output is
`C Q⁻¹ B`. The elimination algorithm works in the bordered matrix `[[Q, -B], [C, 0]]`
(`LinSystem.bord₀`, `LinSystem.bordℓ`), stored entry by entry in full canonical form:

1. `LinSystem.elim₁`: pivots inside `Q` only, until no nonzero remaining entry of `Q` is left;
2. `LinSystem.elim₂`: then pivots inside the output block.

* `LinSystem.elim₁_spec`: after the first phase every row and column of `Q` is pivoted and the
  remaining block is the output `C Q⁻¹ B` in canonical form.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Finset Sum

/-- A linear system `Q y = B x` with output `C y`, `Q = Q₀ + ∑_ℓ Q_ℓ [ℓ]`. -/
structure LinSystem (k ι m q p : Type*) where
  /-- The constant part of the square. -/
  Q₀ : Matrix m m k
  /-- The coefficient of each signed letter in the square. -/
  Qℓ : ι × Bool → Matrix m m k
  /-- The input map. -/
  B : Matrix m q k
  /-- The output map. -/
  C : Matrix p m k

namespace LinSystem

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι] {m q p : Type*} [Fintype m] [Fintype q] [Fintype p] [DecidableEq m]
  [DecidableEq q] [DecidableEq p] (sys : LinSystem k ι m q p) (a : ι → ℤ)

/-- The constant part of the bordered matrix `[[Q, -B], [C, 0]]`. -/
def bord₀ : Matrix (m ⊕ p) (m ⊕ q) k := fromBlocks sys.Q₀ (-sys.B) sys.C 0

/-- The coefficient of a signed letter in the bordered matrix. -/
def bordℓ (ℓ : ι × Bool) : Matrix (m ⊕ p) (m ⊕ q) k := fromBlocks (sys.Qℓ ℓ) 0 0 0

/-- The square `Q` over `k((F))` at costs `a`. -/
noncomputable def square : Matrix m m (SeriesField k ι a) := affMat a sys.Q₀ sys.Qℓ

/-- The input map over `k((F))`. -/
noncomputable def inMat : Matrix m q (SeriesField k ι a) := sys.B.map (algebraMap k _)

/-- The output map over `k((F))`. -/
noncomputable def outMat : Matrix p m (SeriesField k ι a) := sys.C.map (algebraMap k _)

omit [DecidableEq k] [DecidableEq ι] [Fintype m] [Fintype q] [Fintype p] [DecidableEq m]
  [DecidableEq q] [DecidableEq p] in
/-- The bordered matrix over `k((F))` is `[[Q, -B], [C, 0]]`. -/
theorem affMat_bord :
    affMat a sys.bord₀ sys.bordℓ = fromBlocks (sys.square a) (-sys.inMat a) (sys.outMat a) 0 := by
  ext (i | i) (j | j) <;> simp [affMat, bord₀, bordℓ, square, inMat, outMat, affSeries]

/-- Pivots of the first phase: inside `Q`. -/
def allow₁ : (m ⊕ p) × (m ⊕ q) → Bool := fun x => x.1.isLeft && x.2.isLeft

/-- Pivots of the second phase: inside the output block. -/
def allow₂ : (m ⊕ p) × (m ⊕ q) → Bool := fun x => x.1.isRight && x.2.isRight

/-- The first phase of elimination (pivots inside `Q`). -/
noncomputable def elim₁ :
    ((m ⊕ p) → (m ⊕ q) → CanonData (ι × Bool) k) × Finset ((m ⊕ p) × (m ⊕ q)) :=
  elimLoop a allow₁ (Fintype.card (m ⊕ p) + 1) (affData a sys.bord₀ sys.bordℓ) ∅

/-- The second phase of elimination (pivots inside the output block). -/
noncomputable def elim₂ :
    ((m ⊕ p) → (m ⊕ q) → CanonData (ι × Bool) k) × Finset ((m ⊕ p) × (m ⊕ q)) :=
  elimLoop a allow₂ (Fintype.card (m ⊕ p) + 1) (sys.elim₁ a).1 (sys.elim₁ a).2

/-- The entries of the output in full canonical form. -/
noncomputable def outCanon (i : p) (j : q) : CanonData (ι × Bool) k :=
  (sys.elim₁ a).1 (inr i) (inr j)

/-- The pivots of the output: independent rows and columns. -/
noncomputable def outPivots : Finset (p × q) := outPiv (sys.elim₂ a).2

variable {sys a}

/-- **First phase.** For an invertible square `Q` (with inverse `Qi`), after the pivots inside
`Q`: every row and column of `Q` is pivoted, the stored forms have dimension at most
`(1 + |𝒜|)(|S| + 2)`, and the output block holds `C Q⁻¹ B` in canonical form. -/
theorem elim₁_spec {Qi : Matrix m m (SeriesField k ι a)} (h₁ : sys.square a * Qi = 1)
    (h₂ : Qi * sys.square a = 1) :
    ∃ Xs, PivInv (affMat a sys.bord₀ sys.bordℓ) Xs (sys.elim₁ a).2 ∧
      SizeInv (sys.elim₁ a).1 (sys.elim₁ a).2 ∧ RepMat a (sys.elim₁ a).1 Xs ∧
      (∀ x ∈ (sys.elim₁ a).2, x.1.isLeft ∧ x.2.isLeft) ∧
      (∀ r, inl r ∈ pivRows (sys.elim₁ a).2) ∧ (∀ s, inl s ∈ pivCols (sys.elim₁ a).2) ∧
      blk Xs = sys.outMat a * Qi * sys.inMat a := by
  set A := affMat a sys.bord₀ sys.bordℓ
  obtain ⟨Xs, ⟨hI, hS, hL⟩, hX, hz⟩ := elimLoop_spec (a := a) allow₁
    (fun X Xs S => PivInv A Xs S ∧ SizeInv X S ∧ ∀ x ∈ S, x.1.isLeft ∧ x.2.isLeft)
    (fun _ _ _ h => h.1.card_le)
    (fun X Xs S p ⟨hI, hS, hL⟩ hX hi hj hp hs => by
      refine ⟨hI.step hi hj hs, (sizeInv_step hX hI hS hi hj hs).2, fun x hx => ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · simpa [allow₁] using hp
      · exact hL x hx)
    (Fintype.card (m ⊕ p) + 1) (affData a sys.bord₀ sys.bordℓ) A ∅
    ⟨pivInv_empty A, sizeInv_affData, by simp⟩ (repMat_affData _ _) (by simp)
  have hI' : PivInv (fromBlocks (sys.square a) (-sys.inMat a) (sys.outMat a) 0) Xs
      (sys.elim₁ a).2 := by
    rw [← affMat_bord]; exact hI
  have hrows := hI'.inl_rows hL h₁ fun r s hr hs => hz (inl r, inl s) hr hs (by simp [allow₁])
  have hcols := hI'.inl_cols hL h₂ hrows
  exact ⟨Xs, hI, hS, hX, hL, hrows, hcols, funext fun i => funext fun j =>
    hI'.schur_out hL h₁ hcols i j⟩

end LinSystem

end Counting
