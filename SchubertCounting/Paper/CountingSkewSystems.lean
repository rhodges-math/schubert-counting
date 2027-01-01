module

public import SchubertCounting.Paper.CountingSkewSystemsBord
public import SchubertCounting.SkewFields.SystemsRank

/-!
# Linear systems

For a linear system `Q y = B x` with output `C y` (`LinSystem`: `Q = Q₀ + ∑_ℓ Q_ℓ [ℓ]` invertible
over `k((F))` at costs `a`, `B`, `C` constant), the algorithm eliminates in the bordered matrix
`[[Q, -B], [C, 0]]` with entries in full canonical form: first all pivots of `Q`
(`LinSystem.elim₁`), then pivots of the remaining output block (`LinSystem.elim₂`).

* `LinSystem.elim₂_spec`: the second phase is elimination of the output `O = C Q⁻¹ B`, and it
  ends with no nonzero remaining entry.
* `systems`: the remaining block after the first phase is the output in full
  canonical form entry by entry (`LinSystem.outCanon`); the pivots of the second phase
  (`LinSystem.outPivots`) give the rank of the output and independent rows and columns spanning
  its row and column spaces; every stored canonical form has dimension at most
  `(1 + |𝒜|)(|Q| + |C| + 2)` at the end, and at every step (by the Hankel rank of an inverse,
  `sizeInv_step`).

The algorithm makes at most `|Q| + min(|C|, |B|)` pivots, each with one inverse,
two products and one difference per remaining entry, and at
most `(|Q| + |C|)(|Q| + |B|)` zero tests per search.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Finset Sum

namespace LinSystem

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι] {m q p : Type*} [Fintype m] [Fintype q] [Fintype p] [DecidableEq m]
  [DecidableEq q] [DecidableEq p] {sys : LinSystem k ι m q p} {a : ι → ℤ}

/-- **Second phase.** After the pivots inside the output block, the block is a complete
elimination of the output `O = C Q⁻¹ B` with the pivots `outPivots`. -/
theorem elim₂_spec {Qi : Matrix m m (SeriesField k ι a)} (h₁ : sys.square a * Qi = 1)
    (h₂ : Qi * sys.square a = 1) :
    ∃ Xs, PivInv (affMat a sys.bord₀ sys.bordℓ) Xs (sys.elim₂ a).2 ∧
      SizeInv (sys.elim₂ a).1 (sys.elim₂ a).2 ∧
      PivInv (sys.outMat a * Qi * sys.inMat a) (blk Xs) (sys.outPivots a) ∧
      ∀ i j, i ∉ pivRows (sys.outPivots a) → j ∉ pivCols (sys.outPivots a) → blk Xs i j = 0 := by
  set A := affMat a sys.bord₀ sys.bordℓ
  set O := sys.outMat a * Qi * sys.inMat a
  obtain ⟨Xs₁, hI₁, hS₁, hX₁, hL₁, hrows, hcols, hblk⟩ := elim₁_spec (sys := sys) h₁ h₂
  have hsplit₁ : SplitPiv (sys.elim₁ a).2 := fun x hx => Or.inl (hL₁ x hx)
  have hout₁ : outPiv (sys.elim₁ a).2 = ∅ := by
    ext x
    simp only [outPiv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro hx
    exact absurd (hL₁ _ hx).1 (by simp)
  obtain ⟨Xs, ⟨hI, hS, hsplit, hr, hc, hO⟩, -, hz⟩ := elimLoop_spec (a := a) allow₂
    (fun X Xs S => PivInv A Xs S ∧ SizeInv X S ∧ SplitPiv S ∧ (∀ r, inl r ∈ pivRows S) ∧
      (∀ s, inl s ∈ pivCols S) ∧ PivInv O (blk Xs) (outPiv S))
    (fun _ _ _ h => h.1.card_le)
    (fun X Xs S x ⟨hI, hS, hsp, hr, hc, hO⟩ hX hi hj hp hs => by
      simp only [allow₂, Bool.and_eq_true] at hp
      obtain ⟨u, hu⟩ := Sum.isRight_iff.1 hp.1
      obtain ⟨v, hv⟩ := Sum.isRight_iff.1 hp.2
      obtain rfl : x = (inr (u, v).1, inr (u, v).2) := Prod.ext hu hv
      refine ⟨hI.step hi hj hs, (sizeInv_step hX hI hS hi hj hs).2, splitPiv_insert hsp (u, v),
        fun r => ?_, fun s => ?_, ?_⟩
      · obtain ⟨y, hy, e⟩ := mem_pivRows.1 (hr r)
        exact mem_pivRows.2 ⟨y, mem_insert_of_mem hy, e⟩
      · obtain ⟨y, hy, e⟩ := mem_pivCols.1 (hc s)
        exact mem_pivCols.2 ⟨y, mem_insert_of_mem hy, e⟩
      · rw [blk_schurStep hsp, outPiv_insert]
        exact hO.step ((mem_pivRows_outPiv hsp u).not.2 hi) ((mem_pivCols_outPiv hsp v).not.2 hj)
          hs)
    (Fintype.card (m ⊕ p) + 1) (sys.elim₁ a).1 Xs₁ (sys.elim₁ a).2
    ⟨hI₁, hS₁, hsplit₁, hrows, hcols, by rw [hout₁, hblk]; exact pivInv_empty O⟩ hX₁
    (by have := hI₁.card_le; omega)
  refine ⟨Xs, hI, hS, hO, fun i j hi hj => hz (inr i, inr j) ?_ ?_ (by simp [allow₂])⟩
  · exact (mem_pivRows_outPiv hsplit i).not.1 hi
  · exact (mem_pivCols_outPiv hsplit j).not.1 hj

end LinSystem

open LinSystem

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι] {m q p : Type*} [Fintype m] [Fintype q] [Fintype p] [DecidableEq m]
  [DecidableEq q] [DecidableEq p]

/-- **Linear systems.** Let `Q y = B x`, output `C y`, be a linear system with `Q` invertible
over `k((F))` at costs `a` (inverse `Qi`), and `O = C Q⁻¹ B` its output. The elimination algorithm
returns:
1. the full canonical form of every entry of `O` (`outCanon`);
2. pivots `P = outPivots` with `rank O = |P|`;
3. independent rows `x₁` (`x ∈ P`) of which every row of `O` is a left combination;
4. independent columns `y₂` (`y ∈ P`) of which every column of `O` is a right combination;
5. canonical forms of dimension at most `(1 + |𝒜|)(|Q| + |C| + 2)` throughout. -/
theorem systems (sys : LinSystem k ι m q p) (a : ι → ℤ) {Qi : Matrix m m (SeriesField k ι a)}
    (h₁ : sys.square a * Qi = 1) (h₂ : Qi * sys.square a = 1) :
    let O := sys.outMat a * Qi * sys.inMat a
    let P := sys.outPivots a
    (∀ i j, IsCanonOf a (sys.outCanon a i j) (O i j)) ∧
      rightRank O = P.card ∧
      (∀ i, ∃ c : p × q → SeriesField k ι a, ∀ j, O i j = ∑ x ∈ P, c x * O x.1 j) ∧
      (∀ w : p × q → SeriesField k ι a, (∀ j, ∑ x ∈ P, w x * O x.1 j = 0) → ∀ x ∈ P, w x = 0) ∧
      (∀ j, ∃ d : p × q → SeriesField k ι a, ∀ i, O i j = ∑ y ∈ P, O i y.2 * d y) ∧
      (∀ d : p × q → SeriesField k ι a, (∀ i, ∑ y ∈ P, O i y.2 * d y = 0) → ∀ y ∈ P, d y = 0) ∧
      (∀ i j, (sys.outCanon a i j).dim ≤
        (1 + Fintype.card (ι × Bool)) * (Fintype.card m + Fintype.card p + 2)) ∧
      ∀ i j, ((sys.elim₂ a).1 i j).dim ≤
        (1 + Fintype.card (ι × Bool)) * (Fintype.card m + Fintype.card p + 2) := by
  intro O P
  obtain ⟨Xs₁, hI₁, hS₁, hX₁, -, -, -, hblk⟩ := elim₁_spec (sys := sys) h₁ h₂
  obtain ⟨Xs, hI, hS, hO, hz⟩ := elim₂_spec (sys := sys) h₁ h₂
  have hcard₁ := hI₁.card_le
  have hcard := hI.card_le
  simp only [Fintype.card_sum] at hcard₁ hcard
  refine ⟨fun i j => ?_, hO.rightRank_eq hz, hO.rows_span hz, fun w hw => hO.left_ker w
    fun y _ => hw y.2, hO.cols_span hz, fun d hd => hO.ker d fun x _ => hd x.1,
    fun i j => (hS₁ (inr i) (inr j)).trans (Nat.mul_le_mul_left _ (by omega)),
    fun i j => (hS i j).trans (Nat.mul_le_mul_left _ (by omega))⟩
  have := hX₁ (inr i) (inr j)
  rwa [show Xs₁ (inr i) (inr j) = O i j from congrFun (congrFun hblk i) j] at this

end Counting
