module

public import SchubertCounting.Paper.CountingRankGenMain

/-!
# The pair iteration on generator lists (computing the least maximizing pair)

The lattices of the pair iteration `R_0 = Σ𝒪^s`, `V_l = ∑_{i,j} K_{ij} R_l`,
`R_{l+1} = R_0 + ∑_f A_f V_l` are computed on finite lists of generating columns. A reduction `red`
replaces a list by one with the same right `𝒪`-span (for instance a lattice basis, so at most `s`
columns, chosen independent on reduction):
`R_0 = red(cols Σ)`, `V_l = red(K_{ij} R_l)`, `R_{l+1} = red(cols Σ ++ A_f V_l)`.

* `rSpan_family`: the span of the images of a set under additive right-linear maps depends only on
  the span of the set;
* `rList`, `vList`: the generator lists;
* `rSpan_rList`, `rSpan_vList`: they span `R_l` and `V_l` of the pair iteration.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Generic

variable {D : Type} [DivisionRing D] {m n ι : Type*}

/-- **Images of spans.** For additive right `𝒪`-linear maps `φ_i`, the span of `{φ_i w : w ∈ S}`
depends only on the span of `S`. -/
theorem rSpan_family (φ : ι → (m → Laur D) → (n → Laur D))
    (hadd : ∀ i x y, φ i (x + y) = φ i x + φ i y) (hmul : ∀ i x o, φ i (rMul x o) = rMul (φ i x) o)
    {S T : Set (m → Laur D)} (h : rSpan S = rSpan T) :
    rSpan {z | ∃ i w, w ∈ S ∧ z = φ i w} = rSpan {z | ∃ i w, w ∈ T ∧ z = φ i w} := by
  have key : ∀ S : Set (m → Laur D),
      rSpan {z | ∃ i w, w ∈ rSpan S ∧ z = φ i w} = rSpan {z | ∃ i w, w ∈ S ∧ z = φ i w} := by
    intro S
    refine (rSpan_min (isRClosed_rSpan _) ?_).antisymm
      (rSpan_mono fun _ ⟨i, w, hw, he⟩ => ⟨i, w, subset_rSpan S hw, he⟩)
    have h0 : ∀ i, φ i 0 = 0 := fun i => by
      have := hadd i 0 0
      rw [add_zero] at this
      calc φ i 0 = φ i 0 + φ i 0 - φ i 0 := by rw [add_sub_cancel_right]
        _ = φ i 0 - φ i 0 := by rw [← this]
        _ = 0 := sub_self _
    have hcl : IsRClosed {w | ∀ i, φ i w ∈ rSpan {z | ∃ i w, w ∈ S ∧ z = φ i w}} :=
      ⟨fun i => (h0 i).symm ▸ (isRClosed_rSpan _).1,
        fun x hx y hy i => (hadd i x y).symm ▸ (isRClosed_rSpan _).2.1 _ (hx i) _ (hy i),
        fun x hx o ho i => (hmul i x o).symm ▸ (isRClosed_rSpan _).2.2 _ (hx i) o ho⟩
    rintro _ ⟨i, w, hw, rfl⟩
    exact rSpan_min hcl (fun w hw i => subset_rSpan _ ⟨i, w, hw, rfl⟩) hw i
  rw [← key S, h, key T]

/-- Spans of unions depend only on the spans of the parts. -/
theorem rSpan_union_congr {S S' T T' : Set (n → Laur D)} (hS : rSpan S = rSpan S')
    (hT : rSpan T = rSpan T') : rSpan (S ∪ T) = rSpan (S' ∪ T') := by
  rw [← rSpan_union_rSpan, hS, hT, rSpan_union_rSpan]

end Generic

namespace OptData

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)
  {K : Type} [Field K] [Algebra k K] {h : ℕ}

/-- The variable generators `K_{ij} w` for `w` in a list (step `V_l` of the pair iteration). -/
noncomputable def vList (red : List (Fin s → Laur (SkewD K r)) → List (Fin s → Laur (SkewD K r)))
    (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r)))
    (L : List (Fin s → Laur (SkewD K r))) : List (Fin s → Laur (SkewD K r)) :=
  red ((List.finRange h).flatMap fun i =>
    (List.finRange h).flatMap fun j => L.map (invSlice Hi i j))

/-- The row generators of the pair iteration: the columns of `Σ`, then `A_f v` for the variable
generators. -/
noncomputable def rList (red : List (Fin s → Laur (SkewD K r)) → List (Fin s → Laur (SkewD K r)))
    (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) :
    ℕ → List (Fin s → Laur (SkewD K r))
  | 0 => red ((List.finRange s).map fun q p => (P.sigmaMat.map (extendL K r)) p q)
  | l + 1 => red ((List.finRange s).map (fun q p => (P.sigmaMat.map (extendL K r)) p q) ++
      (Finset.univ.toList : List F).flatMap fun f =>
        (vList red Hi (rList red Hi l)).map (P.rawMat K f *ᵥ ·))

variable {red : List (Fin s → Laur (SkewD K r)) → List (Fin s → Laur (SkewD K r))}
  (hred : ∀ L, rSpan {x | x ∈ red L} = rSpan {x | x ∈ L})
  (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r)))
include hred

omit [Fintype F] in
/-- The variable generators span the image under the `K_{ij}`. -/
theorem rSpan_vList {L : List (Fin s → Laur (SkewD K r))} {T : Set (Fin s → Laur (SkewD K r))}
    (hL : rSpan {x | x ∈ L} = T) (hT : IsRClosed T) :
    rSpan {x | x ∈ vList red Hi L} = rSpan {z | ∃ i j w, w ∈ T ∧ z = invSlice Hi i j w} := by
  have e1 : {x | x ∈ (List.finRange h).flatMap fun i => (List.finRange h).flatMap fun j =>
      L.map (invSlice Hi i j)} = {z | ∃ ij : Fin h × Fin h, ∃ w, w ∈ {x | x ∈ L} ∧
        z = invSlice Hi ij.1 ij.2 w} := by
    ext z
    simp only [Set.mem_ofPred_eq, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      Prod.exists]
    constructor
    · rintro ⟨i, j, w, hw, rfl⟩; exact ⟨i, j, w, hw, rfl⟩
    · rintro ⟨i, j, w, hw, rfl⟩; exact ⟨i, j, w, hw, rfl⟩
  have e2 : {z | ∃ i j w, w ∈ T ∧ z = invSlice Hi i j w} =
      {z | ∃ ij : Fin h × Fin h, ∃ w, w ∈ T ∧ z = invSlice Hi ij.1 ij.2 w} := by
    ext z
    simp only [Set.mem_ofPred_eq, Prod.exists]
  rw [vList, hred, e1, e2]
  refine rSpan_family (fun ij : Fin h × Fin h => invSlice Hi ij.1 ij.2)
    (fun ij x y => genSlice_add Hi ij.1 ij.2 x y) (fun ij x o => genSlice_rMul Hi ij.1 ij.2 x o) ?_
  rw [hL, rSpan_eq_self hT]

omit [Fintype F] hred in
private theorem rSpan_sigma :
    rSpan {x | x ∈ (List.finRange s).map fun q p => (P.sigmaMat.map (extendL K r)) p q} =
      latOf (P.sigmaMat.map (extendL K r)) := by
  rw [latOf_eq_rSpan]
  congr 1
  ext x
  simp [colSet]

/-- **Correctness of the iteration.** The lists span `R_l` and `V_l` of the pair iteration. -/
theorem rSpan_rList (l : ℕ) :
    rSpan {x | x ∈ P.rList red Hi l} = P.pairR Hi l ∧
      rSpan {x | x ∈ vList red Hi (P.rList red Hi l)} = P.pairV Hi l := by
  have hV : ∀ l, rSpan {x | x ∈ P.rList red Hi l} = P.pairR Hi l →
      rSpan {x | x ∈ vList red Hi (P.rList red Hi l)} = P.pairV Hi l := fun l hl =>
    (rSpan_vList hred Hi hl (P.isRClosed_pairR Hi l)).trans rfl
  induction l with
  | zero =>
    have h0 : rSpan {x | x ∈ P.rList red Hi 0} = P.pairR Hi 0 := by
      rw [rList, hred, P.rSpan_sigma]
      rfl
    exact ⟨h0, hV 0 h0⟩
  | succ l ih =>
    have h1 : rSpan {x | x ∈ P.rList red Hi (l + 1)} = P.pairR Hi (l + 1) := by
      rw [rList, hred, pairR_succ]
      have eU : {x | x ∈ (List.finRange s).map (fun q p => (P.sigmaMat.map (extendL K r)) p q) ++
          (Finset.univ.toList : List F).flatMap fun f =>
            (vList red Hi (P.rList red Hi l)).map (P.rawMat K f *ᵥ ·)} =
          {x | x ∈ (List.finRange s).map fun q p => (P.sigmaMat.map (extendL K r)) p q} ∪
            {z | ∃ f w, w ∈ {x | x ∈ vList red Hi (P.rList red Hi l)} ∧
              z = P.rawMat K f *ᵥ w} := by
        ext z
        simp only [Set.mem_ofPred_eq, List.mem_append, Set.mem_union, List.mem_flatMap,
          Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map]
        constructor
        · rintro (hz | ⟨f, w, hw, rfl⟩)
          exacts [Or.inl hz, Or.inr ⟨f, w, hw, rfl⟩]
        · rintro (hz | ⟨f, w, hw, rfl⟩)
          exacts [Or.inl hz, Or.inr ⟨f, w, hw, rfl⟩]
      rw [eU]
      refine rSpan_union_congr ((P.rSpan_sigma).trans
        (rSpan_eq_self (isRClosed_latOf _)).symm) ?_
      refine rSpan_family (fun f => (P.rawMat K f *ᵥ ·)) (fun f x y => mulVec_add _ x y)
        (fun f x o => mulVec_rMul _ x o) ?_
      rw [ih.2]
      exact (rSpan_eq_self (isRClosed_rSpan _)).symm
    exact ⟨h1, hV (l + 1) h1⟩

end OptData

end Counting
