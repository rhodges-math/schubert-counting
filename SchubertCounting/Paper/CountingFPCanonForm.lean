module

public import SchubertCounting.Paper.CountingFPCanonOut

/-!
# Computing the full canonical form on codes

Enumerate the canonical words by the span tests, put them in increasing order, and solve for the
coordinates of the empty-word derivative and the one-letter extensions of the canonical words.
The result gives a full canonical representation at the prescribed dimension bound.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- The code of the full canonical form of a representation of width `R`. -/
def canonS (F : FieldCode) (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) : List Bool :=
  outS F z s cmp g R D (runS F z s cmp g R D)

section Spec

variable {F : FieldCode} {z : List Bool} {g R d D : ℕ}
  {cmp : WordCmp} {r : List (Fin g × Bool) → List (Fin g × Bool) → Prop}
  [IsStrictTotalOrder (List (Fin g × Bool)) r]

/-- The full canonical form algorithm on codes, for an order compared by `cmp`. -/
theorem canonS_spec (Rp : LinRep (F.K z) (Fin g × Bool) (Fin d)) (hd : d ≤ R)
    (hcmp : ∀ u v : List (Fin g × Bool), u.length ≤ D → v.length ≤ D →
      (cmp g D (wordCode g D u) (wordCode g D v) = true ↔ r u v))
    (hrank : hankelRank Rp.eval ≤ D) (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    (hwf : WellFounded fun p q => (fun s => Rp.eval (p ++ s)) ≠ 0 ∧ r p q) :
    ∃ X : CanonData (Fin g × Bool) (F.K z),
      IsFullCanon Rp.eval r X.words X.rep.start X.rep.trans X.rep.term ∧ X.dim ≤ D ∧
        canonS F z (repCode F z g R Rp) cmp g R D = canonCode F z g D X := by
  obtain ⟨T, hrun, hnd, hT, hlen, hmem⟩ := runS_spec Rp hd hcmp hrank hR hwf
  have hord := isOrderB_ltS hnd hT hlen hcmp
  let lt := ltS cmp g D (listCode g D T)
  let f : Fin T.length → Fin T.length := fun i =>
    ⟨sIdxB lt T.length i, (sIdxB_spec hord i.isLt).1⟩
  have hget (i : Fin T.length) : sortW cmp D T i = T.get (f i) := by
    unfold sortW
    rw [List.getD_eq_getElem _ _ (f i).isLt]
    rfl
  have hf : Function.Surjective f := fun j =>
    ⟨⟨rkB lt T.length j, rkB_lt hord j.isLt⟩, Fin.ext (sIdxB_rkB hord j.isLt)⟩
  let p := sortW cmp D T
  have hrange : Set.range p = canonSet Rp.eval r := by
    change Set.range (sortW cmp D T) = _
    rw [funext hget, ← Function.comp_def, hf.range_comp, Set.range_list_get]
    exact Set.ext hmem
  obtain ⟨hfin, hcard⟩ := ncard_le_of_linearIndependent
    (linearIndependent_canonSet (K := F.K z) (f := Rp.eval) (r := r)) hrank
  have hlenp (i : Fin T.length) : (p i).length < D :=
    (length_lt_ncard_canonSet hR hfin (hrange ▸ Set.mem_range_self i)).trans_le hcard
  let P := padRep R Rp
  have he (w : List (Fin g × Bool)) : P.eval w = Rp.eval w := padRep_eval hd Rp w
  have hspan (w : List (Fin g × Bool)) :
      (fun s => P.eval (w ++ s)) ∈ Submodule.span (F.K z)
        (Set.range fun i s => P.eval (p i ++ s)) := by
    simp only [he]
    rw [show (fun i s => Rp.eval (p i ++ s)) =
      (fun q s => Rp.eval (q ++ s)) ∘ p from rfl, Set.range_comp, hrange,
      span_canonSet_eq hwf]
    exact Submodule.subset_span (Set.mem_range_self w)
  have hcoord (w s : List (Fin g × Bool)) :
      Rp.eval (w ++ s) = ∑ i : Fin T.length, coordW P p w i * Rp.eval (p i ++ s) := by
    simpa only [he] using coordW_spec P p hspan w s
  refine ⟨canonX P p, ⟨?_, hrange, ?_, ?_, fun i => he (p i)⟩, hT, ?_⟩
  · change ∀ i j : Fin T.length, i < j → r (p i) (p j)
    intro i j hij
    have hlt := lt_sIdxB hord (Fin.lt_def.1 hij) j.isLt
    have hword (i : Fin T.length) :
        wordAt g D (listCode g D T) (f i) = wordCode g D (p i) := by
      rw [wordAt_listCode T hT ((f i).isLt.trans_le hT), List.getD_eq_getElem _ _ (f i).isLt]
      exact congrArg (wordCode g D) (hget i).symm
    change cmp g D (wordAt g D (listCode g D T) (f i))
      (wordAt g D (listCode g D T) (f j)) = true at hlt
    rw [hword, hword] at hlt
    exact (hcmp _ _ (hlenp i).le (hlenp j).le).1 hlt
  · intro s
    change Rp.eval s = ∑ i : Fin T.length, coordW P p [] i * Rp.eval (p i ++ s)
    exact hcoord [] s
  · change ∀ ℓ (i : Fin T.length) s, Rp.eval (p i ++ ℓ :: s) =
      ∑ j : Fin T.length, coordW P p (p i ++ [ℓ]) j * Rp.eval (p j ++ s)
    intro ℓ i s
    simpa only [List.append_assoc, List.singleton_append] using hcoord (p i ++ [ℓ]) s
  · rw [canonS, hrun]
    exact outS_listCode Rp hd hT hord hlenp

end Spec

end CanonFP
end Counting
