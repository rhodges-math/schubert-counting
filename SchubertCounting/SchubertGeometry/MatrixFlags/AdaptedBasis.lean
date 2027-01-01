module

public import SchubertCounting.SchubertGeometry.MatrixFlags.CompleteFlags
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Bases adapted to complete flags

Choosing a vector in each successive difference gives a basis whose initial spans are the flag.

## Main results

* `SchubertGeometry.MatrixFlags.CompleteFlag.exists_adapted_basis`: every complete flag is a
  basis flag.
-/

@[expose] public section

namespace SchubertGeometry.MatrixFlags.CompleteFlag

open Set Submodule

variable {K : Type*} [DivisionRing K] {n : ℕ}

/-- A vector in a successive difference generates the next step together with the previous step. -/
theorem step_eq_span_sup (F : CompleteFlag K n) (i : Fin n) (x : Fin n → K)
    (hx : x ∈ F.step i.succ) (hx' : x ∉ F.step i.castSucc) :
    K ∙ x ⊔ F.step i.castSucc = F.step i.succ := by
  rcases (F.step_covBy i).eq_or_eq le_sup_right
    (sup_le ((span_singleton_le_iff_mem x _).mpr hx) (F.step_covBy i).le) with h | h
  · have hxspan : x ∈ K ∙ x ⊔ F.step i.castSucc :=
      show x ∈ K ∙ x ⊔ F.step i.castSucc from
        (show K ∙ x ≤ K ∙ x ⊔ F.step i.castSucc from le_sup_left) (mem_span_singleton_self x)
    exact False.elim (hx' (h ▸ hxspan))
  · exact h

/-- Vectors in successive differences span exactly the indexed flag steps. -/
theorem initial_span_eq (F : CompleteFlag K n) (w : Fin n → (Fin n → K))
    (hw : ∀ i, w i ∈ F.step i.succ ∧ w i ∉ F.step i.castSucc)
    (j : Fin (n + 1)) :
    span K (w '' {i | i.castSucc < j}) = F.step j := by
  induction j using Fin.induction with
  | zero => simp only [not_lt_zero, ofPred_false, image_empty, span_empty, F.step_zero]
  | succ i ih =>
    rw [show w '' {k | k.castSucc < i.succ} = insert (w i)
        (w '' {k | k.castSucc < i.castSucc}) by
      simp only [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff, le_iff_eq_or_lt,
        ofPred_or, ofPred_eq_eq_singleton, singleton_union, image_insert_eq]]
    rw [span_insert, ih]
    exact F.step_eq_span_sup i (w i) (hw i).1 (hw i).2

/-- Every indexed complete flag is the flag of initial spans of an ordered basis. -/
theorem exists_adapted_basis (F : CompleteFlag K n) :
    ∃ b : Module.Basis (Fin n) K (Fin n → K), ofBasis b = F := by
  classical
  choose w hw using fun i : Fin n => exists_mem_notMem_of_lt (F.step_covBy i).lt
  have hspans : ⊤ ≤ span K (range w) := by
    have hlast := F.initial_span_eq w hw (Fin.last n)
    simpa only [Fin.castSucc_lt_last, ofPred_true, image_univ, F.step_last] using hlast.ge
  let b := basisOfTopLeSpanOfCardEqFinrank w hspans (by
    simp only [Fintype.card_fin, Module.finrank_pi])
  refine ⟨b, ?_⟩
  apply ext
  intro j
  change span K (b '' {i | i.castSucc < j}) = F.step j
  rw [show (b : Fin n → (Fin n → K)) = w from
    coe_basisOfTopLeSpanOfCardEqFinrank w hspans _]
  exact F.initial_span_eq w hw j

end SchubertGeometry.MatrixFlags.CompleteFlag
