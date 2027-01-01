module

public import SchubertCounting.Paper.CountingCoeffPathObservable

/-!
# Invariant pairs invisible to the output

A source and target of the same dimension that are compatible with the coefficients
are carried to one another by a full tensor evaluation. If the output kills the source,
every path row kills that target.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix MulOpposite Module

variable {E F ι : Type*} [DivisionRing E] {n : ℕ}

private theorem reverseJoins_involutive (es : List (F × ι × ι)) :
    reverseJoins (reverseJoins es) = es := by
  simp [reverseJoins, List.map_map, Function.comp_def]

/-- If the common kernel of the path rows vanishes, their left span is the entire dual. -/
theorem pathRows_eq_top_of_outputKernel_eq_bot (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (u : Fin n → E)
    (hK : pathOutputKernel C A u = ⊥) : pathRows C A u = ⊤ := by
  let W := pathRows C A u
  let d := finrank (Eᵐᵒᵖ)ᵐᵒᵖ W
  let b := Module.finBasis (Eᵐᵒᵖ)ᵐᵒᵖ W
  let R : Matrix (Fin d) (Fin n) E := Matrix.of fun i j => ((b i : W) : Fin n → Eᵐᵒᵖ) j |>.unop
  have hR : rightKer R ≤ pathOutputKernel C A u := by
    intro x hx
    let L := (mulVecRight (replicateRow Unit (fun i => op (x i)))).comp W.subtype
    have hL : L = 0 := by
      refine b.ext fun j => ?_
      funext a
      cases a
      have he := congrArg op (congrFun (mem_rightKer.mp hx) j)
      simpa [L, R, mulVecRight_apply, Matrix.mulVec, dotProduct, Finset.op_sum, MulOpposite.op_mul]
        using he
    refine (mem_pathOutputKernel C A u x).mpr fun a es b' => ?_
    let t : W := ⟨fun j => op ((u ᵥ* affinePath C A a es b') j), pathRow_mem C A u a b' es⟩
    have ht := congrFun (LinearMap.congr_fun hL t) ()
    apply op_injective
    simpa [L, t, mulVecRight_apply, Matrix.mulVec, affinePathValue, dotProduct, Finset.op_sum,
      MulOpposite.op_mul] using ht
  have hk : rightKer R = ⊥ := le_antisymm (hR.trans (le_of_eq hK)) bot_le
  have hRD := rightRank_add_rightNullity R
  rw [rightNullity, hk, finrank_bot, add_zero, Fintype.card_fin] at hRD
  have hr : rightRank R ≤ d :=
    (Submodule.finrank_mono (show LinearMap.range (mulVecRight R) ≤ ⊤ from le_top)).trans
      (by rw [finrank_top, finrank_columns, Fintype.card_fin])
  refine Submodule.eq_of_le_of_finrank_eq le_top ?_
  rw [finrank_top, finrank_columns, Fintype.card_fin]
  have hw : d ≤ n := by
    simpa only [d, finrank_top, finrank_columns, Fintype.card_fin] using
      Submodule.finrank_mono (show W ≤ ⊤ from le_top)
  change d = n
  omega

variable {K : Type*} [Field K] [Algebra K E] [Fintype F] [Fintype ι] [DecidableEq ι]

end Counting
