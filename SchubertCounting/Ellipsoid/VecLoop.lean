module

public import SchubertCounting.Ellipsoid.WordSem
public import SchubertCounting.LinearProgramming.Vectors.Loop

/-!
# Loops on stored integer vectors

A loop whose state is an integer vector of `ℓ` entries stored in words of width `W`
(`LinearProgramming.vecStr`), and whose round rebuilds the vector entry by entry, is
polynomial-time as soon as each new entry is a polynomial-time word of the context
(`Ellipsoid.vecLoop_mem_FP`). A round that reads the stored entries back (`Ellipsoid.rdW`) and
looks only at the first `ℓ` of them acts on stored vectors whose entries fit as on the vectors
themselves (`Ellipsoid.vecStep_enc`).

## Main results

* `Ellipsoid.vecLoop_mem_FP`, `Ellipsoid.vecStep_enc`, `Ellipsoid.loopN_const`.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming

/-- **Loops on stored vectors are polynomial-time.** The new entry `G z k x t` (round `k`, old
state `x`, entry `t`) must be a polynomial-time word in every polynomial-time context. -/
theorem vecLoop_mem_FP {W ℓ K : List Bool → ℕ} {G : List Bool → ℕ → List Bool → ℕ → ℤ}
    {init : List Bool → List Bool} (hW : UnaryFn W) (hℓ : UnaryFn ℓ) (hK : UnaryFn K)
    (hinit : init ∈ FP) (hlen : ∀ z, (init z).length = ℓ z * W z)
    (hG : ∀ {Z X : List Bool → List Bool} {I T : List Bool → ℕ}, Z ∈ FP → X ∈ FP →
      UnaryFn I → UnaryFn T → WordFn (fun y => W (Z y)) fun y => G (Z y) (I y) (X y) (T y)) :
    (fun z => loopN (fun k x => vecStr (W z) (G z k x) (ℓ z)) (K z) (init z)) ∈ FP := by
  have hctx : (fun q : List Bool => pairFst (pairFst q)) ∈ FP := ctx₂_mem_FP
  have hst : (fun q : List Bool => pairSnd (pairFst q)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  refine loopN_mem_FP (step := fun z k x => vecStr (W z) (G z k x) (ℓ z)) ?_ hinit hK
    (hℓ.mul hW) (fun _ _ _ _ => length_vecStr _ _ _) hlen
  refine vecStr_mem_FP (W := fun q => W (pairFst (pairFst q)))
    (ℓ := fun q => ℓ (pairFst (pairFst q)))
    (f := fun q t => G (pairFst (pairFst q)) (pairSnd q).length (pairSnd (pairFst q)) t)
    (hℓ.comp hctx) ?_
  have hZ : (fun y : List Bool => pairFst (pairFst (pairFst y))) ∈ FP := by
    have := mem_FP_comp pairFst_mem_FP hctx; exact this
  have hX : (fun y : List Bool => pairSnd (pairFst (pairFst y))) ∈ FP := by
    have := mem_FP_comp pairFst_mem_FP hst; exact this
  exact hG hZ hX (UnaryFn.idx.comp pairFst_mem_FP) UnaryFn.idx

/-- A round that reads back a stored vector whose entries fit acts on the vector itself. -/
theorem vecStep_enc {W ℓ : ℕ} {F : (ℕ → ℤ) → ℕ → ℤ}
    (hloc : ∀ v v' : ℕ → ℤ, (∀ t < ℓ, v t = v' t) → ∀ t < ℓ, F v t = F v' t) {v : ℕ → ℤ}
    (hfit : ∀ t < ℓ, Fits W (v t)) : vecStr W (F (rdW W (vecStr W v ℓ))) ℓ = vecStr W (F v) ℓ :=
  vecStr_congr fun t ht => hloc _ _ (fun t' ht' => rdW_vecStr ht' (hfit t' ht')) t ht

/-- A loop with the same round every time is an iterate. -/
theorem loopN_const {α : Type*} (f : α → α) (K : ℕ) (s : α) :
    loopN (fun _ => f) K s = f^[K] s := by
  induction K with
  | zero => rfl
  | succ K ih => rw [loopN_succ, ih, Function.iterate_succ_apply']

end Ellipsoid
