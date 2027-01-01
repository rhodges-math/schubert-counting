module

public import SchubertCounting.Paper.CountingFPSkewBound

/-!
# Codes of linear systems over `𝔻_K` and their bordered matrices

An element `C Q⁻¹ B` of `𝔻_K`, or a matrix of them, is given by a linear system
`Q = Q₀ + ∑_ℓ Q_ℓ [ℓ]`, `B`, `C` over `K` (`LinSystem`). Its code
(`Counting.SkewFP.sysCode`) lists the entries of the bordered matrix `[[Q₀, -B], [C, 0]]` and of
the matrices `[[Q_ℓ, 0], [0, 0]]`, row by row, letter by letter. From the code, the stored
matrix of full canonical forms of the entries of `A₀ + ∑_ℓ A_ℓ [ℓ]`
(`Counting.SkewFP.CanonOps.initS`) is computed entry by entry, and it represents the bordered
matrix over `𝔻_K` with no pivots (`Counting.SkewFP.CanonOps.initS_rel`).
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity Finset Matrix

section Code

variable (F : FieldCode) (z : List Bool) {g nm np nq : ℕ}

/-- Entry `(r, c)` of the bordered matrix of letter `l`: `l = 0` for `[[Q₀, -B], [C, 0]]`,
`l = l' + 1` for `[[Q_ℓ, 0], [0, 0]]` with `ℓ` the letter of index `l'`; `0` outside. -/
def bordAt (sys : LinSystem (F.K z) (Fin g) (Fin nm) (Fin nq) (Fin np)) (l r c : ℕ) : F.K z :=
  if h : r < nm + np ∧ c < nm + nq then
    if l = 0 then sys.bord₀ (finSumFinEquiv.symm ⟨r, h.1⟩) (finSumFinEquiv.symm ⟨c, h.2⟩)
    else if hl : l - 1 < 2 * g then
      sys.bordℓ (letOf (l - 1) hl) (finSumFinEquiv.symm ⟨r, h.1⟩) (finSumFinEquiv.symm ⟨c, h.2⟩)
    else 0
  else 0

/-- **The code of a linear system**: the entries of the bordered matrices of the constant part
and of the `2g` letters, each matrix row by row. -/
def sysCode (sys : LinSystem (F.K z) (Fin g) (Fin nm) (Fin nq) (Fin np)) : List Bool :=
  (List.range ((2 * g + 1) * ((nm + np) * (nm + nq)))).flatMap fun v =>
    F.enc z (bordAt F z sys (v / ((nm + np) * (nm + nq)))
      (v % ((nm + np) * (nm + nq)) / (nm + nq)) (v % ((nm + np) * (nm + nq)) % (nm + nq)))

variable {F z}

/-- Reading entry `(l, t)` of the code of a system. -/
theorem blockOf_sysCode (sys : LinSystem (F.K z) (Fin g) (Fin nm) (Fin nq) (Fin np)) {l t : ℕ}
    (hl : l < 2 * g + 1) (ht : t < (nm + np) * (nm + nq)) :
    blockOf (F.w z) (sysCode F z sys) (l * ((nm + np) * (nm + nq)) + t) =
      F.enc z (bordAt F z sys l (t / (nm + nq)) (t % (nm + nq))) := by
  unfold sysCode
  rw [blockOf_flatMap (fun _ => F.length_enc z _) _ _ (by nlinarith)]
  obtain ⟨h1, h2⟩ := FieldCode.div_mod_pos (a := l) ht
  rw [h1, h2]

/-- The finite-sum equivalence on `n₁ + x`. -/
theorem finSumFinEquiv_symm_natAdd' {n₁ n₂ x : ℕ} (hx : x < n₂) (h : n₁ + x < n₁ + n₂) :
    finSumFinEquiv.symm (⟨n₁ + x, h⟩ : Fin (n₁ + n₂)) = Sum.inr ⟨x, hx⟩ :=
  finSumFinEquiv_symm_apply_natAdd (⟨x, hx⟩ : Fin n₂)

/-- An index is in the first summand exactly when it is below `n₁`. -/
theorem isLeft_finSumFinEquiv_symm {n₁ n₂ x : ℕ} (hx : x < n₁ + n₂) :
    (finSumFinEquiv.symm (⟨x, hx⟩ : Fin (n₁ + n₂))).isLeft = decide (x < n₁) := by
  rw [finSumFinEquiv_symm_mk]
  split_ifs with h <;> simp [h]

/-- An index is in the second summand exactly when it is at least `n₁`. -/
theorem isRight_finSumFinEquiv_symm {n₁ n₂ x : ℕ} (hx : x < n₁ + n₂) :
    (finSumFinEquiv.symm (⟨x, hx⟩ : Fin (n₁ + n₂))).isRight = decide (n₁ ≤ x) := by
  rw [finSumFinEquiv_symm_mk]
  split_ifs with h
  · simp only [Sum.isRight_inl, false_eq_decide_iff, not_le]; exact h
  · simp only [Sum.isRight_inr, true_eq_decide_iff]; omega

end Code

namespace CanonOps

variable {F : FieldCode} {G D : List Bool → ℕ} {A : (z : List Bool) → Fin (G z) → ℤ}
  (O : CanonOps F G D A)

/-- **The stored bordered matrix** with no pivots: entry `t` is the full canonical form of
`A₀ + ∑_ℓ A_ℓ [ℓ]` at `t`, from the code `σ` of the system. -/
def initS (z σ : List Bool) (nm np nq : ℕ) : List Bool :=
  (List.range ((nm + np) * (nm + nq))).flatMap fun t =>
    false :: fitTo (entW F G D z) (O.affS z (blockOf (F.w z) σ t)
      fun l => blockOf (F.w z) σ ((l + 1) * ((nm + np) * (nm + nq)) + t))

/-- The stored bordered matrix has the length of a stored matrix. -/
theorem length_initS (z σ : List Bool) (nm np nq : ℕ) :
    (O.initS z σ nm np nq).length = (nm + np) * (nm + nq) * (entW F G D z + 1) :=
  length_flatMap_range_const _ _ _ fun _ => by simp

/-- A full canonical form of dimension `0`. -/
def nilCanon (A K : Type*) [Zero K] : CanonData A K := ⟨0, Fin.elim0, ⟨0, fun _ => 0, 0⟩⟩

variable {z : List Bool} {nm np nq : ℕ}

/-- **The stored bordered matrix represents `A₀ + ∑_ℓ A_ℓ [ℓ]` with no pivots.** -/
theorem initS_rel (sys : LinSystem (F.K z) (Fin (G z)) (Fin nm) (Fin nq) (Fin np))
    (hD2 : 2 ≤ D z) :
    StRel F G D z finSumFinEquiv.symm finSumFinEquiv.symm
      (O.initS z (sysCode F z sys) nm np nq) (bordMat sys (A z)) ∅ := by
  set NN := (nm + np) * (nm + nq)
  have key : ∀ u : Fin NN, ∃ Y, Y.dim ≤ D z ∧
      IsCanonOf (A z) Y (bordMat sys (A z) (posOf finSumFinEquiv.symm finSumFinEquiv.symm u).1
        (posOf finSumFinEquiv.symm finSumFinEquiv.symm u).2) ∧
      O.affS z (blockOf (F.w z) (sysCode F z sys) u)
        (fun l => blockOf (F.w z) (sysCode F z sys) ((l + 1) * NN + u)) =
        canonCode F z (G z) (D z) Y := by
    intro u
    have hr := div_lt_of_lt_mul' u.2
    have hc := mod_lt_of_lt_mul' u.2
    have e0 := blockOf_sysCode sys (l := 0) (by omega) u.2
    rw [Nat.zero_mul, Nat.zero_add] at e0
    rw [e0]
    have hb : bordAt F z sys 0 (u / (nm + nq)) (u % (nm + nq)) =
        sys.bord₀ (posOf finSumFinEquiv.symm finSumFinEquiv.symm u).1
          (posOf finSumFinEquiv.symm finSumFinEquiv.symm u).2 := by
      rw [bordAt, dite_eq_left ⟨hr, hc⟩, ite_eq_left rfl]
      rfl
    rw [hb]
    obtain ⟨Y, hY, hYe⟩ := O.affS_spec z hD2 _
      (fun ℓ => sys.bordℓ ℓ (posOf finSumFinEquiv.symm finSumFinEquiv.symm u).1
        (posOf finSumFinEquiv.symm finSumFinEquiv.symm u).2) (cs := fun l =>
          blockOf (F.w z) (sysCode F z sys) ((l + 1) * NN + u)) fun l hl => by
        rw [blockOf_sysCode sys (by omega) u.2, bordAt, dite_eq_left ⟨hr, hc⟩,
          ite_eq_right (by omega), Nat.add_sub_cancel, dite_eq_left hl]
        rfl
    refine ⟨Y, le_trans (hY.dim_le_of (N := 2) ?_) hD2, hY, hYe⟩
    rw [wordCoeff_affSeries]
    exact (LinRep.hankelRank_eval_le _).trans (by simp)
  choose Y hYd hYc hYe using key
  refine ⟨fun t => if ht : t < NN then Y ⟨t, ht⟩ else nilCanon _ _, fun t => ?_, fun u => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hYd _
    · exact Nat.zero_le _
  · dsimp only
    rw [dite_eq_left u.2]
    exact hYc u
  · unfold initS stCode
    refine flatMap_range_congr fun t ht => ?_
    dsimp only
    rw [hYe ⟨t, ht⟩, dite_eq_left ht,
      fitTo_of_length (show _ = entW F G D z from length_canonCode _ (hYd ⟨t, ht⟩))]
    congr 1
    simp

end CanonOps

end SkewFP

end Counting
