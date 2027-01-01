module

public import SchubertCounting.Paper.CountingFPSkewElimS
public import SchubertCounting.Paper.CountingFPSkewElim

/-!
# Correctness of elimination on codes

A code `s` of a stored matrix represents a matrix `X` of series over the coded field (costs
`0`) with pivots `S` (`Counting.SkewFP.StRel`) when entry `t = (i, j)` (row-major, rows
and columns enumerated by `er`, `ec`) is the flag `(i, j) ∈ S` followed by the code of a full
canonical form of `X i j`. A step on codes then represents the step of
`Counting.SkewFP.serStep` (first admissible pivot, Schur complement), as long as the Hankel ranks
of the entries, of the pivot inverse and of the products met stay within the code width
(`Counting.SkewFP.CanonOps.stepS_rel`); so a phase on codes represents a phase on series
(`Counting.SkewFP.CanonOps.runS_rel`).
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity Finset

/-! ### Positions -/

/-- The row of a row-major index is in range. -/
theorem div_lt_of_lt_mul' {Nr Nc u : ℕ} (h : u < Nr * Nc) : u / Nc < Nr :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)

/-- The column of a row-major index is in range. -/
theorem mod_lt_of_lt_mul' {Nr Nc u : ℕ} (h : u < Nr * Nc) : u % Nc < Nc :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))

section Pos

variable {ρ κ : Type*} {Nr Nc : ℕ} (er : Fin Nr ≃ ρ) (ec : Fin Nc ≃ κ)

/-- The position of the row-major index `u`. -/
def posOf (u : Fin (Nr * Nc)) : ρ × κ :=
  (er ⟨u / Nc, div_lt_of_lt_mul' u.2⟩, ec ⟨u % Nc, mod_lt_of_lt_mul' u.2⟩)

variable {er ec}

/-- The position of the row-major index of `(r, c)`. -/
theorem posOf_mk {r c : ℕ} (hr : r < Nr) (hc : c < Nc) (h : r * Nc + c < Nr * Nc) :
    posOf er ec ⟨r * Nc + c, h⟩ = (er ⟨r, hr⟩, ec ⟨c, hc⟩) := by
  obtain ⟨h1, h2⟩ := FieldCode.div_mod_pos (a := r) hc
  simp only [posOf, Prod.mk.injEq]
  exact ⟨congrArg er (Fin.ext h1), congrArg ec (Fin.ext h2)⟩

/-- The row-major index of a position in range is in range. -/
theorem mk_lt_mul {r c : ℕ} (hr : r < Nr) (hc : c < Nc) : r * Nc + c < Nr * Nc := by
  nlinarith

/-- Every position has a row-major index. -/
theorem posOf_surjective : Function.Surjective (posOf er ec) := by
  intro x
  have hr := (er.symm x.1).2
  have hc := (ec.symm x.2).2
  refine ⟨⟨_, mk_lt_mul hr hc⟩, ?_⟩
  rw [posOf_mk hr hc]
  simp

/-- Distinct row-major indices give distinct positions. -/
theorem posOf_injective : Function.Injective (posOf er ec) := by
  intro u v h
  simp only [posOf, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at h
  exact Fin.ext (by rw [← Nat.div_add_mod u Nc, ← Nat.div_add_mod v Nc, h.1, h.2])

end Pos

section Rel

variable {F : FieldCode} {G D : List Bool → ℕ} (z : List Bool)

variable (F G D) in
/-- The code of a stored matrix, from flags and canonical forms of its entries. -/
def stCode (fl : ℕ → Bool) (Dn : ℕ → CanonData (Fin (G z) × Bool) (F.K z)) (n : ℕ) :
    List Bool :=
  (List.range n).flatMap fun t => fl t :: canonCode F z (G z) (D z) (Dn t)

variable {z}

/-- Reading entry `t` of the code of a stored matrix. -/
theorem blk_stCode {fl : ℕ → Bool} {Dn : ℕ → CanonData (Fin (G z) × Bool) (F.K z)} {n t : ℕ}
    (hD : ∀ t, (Dn t).dim ≤ D z) (ht : t < n) :
    entBlk F G D z (stCode F G D z fl Dn n) t = fl t :: canonCode F z (G z) (D z) (Dn t) :=
  blockOf_flatMap (fun i => by simp [length_canonCode _ (hD i), entW]) n t ht

/-- The length of the code of a stored matrix. -/
theorem length_stCode {fl : ℕ → Bool} {Dn : ℕ → CanonData (Fin (G z) × Bool) (F.K z)} {n : ℕ}
    (hD : ∀ t, (Dn t).dim ≤ D z) : (stCode F G D z fl Dn n).length = n * (entW F G D z + 1) :=
  length_flatMap_range_const _ _ _ fun i => by simp [length_canonCode _ (hD i), entW]

variable {ρ κ : Type*} [DecidableEq ρ] [DecidableEq κ] {Nr Nc : ℕ} {er : Fin Nr ≃ ρ}
  {ec : Fin Nc ≃ κ} {a : Fin (G z) → ℤ}

variable (F G D z er ec) in
/-- **A code represents a matrix of series with pivots**: entry `(i, j)` is the flag
`(i, j) ∈ S` and the code of a full canonical form of `X i j` of dimension at most `D z`. -/
def StRel (s : List Bool) (X : Matrix ρ κ (SeriesField (F.K z) (Fin (G z)) a))
    (S : Finset (ρ × κ)) : Prop :=
  ∃ Dn : ℕ → CanonData (Fin (G z) × Bool) (F.K z), (∀ t, (Dn t).dim ≤ D z) ∧
    (∀ u : Fin (Nr * Nc), IsCanonOf a (Dn u) (X (posOf er ec u).1 (posOf er ec u).2)) ∧
    s = stCode F G D z (fun t => decide (∃ h : t < Nr * Nc, posOf er ec ⟨t, h⟩ ∈ S)) Dn (Nr * Nc)

variable {s : List Bool} {X : Matrix ρ κ (SeriesField (F.K z) (Fin (G z)) a)}
  {S : Finset (ρ × κ)}

/-- The pivot flags of a represented matrix are its pivots. -/
theorem StRel.flag (h : StRel F G D z er ec s X S) (u : Fin (Nr * Nc)) :
    entFlag F G D z s u = decide (posOf er ec u ∈ S) := by
  obtain ⟨Dn, hD, -, rfl⟩ := h
  rw [entFlag, blk_stCode hD u.2]
  simp only [List.headD_cons]
  exact decide_eq_decide.2 ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.2, h⟩⟩

/-- A stored entry of a represented matrix: flag and code of a full canonical form. -/
theorem StRel.blk (h : StRel F G D z er ec s X S) (u : Fin (Nr * Nc)) :
    ∃ Y, IsCanonOf a Y (X (posOf er ec u).1 (posOf er ec u).2) ∧ Y.dim ≤ D z ∧
      entBlk F G D z s u = decide (posOf er ec u ∈ S) :: canonCode F z (G z) (D z) Y := by
  obtain ⟨Dn, hD, hC, rfl⟩ := h
  refine ⟨Dn u, hC u, hD u, ?_⟩
  rw [blk_stCode hD u.2]
  congr 1
  exact decide_eq_decide.2 ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.2, h⟩⟩

/-- The code of a stored entry is the code of a full canonical form of the entry. -/
theorem StRel.code (h : StRel F G D z er ec s X S) (u : Fin (Nr * Nc)) :
    ∃ Y, IsCanonOf a Y (X (posOf er ec u).1 (posOf er ec u).2) ∧ Y.dim ≤ D z ∧
      entCode F G D z s u = canonCode F z (G z) (D z) Y := by
  obtain ⟨Dn, hD, hC, rfl⟩ := h
  exact ⟨Dn u, hC u, hD u, by rw [entCode, blk_stCode hD u.2, List.tail_cons]⟩

/-- The length of the code of a represented matrix. -/
theorem StRel.length (h : StRel F G D z er ec s X S) : s.length = Nr * Nc * (entW F G D z + 1) := by
  obtain ⟨Dn, hD, -, rfl⟩ := h
  exact length_stCode hD

/-- The pivot-row test on codes is membership in the pivot rows. -/
theorem StRel.rowPiv (h : StRel F G D z er ec s X S) {r : ℕ} (hr : r < Nr) :
    rowPivS F G D Nc z s r = decide (er ⟨r, hr⟩ ∈ pivRows S) := by
  unfold rowPivS
  refine decide_eq_decide.2 ⟨fun ⟨c, hc, hf⟩ => ?_, fun hm => ?_⟩
  · rw [show r * Nc + c = ((⟨r * Nc + c, mk_lt_mul hr hc⟩ : Fin (Nr * Nc)) : ℕ) from rfl,
      h.flag, decide_eq_true_eq, posOf_mk hr hc] at hf
    exact mem_pivRows.2 ⟨_, hf, rfl⟩
  · obtain ⟨x, hx, e⟩ := mem_pivRows.1 hm
    have hc := (ec.symm x.2).2
    refine ⟨_, hc, ?_⟩
    rw [show r * Nc + (ec.symm x.2 : ℕ) = ((⟨r * Nc + (ec.symm x.2 : ℕ), mk_lt_mul hr hc⟩ :
      Fin (Nr * Nc)) : ℕ) from rfl, h.flag, decide_eq_true_eq, posOf_mk hr hc]
    simp only [Fin.eta, Equiv.apply_symm_apply]
    rw [← e]
    exact hx

/-- The pivot-column test on codes is membership in the pivot columns. -/
theorem StRel.colPiv (h : StRel F G D z er ec s X S) {c : ℕ} (hc : c < Nc) :
    colPivS F G D Nr Nc z s c = decide (ec ⟨c, hc⟩ ∈ pivCols S) := by
  unfold colPivS
  refine decide_eq_decide.2 ⟨fun ⟨r, hr, hf⟩ => ?_, fun hm => ?_⟩
  · rw [show r * Nc + c = ((⟨r * Nc + c, mk_lt_mul hr hc⟩ : Fin (Nr * Nc)) : ℕ) from rfl,
      h.flag, decide_eq_true_eq, posOf_mk hr hc] at hf
    exact mem_pivCols.2 ⟨_, hf, rfl⟩
  · obtain ⟨x, hx, e⟩ := mem_pivCols.1 hm
    have hr := (er.symm x.1).2
    refine ⟨_, hr, ?_⟩
    rw [show (er.symm x.1 : ℕ) * Nc + c = ((⟨(er.symm x.1 : ℕ) * Nc + c, mk_lt_mul hr hc⟩ :
      Fin (Nr * Nc)) : ℕ) from rfl, h.flag, decide_eq_true_eq, posOf_mk hr hc]
    simp only [Fin.eta, Equiv.apply_symm_apply]
    rw [← e]
    exact hx

/-- **Admissibility on codes** is admissibility of the represented position. -/
theorem StRel.admS (h : StRel F G D z er ec s X S) {ph : Bool} {M : ℕ} {al : ρ × κ → Bool}
    (hal : ∀ u : Fin (Nr * Nc), al (posOf er ec u) = allowS ph M (u / Nc) (u % Nc))
    (u : Fin (Nr * Nc)) :
    admS F G D ph Nr Nc M z s u = true ↔ Adm al X S (posOf er ec u) := by
  obtain ⟨Y, hY, hYd, hcode⟩ := h.code u
  have hz : canonIsZero Y = false ↔ ¬ X (posOf er ec u).1 (posOf er ec u).2 = 0 := by
    rw [← canonIsZero_iff hY, Bool.not_eq_true]
  rw [SkewFP.admS, h.rowPiv (div_lt_of_lt_mul' u.2), h.colPiv (mod_lt_of_lt_mul' u.2), hcode,
    canonZeroS_eq Y hYd, ← hal u]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hz, Adm, posOf, ne_eq]
  tauto

/-- The pivot search on codes finds the pivot of `serStep`. -/
theorem StRel.pivS (h : StRel F G D z er ec s X S) {ph : Bool} {M : ℕ} {al : ρ × κ → Bool}
    (hal : ∀ u : Fin (Nr * Nc), al (posOf er ec u) = allowS ph M (u / Nc) (u % Nc)) :
    pivS F G D ph Nr Nc M z s =
      firstIdx (fun t => admB al (posOf er ec) X S t = true) (Nr * Nc) :=
  firstIdx_congr fun t ht => (h.admS hal ⟨t, ht⟩).trans (admB_iff ⟨t, ht⟩).symm

end Rel

end SkewFP

end Counting
