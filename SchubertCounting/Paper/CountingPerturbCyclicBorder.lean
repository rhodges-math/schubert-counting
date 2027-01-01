module

public import SchubertCounting.Paper.CountingPerturbMonge
public import SchubertCounting.Paper.CountingPerturbMatchingInv

/-!
# The bordered square of the cyclic change of the three flags

To control the Taylor series, border the corner of size `n-r` by row `r` in its first `n-r`
positions and a final column zero except for a last entry one. The bottom row of the
inverse contains the required entries of `U⁻¹`. Every minor of the bordered square with a
matching has a unique least one, by expanding along the last column when present and using the
strict Monge inequalities on the remaining entries. The block matching rule thus gives integral
relative coefficients.

`borderSq T R cs` is the square of the lower target `T` on the rows `R` and columns `cs` (both
increasing), with its last column replaced by the unit column at the first row `R 0` (row `r`,
listed first so that the rows increase; listing it last only reorders the rows). Its last column
has the single nonzero entry `1`, so a matching of finite cost sends the last column to row `0`,
and the remaining cost is that of a square of `T` with the last column fixed (`costOn_border`).
Hence:
* `isUniqueLeast_border`: the bordered square, if it has a matching, has a unique least one;
* `cofUnique_border`: so has every cofactor.
These are the hypotheses of the block matching rule (`det_blockPert`, `inv_blockPert`).
-/

@[expose] public section

namespace Counting

open Finset Equiv LinearOrderedAddCommGroupWithTop

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n k : ℕ}

/-- The bordered square: rows `R`, columns `cs` of `T`, the last column replaced by the unit
column at row `0`. -/
def borderSq (T : Matrix (Fin n) (Fin n) K) (R cs : Fin (k + 1) → Fin n) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  fun x y => if y = Fin.last k then (if x = 0 then 1 else 0) else T (R x) (cs y)

/-- The last column of the bordered square has value `0` in the first row and `⊤` elsewhere. -/
theorem val_border_last (T : Matrix (Fin n) (Fin n) K) (R cs : Fin (k + 1) → Fin n)
    (x : Fin (k + 1)) : v (borderSq T R cs x (Fin.last k)) = if x = 0 then 0 else ⊤ := by
  by_cases hx : x = 0 <;> simp [borderSq, hx]

/-- Off the last column the bordered square is the square of `T`. -/
theorem costOn_border (T : Matrix (Fin n) (Fin n) K) (R cs : Fin (k + 1) → Fin n)
    {S : Finset (Fin (k + 1))} (hS : Fin.last k ∉ S) (ρ : Perm (Fin (k + 1))) :
    costOn v (borderSq T R cs) S ρ = costOn v (T.submatrix R cs) S ρ :=
  sum_congr rfl fun a ha => by
    have : a ≠ Fin.last k := fun e => hS (e ▸ ha)
    simp [borderSq, this]

/-- Expanding along the last column. -/
theorem costOn_border_insert (T : Matrix (Fin n) (Fin n) K) (R cs : Fin (k + 1) → Fin n)
    {S : Finset (Fin (k + 1))} (hS : Fin.last k ∉ S) (ρ : Perm (Fin (k + 1))) :
    costOn v (borderSq T R cs) (insert (Fin.last k) S) ρ =
      (if ρ (Fin.last k) = 0 then 0 else ⊤) + costOn v (T.submatrix R cs) S ρ := by
  rw [costOn, sum_insert hS, ← costOn, costOn_border T R cs hS, val_border_last]

/-- All of `Fin (k + 1)` is the last index inserted into the other indices. -/
theorem univ_eq_insert_last : (univ : Finset (Fin (k + 1))) =
    insert (Fin.last k) (univ.erase (Fin.last k)) := (insert_erase (mem_univ _)).symm

/-- **The bordered square has a unique least matching** (if it has one). -/
theorem isUniqueLeast_border {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {R cs : Fin (k + 1) → Fin n} (hR : StrictMono R) (hc : StrictMono cs)
    (hex : ∃ σ : Perm (Fin (k + 1)), matchCost v (borderSq T R cs) σ ≠ ⊤) :
    ∃ σ₀ : Perm (Fin (k + 1)), IsUniqueLeast v (borderSq T R cs) σ₀ := by
  classical
  have hS : Fin.last k ∉ univ.erase (Fin.last k) := notMem_erase _ _
  have hm : ∀ σ : Perm (Fin (k + 1)), matchCost v (borderSq T R cs) σ =
      (if σ (Fin.last k) = 0 then 0 else ⊤) +
        costOn v (T.submatrix R cs) (univ.erase (Fin.last k)) σ := fun σ => by
    rw [← costOn_border_insert T R cs hS, ← univ_eq_insert_last]; rfl
  obtain ⟨σf, hσf⟩ := hex
  have hf0 : σf (Fin.last k) = 0 := by
    by_contra h0; rw [hm, ite_eq_right h0, top_add] at hσf; exact hσf rfl
  have hoff : ∀ ρ : Perm (Fin (k + 1)),
      (∀ a ∉ univ.erase (Fin.last k), ρ a = σf a) ↔ ρ (Fin.last k) = 0 := fun ρ => by
    constructor
    · intro h; rw [h _ hS, hf0]
    · intro h a ha
      rw [show a = Fin.last k by simpa using ha, h, hf0]
  have hσf' : costOn v (T.submatrix R cs) (univ.erase (Fin.last k)) σf ≠ ⊤ := by
    rw [hm, ite_eq_left hf0, zero_add] at hσf; exact hσf
  obtain ⟨ρm, hmC, hmfin, hlt⟩ := exists_uniqueLeast_on hT hR hc (univ.erase (Fin.last k)) σf
    ⟨σf, fun _ _ => rfl, hσf'⟩
  have hm0 : ρm (Fin.last k) = 0 := (hoff ρm).1 hmC
  refine ⟨ρm, ?_, fun σ hne => ?_⟩
  · rw [hm, ite_eq_left hm0, zero_add]; exact hmfin
  · rw [hm, hm, ite_eq_left hm0, zero_add]
    by_cases h0 : σ (Fin.last k) = 0
    · rw [ite_eq_left h0, zero_add]; exact hlt σ ((hoff σ).2 h0) hne
    · rw [ite_eq_right h0, top_add]; exact lt_top_iff_ne_top.2 hmfin

/-- **Every cofactor of the bordered square has a unique least matching** (the hypothesis
`CofUnique` of the block matching rule). -/
theorem cofUnique_border {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {R cs : Fin (k + 1) → Fin n} (hR : StrictMono R) (hc : StrictMono cs) (i j : Fin (k + 1)) :
    CofUnique v (borderSq T R cs) i j := by
  classical
  rintro ⟨ρ₀, hρ₀, hfin⟩
  by_cases hi : i = Fin.last k
  · subst hi
    have hS : Fin.last k ∉ univ.erase (Fin.last k) := notMem_erase _ _
    have hc' : ∀ ρ : Perm (Fin (k + 1)), minorCost v (borderSq T R cs) ρ (Fin.last k) =
        costOn v (T.submatrix R cs) (univ.erase (Fin.last k)) ρ := fun ρ =>
      costOn_border T R cs hS ρ
    have hoff : ∀ ρ : Perm (Fin (k + 1)),
        (∀ a ∉ univ.erase (Fin.last k), ρ a = ρ₀ a) ↔ ρ (Fin.last k) = j := fun ρ => by
      constructor
      · intro h; rw [h _ hS, hρ₀]
      · intro h a ha
        rw [show a = Fin.last k by simpa using ha, h, hρ₀]
    rw [hc'] at hfin
    obtain ⟨ρm, hmC, hmfin, hlt⟩ := exists_uniqueLeast_on hT hR hc _ ρ₀ ⟨ρ₀, fun _ _ => rfl, hfin⟩
    refine ⟨ρm, (hoff ρm).1 hmC, by rw [hc']; exact hmfin, fun ρ hρ hne => ?_⟩
    rw [hc', hc']
    exact hlt ρ ((hoff ρ).2 hρ) hne
  · set S := (univ.erase i).erase (Fin.last k)
    have hS : Fin.last k ∉ S := notMem_erase _ _
    have hins : univ.erase i = insert (Fin.last k) S :=
      (insert_erase (mem_erase.2 ⟨Ne.symm hi, mem_univ _⟩)).symm
    have hc' : ∀ ρ : Perm (Fin (k + 1)), minorCost v (borderSq T R cs) ρ i =
        (if ρ (Fin.last k) = 0 then 0 else ⊤) + costOn v (T.submatrix R cs) S ρ := fun ρ => by
      rw [← costOn_border_insert T R cs hS, ← hins]; rfl
    have h00 : ρ₀ (Fin.last k) = 0 := by
      by_contra h0; rw [hc', ite_eq_right h0, top_add] at hfin; exact hfin rfl
    have hoff : ∀ ρ : Perm (Fin (k + 1)), (∀ a ∉ S, ρ a = ρ₀ a) ↔
        (ρ i = j ∧ ρ (Fin.last k) = 0) := fun ρ => by
      constructor
      · intro h
        exact ⟨by rw [h i (by simp [S]), hρ₀], by rw [h _ hS, h00]⟩
      · rintro ⟨h1, h2⟩ a ha
        simp only [S, mem_erase, mem_univ, and_true, not_and, not_not] at ha
        by_cases hal : a = Fin.last k
        · rw [hal, h2, h00]
        · rw [ha hal, h1, hρ₀]
    have hfin' : costOn v (T.submatrix R cs) S ρ₀ ≠ ⊤ := by
      rw [hc', ite_eq_left h00, zero_add] at hfin; exact hfin
    obtain ⟨ρm, hmC, hmfin, hlt⟩ := exists_uniqueLeast_on hT hR hc S ρ₀
      ⟨ρ₀, fun _ _ => rfl, hfin'⟩
    obtain ⟨hmi, hm0⟩ := (hoff ρm).1 hmC
    refine ⟨ρm, hmi, by rw [hc', ite_eq_left hm0, zero_add]; exact hmfin, fun ρ hρ hne => ?_⟩
    rw [hc', hc', ite_eq_left hm0, zero_add]
    by_cases h0 : ρ (Fin.last k) = 0
    · rw [ite_eq_left h0, zero_add]; exact hlt ρ ((hoff ρ).2 ⟨hρ, h0⟩) hne
    · rw [ite_eq_right h0, top_add]; exact lt_top_iff_ne_top.2 hmfin

end Counting
