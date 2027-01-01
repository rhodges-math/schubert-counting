module

public import SchubertCounting.Paper.CountingSkewSystemsOps
public import SchubertCounting.SkewFields.HankelInverse

/-!
# Gaussian elimination on canonical forms

A matrix of series is stored entry by entry in full canonical form. One elimination step at a
nonzero pivot `p` (`elimStep`) inverts the pivot once and replaces each
remaining entry by `X i j - (X i p₂ (X p₁ p₂)⁻¹) X p₁ j`, returning every product and difference to
canonical form. `elimLoop` repeats steps at the first admissible pivot
(remaining, allowed, and nonzero by the zero test of the canonical form) until none exists.

* `rep_elimStep`: the step on canonical forms represents the Schur complement step
  `SkewFields.schurStep` on the series.
* `elimLoop_spec`: with enough steps, the loop ends with no admissible pivot left, and any
  invariant preserved by steps holds at the end.
* Sizes, for a matrix `A` affine in the signed letters (`affMat`): after the pivots `S`, every
  remaining entry has rank at most `(1 + |𝒜|)(|S| + 2)` (`hankelRank_remaining_le`) and the next
  pivot inverse at most `(1 + |𝒜|)(|S| + 1)` (`hankelRank_pivot_inv_le`), by the
  Hankel rank of an inverse. So every canonical form in the elimination has polynomial dimension,
  independently of the number of preceding steps (`sizeInv_step`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Finset

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι] {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ]

/-- One elimination step on canonical forms at the pivot `p`. -/
noncomputable def elimStep (a : ι → ℤ) (X : ρ → κ → CanonData (ι × Bool) k)
    (S : Finset (ρ × κ)) (p : ρ × κ) : ρ → κ → CanonData (ι × Bool) k :=
  fun i j => if i ∉ pivRows (insert p S) ∧ j ∉ pivCols (insert p S) then
    canonSub a (X i j) (canonMul a (canonMul a (X i p.2) (canonInv a (X p.1 p.2))) (X p.1 j))
  else X i j

/-- An admissible pivot: a remaining position, allowed, whose entry passes no zero test. -/
def isPivot (allowed : ρ × κ → Bool) (X : ρ → κ → CanonData (ι × Bool) k)
    (S : Finset (ρ × κ)) (p : ρ × κ) : Bool :=
  decide (p.1 ∉ pivRows S) && decide (p.2 ∉ pivCols S) && allowed p && !canonIsZero (X p.1 p.2)

/-- Elimination: at most `n` steps, each at the first admissible pivot. -/
noncomputable def elimLoop (a : ι → ℤ) (allowed : ρ × κ → Bool) :
    ℕ → (ρ → κ → CanonData (ι × Bool) k) → Finset (ρ × κ) →
      (ρ → κ → CanonData (ι × Bool) k) × Finset (ρ × κ)
  | 0, X, S => (X, S)
  | n + 1, X, S => match (Finset.univ : Finset (ρ × κ)).toList.find? (isPivot allowed X S) with
    | none => (X, S)
    | some p => elimLoop a allowed n (elimStep a X S p) (insert p S)

/-- The canonical forms `X` represent the matrix of series `Xs` entry by entry. -/
def RepMat (a : ι → ℤ) (X : ρ → κ → CanonData (ι × Bool) k) (Xs : Matrix ρ κ (SeriesField k ι a)) :
    Prop :=
  ∀ i j, IsCanonOf a (X i j) (Xs i j)

variable {a : ι → ℤ}

omit [Fintype ρ] [Fintype κ] in
/-- An elimination step on canonical forms represents the step on the entries. -/
theorem rep_elimStep {X : ρ → κ → CanonData (ι × Bool) k} {Xs : Matrix ρ κ (SeriesField k ι a)}
    (hX : RepMat a X Xs) (S : Finset (ρ × κ)) {p : ρ × κ} (hs : Xs p.1 p.2 ≠ 0) :
    RepMat a (elimStep a X S p) (schurStep Xs S p) := by
  intro i j
  unfold elimStep schurStep
  split_ifs
  · exact isCanonOf_sub (hX i j)
      (isCanonOf_mul (isCanonOf_mul (hX _ _) (isCanonOf_inv (hX _ _) hs)) (hX _ _))
  · exact hX i j

omit [Fintype ρ] [Fintype κ] in
/-- An allowed pivot is a nonzero remaining entry. -/
theorem isPivot_iff {X : ρ → κ → CanonData (ι × Bool) k} {Xs : Matrix ρ κ (SeriesField k ι a)}
    (hX : RepMat a X Xs) (allowed : ρ × κ → Bool) (S : Finset (ρ × κ)) (p : ρ × κ) :
    isPivot allowed X S p = true ↔
      p.1 ∉ pivRows S ∧ p.2 ∉ pivCols S ∧ allowed p = true ∧ Xs p.1 p.2 ≠ 0 := by
  rw [isPivot, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, canonIsZero_iff (hX p.1 p.2)]
  tauto

/-- **The elimination loop.** Let `Inv` be preserved by steps at admissible pivots and bound
the number of pivots by `|ρ|`. With more than `|ρ| - |S|` steps allowed, the loop ends with
canonical forms of a matrix `Xs'` satisfying `Inv`, and no admissible pivot is left: every
allowed remaining entry is zero. -/
theorem elimLoop_spec (allowed : ρ × κ → Bool)
    (Inv : (ρ → κ → CanonData (ι × Bool) k) → Matrix ρ κ (SeriesField k ι a) →
      Finset (ρ × κ) → Prop)
    (hcard : ∀ X Xs S, Inv X Xs S → S.card ≤ Fintype.card ρ)
    (hstep : ∀ X Xs S p, Inv X Xs S → RepMat a X Xs → p.1 ∉ pivRows S → p.2 ∉ pivCols S →
      allowed p = true → Xs p.1 p.2 ≠ 0 →
      Inv (elimStep a X S p) (schurStep Xs S p) (insert p S)) :
    ∀ (n : ℕ) (X : ρ → κ → CanonData (ι × Bool) k) (Xs : Matrix ρ κ (SeriesField k ι a))
      (S : Finset (ρ × κ)), Inv X Xs S → RepMat a X Xs → Fintype.card ρ < S.card + n →
      ∃ Xs', Inv (elimLoop a allowed n X S).1 Xs' (elimLoop a allowed n X S).2 ∧
        RepMat a (elimLoop a allowed n X S).1 Xs' ∧
        ∀ p : ρ × κ, p.1 ∉ pivRows (elimLoop a allowed n X S).2 →
          p.2 ∉ pivCols (elimLoop a allowed n X S).2 → allowed p = true → Xs' p.1 p.2 = 0 := by
  intro n
  induction n with
  | zero =>
    intro X Xs S hI _ hn
    exact absurd (hcard X Xs S hI) (by omega)
  | succ n ih =>
    intro X Xs S hI hX hn
    unfold elimLoop
    cases hf : (Finset.univ : Finset (ρ × κ)).toList.find? (isPivot allowed X S) with
    | none =>
      refine ⟨Xs, hI, hX, fun p h1 h2 h3 => ?_⟩
      have := List.find?_eq_none.1 hf p (Finset.mem_toList.2 (Finset.mem_univ p))
      rw [isPivot_iff hX] at this
      by_contra h4
      exact this ⟨h1, h2, h3, h4⟩
    | some p =>
      have hp := (isPivot_iff hX allowed S p).1 (List.find?_some hf)
      obtain ⟨h1, h2, h3, h4⟩ := hp
      have hpS := not_mem_of_not_mem_pivRows h1
      exact ih _ _ _ (hstep X Xs S p hI hX h1 h2 h3 h4) (rep_elimStep hX S h4)
        (by rw [card_insert_of_notMem hpS]; omega)

/-! ### Sizes for matrices affine in the signed letters -/

/-- The matrix `A₀ + ∑_ℓ A_ℓ [ℓ]` of series. -/
noncomputable def affMat (a : ι → ℤ) (A₀ : Matrix ρ κ k) (Aℓ : ι × Bool → Matrix ρ κ k) :
    Matrix ρ κ (SeriesField k ι a) :=
  fun i j => affSeries a (A₀ i j) fun ℓ => Aℓ ℓ i j

/-- The canonical forms of the entries of `A₀ + ∑_ℓ A_ℓ [ℓ]`. -/
noncomputable def affData (a : ι → ℤ) (A₀ : Matrix ρ κ k) (Aℓ : ι × Bool → Matrix ρ κ k) :
    ρ → κ → CanonData (ι × Bool) k :=
  fun i j => affCanon a (A₀ i j) fun ℓ => Aℓ ℓ i j

omit [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ] in
/-- The canonical forms of the entries of `A₀ + ∑_ℓ A_ℓ [ℓ]` represent its entries. -/
theorem repMat_affData (A₀ : Matrix ρ κ k) (Aℓ : ι × Bool → Matrix ρ κ k) :
    RepMat a (affData a A₀ Aℓ) (affMat a A₀ Aℓ) :=
  fun _ _ => isCanonOf_aff _ _

variable {A₀ : Matrix ρ κ k} {Aℓ : ι × Bool → Matrix ρ κ k}
  {Xs : Matrix ρ κ (SeriesField k ι a)} {S : Finset (ρ × κ)}

omit [DecidableEq k] [Fintype ρ] [Fintype κ] in
/-- **Size of the remaining entries.** After the pivots `S`, a remaining entry of the
elimination of `A₀ + ∑_ℓ A_ℓ [ℓ]` has rank at most `(1 + |𝒜|)(|S| + 2)`: by the pivot
formula it is an entry of the inverse of a square of size `|S| + 2` affine in the signed letters.
-/
theorem hankelRank_remaining_le (h : PivInv (affMat a A₀ Aℓ) Xs S) {i : ρ} {j : κ}
    (hi : i ∉ pivRows S) (hj : j ∉ pivCols S) :
    hankelRank ((CentralCoeffs.free k a).wordCoeff (Xs i j)) ≤
      ((1 + Fintype.card (ι × Bool)) * (S.card + 2) : ℕ) := by
  obtain ⟨Qi, h₁, h₂, he⟩ := h.bordSq_inv hi hj
  have := hankelRank_inv_le (CentralCoeffs.free k a) (Q₀ := bordSq A₀ S i j 1)
    (Qℓ := fun ℓ => bordSq (Aℓ ℓ) S i j 0)
    (fun r c => bordSq_affine (A₀ := A₀) (Aℓ := Aℓ) (fun _ _ => rfl) S i j r c) h₁ h₂
    (some none) none
  rw [he, card_bordSq_index] at this
  exact_mod_cast this

omit [DecidableEq k] [Fintype ρ] [Fintype κ] in
/-- **Size of the pivot inverse.** The inverse of an admissible pivot after the pivots `S` has
rank at most `(1 + |𝒜|)(|S| + 1)`: it is an entry of the inverse of the pivot square after the
step. -/
theorem hankelRank_pivot_inv_le (h : PivInv (affMat a A₀ Aℓ) Xs S) {p : ρ × κ}
    (hi : p.1 ∉ pivRows S) (hj : p.2 ∉ pivCols S) (hs : Xs p.1 p.2 ≠ 0) :
    hankelRank ((CentralCoeffs.free k a).wordCoeff (Xs p.1 p.2)⁻¹) ≤
      ((1 + Fintype.card (ι × Bool)) * (S.card + 1) : ℕ) := by
  obtain ⟨Qi, h₁, h₂, he⟩ := h.pivSq_inv_new hi hj hs
  have := hankelRank_inv_le (CentralCoeffs.free k a) (Q₀ := pivSq A₀ (insert p S))
    (Qℓ := fun ℓ => pivSq (Aℓ ℓ) (insert p S))
    (fun r c => pivSq_affine (A₀ := A₀) (Aℓ := Aℓ) (fun _ _ => rfl) (insert p S) r c) h₁ h₂
    ⟨p, mem_insert_self p S⟩ ⟨p, mem_insert_self p S⟩
  rw [he, Fintype.card_coe, card_insert_of_notMem (not_mem_of_not_mem_pivRows hi)] at this
  exact_mod_cast this

/-- The size invariant: every stored canonical form has dimension at most
`(1 + |𝒜|)(|S| + 2)`. -/
def SizeInv (X : ρ → κ → CanonData (ι × Bool) k) (S : Finset (ρ × κ)) : Prop :=
  ∀ i j, (X i j).dim ≤ (1 + Fintype.card (ι × Bool)) * (S.card + 2)

omit [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ] in
/-- The entries of `A₀ + ∑_ℓ A_ℓ [ℓ]` satisfy the size bound. -/
theorem sizeInv_affData : SizeInv (affData a A₀ Aℓ) (∅ : Finset (ρ × κ)) := fun _ _ =>
  (affCanon_dim_le (a := a) _ _).trans (by simp)

omit [Fintype ρ] [Fintype κ] in
/-- The size invariant is preserved by a step, and the pivot inverse has dimension at most
`(1 + |𝒜|)(|S| + 1)`. -/
theorem sizeInv_step {X : ρ → κ → CanonData (ι × Bool) k} (hX : RepMat a X Xs)
    (h : PivInv (affMat a A₀ Aℓ) Xs S) (hS : SizeInv X S) {p : ρ × κ}
    (hi : p.1 ∉ pivRows S) (hj : p.2 ∉ pivCols S) (hs : Xs p.1 p.2 ≠ 0) :
    (canonInv a (X p.1 p.2)).dim ≤ (1 + Fintype.card (ι × Bool)) * (S.card + 1) ∧
      SizeInv (elimStep a X S p) (insert p S) := by
  have hpS := not_mem_of_not_mem_pivRows hi
  refine ⟨(isCanonOf_inv (hX _ _) hs).dim_le_of (hankelRank_pivot_inv_le h hi hj hs),
    fun i j => ?_⟩
  rw [card_insert_of_notMem hpS]
  have h' := h.step hi hj hs
  by_cases hr : i ∉ pivRows (insert p S) ∧ j ∉ pivCols (insert p S)
  · have e := rep_elimStep hX S hs i j
    refine e.dim_le_of ?_
    have := hankelRank_remaining_le h' hr.1 hr.2
    rwa [card_insert_of_notMem hpS] at this
  · have : elimStep a X S p i j = X i j := by
      unfold elimStep; exact ite_eq_right_iff.2 fun h => absurd h hr
    rw [this]
    exact (hS i j).trans (Nat.mul_le_mul_left _ (by omega))

end Counting
