module

public import SchubertCounting.Paper.CountingSkewSystems
public import SchubertCounting.LinearProgramming.Vectors.Loop
public import SchubertCounting.LinearProgramming.Vectors.Search

/-!
# Elimination over `k((F))` with pivots in a given order

The elimination on a matrix of series, with the admissible pivot chosen as the
first one in a given enumeration `pos` of positions (`Counting.SkewFP.serStep`): a position is
admissible when its row and column are not yet pivoted, it is allowed, and its entry is nonzero.
A run is `n` such steps (`Counting.SkewFP.serRun`); once no admissible pivot is left the state
does not change.

* `Counting.SkewFP.serRun_spec`: with more steps than rows, any invariant preserved by steps
  holds at the end and no admissible pivot is left.
* `Counting.SkewFP.serSys_rank` (**the rank by elimination**): for a linear system with invertible
  square, the two phases (pivots inside `Q`, then inside the output block) on the bordered matrix
  `[[Q, -B], [C, 0]]` end with as many output pivots as the rank of the output `C Q⁻¹ B`.
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields Matrix Finset Sum LinearProgramming

section Generic

variable {E : Type*} [DivisionRing E] {ρ κ : Type*} [DecidableEq ρ] [DecidableEq κ]

/-- An admissible pivot: an allowed position outside the pivot rows and columns with a nonzero
entry. -/
def Adm (allowed : ρ × κ → Bool) (X : Matrix ρ κ E) (S : Finset (ρ × κ)) (p : ρ × κ) : Prop :=
  p.1 ∉ pivRows S ∧ p.2 ∉ pivCols S ∧ allowed p = true ∧ X p.1 p.2 ≠ 0

open Classical in
/-- The test that index `t` of the enumeration `pos` is an admissible pivot. -/
noncomputable def admB (allowed : ρ × κ → Bool) {n : ℕ} (pos : Fin n → ρ × κ)
    (X : Matrix ρ κ E) (S : Finset (ρ × κ)) (t : ℕ) : Bool :=
  if h : t < n then decide (Adm allowed X S (pos ⟨t, h⟩)) else false

/-- The first admissible pivot in the enumeration `pos` of positions. -/
noncomputable def firstAdm (allowed : ρ × κ → Bool) {n : ℕ} (pos : Fin n → ρ × κ)
    (X : Matrix ρ κ E) (S : Finset (ρ × κ)) : Option (ρ × κ) :=
  if h : firstIdx (fun t => admB allowed pos X S t = true) n < n then
    some (pos ⟨_, h⟩) else none

/-- One step of elimination at the first admissible pivot of `pos`, if any. -/
noncomputable def serStep (allowed : ρ × κ → Bool) {n : ℕ} (pos : Fin n → ρ × κ)
    (st : Matrix ρ κ E × Finset (ρ × κ)) : Matrix ρ κ E × Finset (ρ × κ) :=
  match firstAdm allowed pos st.1 st.2 with
  | none => st
  | some p => (schurStep st.1 st.2 p, insert p st.2)

/-- `n` steps of elimination. -/
noncomputable def serRun (allowed : ρ × κ → Bool) {n : ℕ} (pos : Fin n → ρ × κ) (k : ℕ)
    (st : Matrix ρ κ E × Finset (ρ × κ)) : Matrix ρ κ E × Finset (ρ × κ) :=
  loopN (fun _ => serStep allowed pos) k st

variable {allowed : ρ × κ → Bool} {n : ℕ} {pos : Fin n → ρ × κ}

open Classical in
/-- The Boolean admissibility test is admissibility. -/
theorem admB_iff {X : Matrix ρ κ E} {S : Finset (ρ × κ)} (u : Fin n) :
    admB allowed pos X S u = true ↔ Adm allowed X S (pos u) := by
  rw [admB, dite_eq_left u.2, decide_eq_true_iff]

/-- The pivot found is admissible. -/
theorem firstAdm_some {X : Matrix ρ κ E} {S : Finset (ρ × κ)} {p : ρ × κ}
    (h : firstAdm allowed pos X S = some p) : Adm allowed X S p := by
  unfold firstAdm at h
  split_ifs at h with hlt
  rw [← Option.some.inj h]
  exact (admB_iff ⟨_, hlt⟩).1 (firstIdx_spec hlt)

/-- If no pivot is found, no position is admissible. -/
theorem firstAdm_none {X : Matrix ρ κ E} {S : Finset (ρ × κ)}
    (h : firstAdm allowed pos X S = none) (u : Fin n) : ¬ Adm allowed X S (pos u) := by
  unfold firstAdm at h
  split_ifs at h with hlt
  exact fun hA => hlt (firstIdx_lt_iff.2 ⟨u, u.2, (admB_iff u).2 hA⟩)

/-- A loop with a constant step, written from the front. -/
theorem loopN_const_succ {α : Type*} (T : α → α) (n : ℕ) (s : α) :
    loopN (fun _ => T) (n + 1) s = loopN (fun _ => T) n (T s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loopN_succ (fun _ => T) (n + 1), ih]; rfl

/-- A loop with a constant step at a fixed point. -/
theorem loopN_const_fix {α : Type*} (T : α → α) {s : α} (h : T s = s) (n : ℕ) :
    loopN (fun _ => T) n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loopN_succ, ih, h]

/-- An invariant preserved by steps at admissible pivots is preserved by a step. -/
theorem serStep_inv (Inv : Matrix ρ κ E → Finset (ρ × κ) → Prop)
    (hstep : ∀ X S p, Inv X S → Adm allowed X S p → Inv (schurStep X S p) (insert p S))
    {st : Matrix ρ κ E × Finset (ρ × κ)} (h : Inv st.1 st.2) :
    Inv (serStep allowed pos st).1 (serStep allowed pos st).2 := by
  unfold serStep
  cases hf : firstAdm allowed pos st.1 st.2 with
  | none => exact h
  | some p => exact hstep _ _ p h (firstAdm_some hf)

/-- An invariant preserved by steps at admissible pivots holds along a run. -/
theorem serRun_inv (Inv : Matrix ρ κ E → Finset (ρ × κ) → Prop)
    (hstep : ∀ X S p, Inv X S → Adm allowed X S p → Inv (schurStep X S p) (insert p S))
    (k : ℕ) {st : Matrix ρ κ E × Finset (ρ × κ)} (h : Inv st.1 st.2) :
    Inv (serRun allowed pos k st).1 (serRun allowed pos k st).2 :=
  loopN_induction _ (fun st => Inv st.1 st.2) st k h fun _ _ _ ht => serStep_inv Inv hstep ht

/-- **The elimination run.** Let `Inv` be preserved by steps at admissible pivots and bound the
number of pivots by `|ρ|`, and let `pos` enumerate every position. With more than `|ρ| - |S|` steps,
the run ends in a state satisfying `Inv` with no admissible pivot left. -/
theorem serRun_spec [Fintype ρ] (allowed : ρ × κ → Bool) {pos : Fin n → ρ × κ}
    (hpos : Function.Surjective pos) (Inv : Matrix ρ κ E → Finset (ρ × κ) → Prop)
    (hcard : ∀ X S, Inv X S → S.card ≤ Fintype.card ρ)
    (hstep : ∀ X S p, Inv X S → Adm allowed X S p → Inv (schurStep X S p) (insert p S)) :
    ∀ (k : ℕ) (X : Matrix ρ κ E) (S : Finset (ρ × κ)), Inv X S →
      Fintype.card ρ < S.card + k →
      Inv (serRun allowed pos k (X, S)).1 (serRun allowed pos k (X, S)).2 ∧
        ∀ p, ¬ Adm allowed (serRun allowed pos k (X, S)).1 (serRun allowed pos k (X, S)).2 p := by
  intro k
  induction k with
  | zero =>
    intro X S hI hn
    exact absurd (hcard X S hI) (by omega)
  | succ k ih =>
    intro X S hI hn
    unfold serRun
    rw [loopN_const_succ]
    cases hf : firstAdm allowed pos X S with
    | none =>
      have hfix : serStep allowed pos (X, S) = (X, S) := by
        unfold serStep; simp only [hf]
      rw [hfix, loopN_const_fix _ hfix]
      refine ⟨hI, fun p => ?_⟩
      obtain ⟨u, rfl⟩ := hpos p
      exact firstAdm_none hf u
    | some p =>
      have hp := firstAdm_some hf
      have hpS : p ∉ S := not_mem_of_not_mem_pivRows hp.1
      have hstep' : serStep allowed pos (X, S) = (schurStep X S p, insert p S) := by
        unfold serStep; simp only [hf]
      rw [hstep']
      exact ih _ _ (hstep X S p hI hp) (by rw [card_insert_of_notMem hpS]; omega)

end Generic

/-! ### The two phases for a linear system -/

section Systems

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι] {m q p : Type*} [Fintype m] [Fintype q] [Fintype p] [DecidableEq m]
  [DecidableEq q] [DecidableEq p]

/-- The bordered matrix `[[Q, -B], [C, 0]]` of a system over `k((F))` at costs `a`. -/
noncomputable def bordMat (sys : LinSystem k ι m q p) (a : ι → ℤ) :
    Matrix (m ⊕ p) (m ⊕ q) (SeriesField k ι a) :=
  affMat a sys.bord₀ sys.bordℓ

/-- The first phase: pivots inside `Q`, in the order of `pos`. -/
noncomputable def serSys₁ (sys : LinSystem k ι m q p) (a : ι → ℤ) {n : ℕ}
    (pos : Fin n → (m ⊕ p) × (m ⊕ q)) :
    Matrix (m ⊕ p) (m ⊕ q) (SeriesField k ι a) × Finset ((m ⊕ p) × (m ⊕ q)) :=
  serRun LinSystem.allow₁ pos (Fintype.card (m ⊕ p) + 1) (bordMat sys a, ∅)

/-- The second phase: pivots inside the output block, in the order of `pos`. -/
noncomputable def serSys₂ (sys : LinSystem k ι m q p) (a : ι → ℤ) {n : ℕ}
    (pos : Fin n → (m ⊕ p) × (m ⊕ q)) :
    Matrix (m ⊕ p) (m ⊕ q) (SeriesField k ι a) × Finset ((m ⊕ p) × (m ⊕ q)) :=
  serRun LinSystem.allow₂ pos (Fintype.card (m ⊕ p) + 1) (serSys₁ sys a pos)

variable {sys : LinSystem k ι m q p} {a : ι → ℤ} {n : ℕ} {pos : Fin n → (m ⊕ p) × (m ⊕ q)}

omit [DecidableEq k] [DecidableEq ι] [Fintype q] in
/-- The first phase: every row and column of `Q` is pivoted, all pivots lie in `Q`, and the
remaining block is the output `C Q⁻¹ B`. -/
theorem serSys₁_spec (hpos : Function.Surjective pos) {Qi : Matrix m m (SeriesField k ι a)}
    (h₁ : sys.square a * Qi = 1) (h₂ : Qi * sys.square a = 1) :
    PivInv (bordMat sys a) (serSys₁ sys a pos).1 (serSys₁ sys a pos).2 ∧
      (∀ x ∈ (serSys₁ sys a pos).2, x.1.isLeft ∧ x.2.isLeft) ∧
      (∀ r, inl r ∈ pivRows (serSys₁ sys a pos).2) ∧
      (∀ s, inl s ∈ pivCols (serSys₁ sys a pos).2) ∧
      blk (serSys₁ sys a pos).1 = sys.outMat a * Qi * sys.inMat a := by
  set A := bordMat sys a
  obtain ⟨⟨hI, hL⟩, hz⟩ := serRun_spec LinSystem.allow₁ hpos
    (fun X S => PivInv A X S ∧ ∀ x ∈ S, x.1.isLeft ∧ x.2.isLeft)
    (fun _ _ h => h.1.card_le)
    (fun X S x ⟨hI, hL⟩ hp => by
      refine ⟨hI.step hp.1 hp.2.1 hp.2.2.2, fun y hy => ?_⟩
      rcases mem_insert.1 hy with rfl | hy
      · simpa [LinSystem.allow₁] using hp.2.2.1
      · exact hL y hy)
    (Fintype.card (m ⊕ p) + 1) A ∅ ⟨pivInv_empty A, by simp⟩ (by simp)
  have hI' : PivInv (fromBlocks (sys.square a) (-sys.inMat a) (sys.outMat a) 0)
      (serSys₁ sys a pos).1 (serSys₁ sys a pos).2 := by
    rw [← LinSystem.affMat_bord]; exact hI
  have hrows := hI'.inl_rows hL h₁ fun r s hr hs => by
    by_contra hne
    exact hz (inl r, inl s) ⟨hr, hs, by simp [LinSystem.allow₁], hne⟩
  have hcols := hI'.inl_cols hL h₂ hrows
  exact ⟨hI, hL, hrows, hcols, funext fun i => funext fun j => hI'.schur_out hL h₁ hcols i j⟩

omit [DecidableEq k] [DecidableEq ι] in
/-- **The rank by elimination.** For a system with invertible square (inverse `Qi`), the second
phase is a complete elimination of the output `O = C Q⁻¹ B`: the pivots of the output block satisfy
the pivot invariant for `O`, every remaining output entry is zero, and `rank O` is their
number. -/
theorem serSys_rank (hpos : Function.Surjective pos) {Qi : Matrix m m (SeriesField k ι a)}
    (h₁ : sys.square a * Qi = 1) (h₂ : Qi * sys.square a = 1) :
    PivInv (sys.outMat a * Qi * sys.inMat a) (blk (serSys₂ sys a pos).1)
        (outPiv (serSys₂ sys a pos).2) ∧
      rightRank (sys.outMat a * Qi * sys.inMat a) = (outPiv (serSys₂ sys a pos).2).card := by
  set A := bordMat sys a
  set O := sys.outMat a * Qi * sys.inMat a
  obtain ⟨hI₁, hL₁, hrows, hcols, hblk⟩ := serSys₁_spec (sys := sys) hpos h₁ h₂
  have hsplit₁ : SplitPiv (serSys₁ sys a pos).2 := fun x hx => Or.inl (hL₁ x hx)
  have hout₁ : outPiv (serSys₁ sys a pos).2 = ∅ := by
    ext x
    simp only [outPiv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro hx
    exact absurd (hL₁ _ hx).1 (by simp)
  obtain ⟨⟨hI, hsplit, hr, hc, hO⟩, hz⟩ := serRun_spec LinSystem.allow₂ hpos
    (fun X S => PivInv A X S ∧ SplitPiv S ∧ (∀ r, inl r ∈ pivRows S) ∧
      (∀ s, inl s ∈ pivCols S) ∧ PivInv O (blk X) (outPiv S))
    (fun _ _ h => h.1.card_le)
    (fun X S x ⟨hI, hsp, hr, hc, hO⟩ hp => by
      obtain ⟨hi, hj, hal, hs⟩ := hp
      simp only [LinSystem.allow₂, Bool.and_eq_true] at hal
      obtain ⟨u, hu⟩ := Sum.isRight_iff.1 hal.1
      obtain ⟨v, hv⟩ := Sum.isRight_iff.1 hal.2
      obtain rfl : x = (inr (u, v).1, inr (u, v).2) := Prod.ext hu hv
      refine ⟨hI.step hi hj hs, splitPiv_insert hsp (u, v), fun r => ?_, fun s => ?_, ?_⟩
      · obtain ⟨y, hy, e⟩ := mem_pivRows.1 (hr r)
        exact mem_pivRows.2 ⟨y, mem_insert_of_mem hy, e⟩
      · obtain ⟨y, hy, e⟩ := mem_pivCols.1 (hc s)
        exact mem_pivCols.2 ⟨y, mem_insert_of_mem hy, e⟩
      · rw [blk_schurStep hsp, outPiv_insert]
        exact hO.step ((mem_pivRows_outPiv hsp u).not.2 hi)
          ((mem_pivCols_outPiv hsp v).not.2 hj) hs)
    (Fintype.card (m ⊕ p) + 1) (serSys₁ sys a pos).1 (serSys₁ sys a pos).2
    ⟨hI₁, hsplit₁, hrows, hcols, by rw [hout₁, hblk]; exact pivInv_empty O⟩
    (by have := hI₁.card_le; omega)
  have hzO : ∀ i j, i ∉ pivRows (outPiv (serSys₂ sys a pos).2) →
      j ∉ pivCols (outPiv (serSys₂ sys a pos).2) → blk (serSys₂ sys a pos).1 i j = 0 := by
    intro i j hi hj
    by_contra hne
    exact hz (inr i, inr j) ⟨(mem_pivRows_outPiv hsplit i).not.1 hi,
      (mem_pivCols_outPiv hsplit j).not.1 hj, by simp [LinSystem.allow₂], hne⟩
  exact ⟨hO, hO.rightRank_eq hzO⟩

end Systems

end SkewFP

end Counting
