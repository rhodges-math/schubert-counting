module

public import SchubertCounting.Paper.CountingFPSkewElimSpec

/-!
# One elimination step on codes

If a code represents a matrix of series with pivots (`Counting.SkewFP.StRel`) and the Hankel
ranks met in the step stay within the code width (`Counting.SkewFP.StepBound`), then one step
on codes represents the step of `Counting.SkewFP.serStep`
(`Counting.SkewFP.CanonOps.stepS_rel`), and a phase on codes represents a phase on series
(`Counting.SkewFP.CanonOps.runS_rel`).
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity Finset

variable {F : FieldCode} {G D : List Bool → ℕ} {z : List Bool}
  {ρ κ : Type*} [DecidableEq ρ] [DecidableEq κ] {Nr Nc : ℕ} {er : Fin Nr ≃ ρ}
  {ec : Fin Nc ≃ κ}

variable (F G D z) in
/-- The Hankel ranks met in one elimination step stay within the code width: those of the
pivot inverse, of the two products and of the new entry. -/
def StepBound {a : Fin (G z) → ℤ} (al : ρ × κ → Bool)
    (X : Matrix ρ κ (SeriesField (F.K z) (Fin (G z)) a))
    (S : Finset (ρ × κ)) : Prop :=
  ∀ P, Adm al X S P → ∀ i j, i ∉ pivRows (insert P S) → j ∉ pivCols (insert P S) →
    hankelRank (wco F z (G z) (X P.1 P.2)⁻¹) ≤ D z ∧
    hankelRank (wco F z (G z) (X i P.2 * (X P.1 P.2)⁻¹)) ≤ D z ∧
    hankelRank (wco F z (G z) (X i P.2 * (X P.1 P.2)⁻¹ * X P.1 j)) ≤ D z ∧
    hankelRank (wco F z (G z) (X i j - X i P.2 * (X P.1 P.2)⁻¹ * X P.1 j)) ≤ D z

/-- The pivot rows after adding a pivot. -/
theorem mem_pivRows_insert {P : ρ × κ} {S : Finset (ρ × κ)} {i : ρ} :
    i ∈ pivRows (insert P S) ↔ i = P.1 ∨ i ∈ pivRows S := by
  simp only [pivRows, Finset.image_insert, Finset.mem_insert]

/-- The pivot columns after adding a pivot. -/
theorem mem_pivCols_insert {P : ρ × κ} {S : Finset (ρ × κ)} {j : κ} :
    j ∈ pivCols (insert P S) ↔ j = P.2 ∨ j ∈ pivCols S := by
  simp only [pivCols, Finset.image_insert, Finset.mem_insert]

omit [DecidableEq ρ] [DecidableEq κ] in
/-- Two row-major indices have the same row exactly when their rows agree. -/
theorem posOf_fst_eq {u v : Fin (Nr * Nc)} :
    (posOf er ec u).1 = (posOf er ec v).1 ↔ (u : ℕ) / Nc = v / Nc := by
  simp only [posOf, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq]

omit [DecidableEq ρ] [DecidableEq κ] in
/-- Two row-major indices have the same column exactly when their columns agree. -/
theorem posOf_snd_eq {u v : Fin (Nr * Nc)} :
    (posOf er ec u).2 = (posOf er ec v).2 ↔ (u : ℕ) % Nc = v % Nc := by
  simp only [posOf, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq]

/-- Concatenations over a range agree when the blocks agree. -/
theorem flatMap_range_congr {α : Type*} {f g : ℕ → List α} {n : ℕ}
    (h : ∀ t < n, f t = g t) : (List.range n).flatMap f = (List.range n).flatMap g :=
  List.flatMap_congr fun t ht => h t (List.mem_range.1 ht)

namespace CanonOps

variable {A : (z : List Bool) → Fin (G z) → ℤ} (O : CanonOps F G D A)

/-- **The Schur complement entry on codes**, by canonical products and differences. -/
theorem schurS_spec {Yx Ya Yp Yb : CanonData (Fin (G z) × Bool) (F.K z)}
    {x a xp b : SeriesField (F.K z) (Fin (G z)) (A z)} (hx : IsCanonOf (A z) Yx x)
    (ha : IsCanonOf (A z) Ya a) (hp : IsCanonOf (A z) Yp xp) (hb : IsCanonOf (A z) Yb b)
    (dx : Yx.dim ≤ D z) (da : Ya.dim ≤ D z) (dp : Yp.dim ≤ D z) (db : Yb.dim ≤ D z)
    (hxp : xp ≠ 0) (h₁ : hankelRank (wco F z (G z) xp⁻¹) ≤ D z)
    (h₂ : hankelRank (wco F z (G z) (a * xp⁻¹)) ≤ D z)
    (h₃ : hankelRank (wco F z (G z) (a * xp⁻¹ * b)) ≤ D z)
    (h₄ : hankelRank (wco F z (G z) (x - a * xp⁻¹ * b)) ≤ D z) :
    ∃ Y, IsCanonOf (A z) Y (x - a * xp⁻¹ * b) ∧ Y.dim ≤ D z ∧
      O.subS z (canonCode F z (G z) (D z) Yx) (O.mulS z (O.mulS z
        (canonCode F z (G z) (D z) Ya) (O.invS z (canonCode F z (G z) (D z) Yp)))
          (canonCode F z (G z) (D z) Yb)) = canonCode F z (G z) (D z) Y := by
  obtain ⟨Yi, hYi, e₁⟩ := O.invS_spec z Yp xp hp hxp dp h₁
  obtain ⟨Ym, hYm, e₂⟩ := O.mulS_spec z Ya Yi a xp⁻¹ ha hYi da (hYi.dim_le_of h₁) h₂
  obtain ⟨Yn, hYn, e₃⟩ := O.mulS_spec z Ym Yb _ b hYm hb (hYm.dim_le_of h₂) db h₃
  obtain ⟨Y, hY, e₄⟩ := O.subS_spec z hx hYn dx (hYn.dim_le_of h₃) h₄
  exact ⟨Y, hY, hY.dim_le_of h₄, by rw [e₁, e₂, e₃, e₄]⟩

variable {s : List Bool} {X : Matrix ρ κ (SeriesField (F.K z) (Fin (G z)) (A z))}
  {S : Finset (ρ × κ)} {ph : Bool} {M : ℕ} {al : ρ × κ → Bool}

/-- The entries after a step at the pivot `p`. -/
theorem newEnt_rel (h : StRel F G D z er ec s X S) (p : Fin (Nr * Nc))
    (hA : Adm al X S (posOf er ec p)) (hb : StepBound F G D z al X S) (u : Fin (Nr * Nc)) :
    ∃ Y, Y.dim ≤ D z ∧ IsCanonOf (A z) Y (schurStep X S (posOf er ec p)
      (posOf er ec u).1 (posOf er ec u).2) ∧ O.newEnt Nr Nc z s p u =
        decide (posOf er ec u ∈ insert (posOf er ec p) S) :: canonCode F z (G z) (D z) Y := by
  set P := posOf er ec p
  have hu := div_lt_of_lt_mul' u.2
  have hu' := mod_lt_of_lt_mul' u.2
  have hp := div_lt_of_lt_mul' p.2
  have hp' := mod_lt_of_lt_mul' p.2
  obtain ⟨Yo, hYo, hdo, hbo⟩ := h.blk u
  unfold newEnt
  split_ifs with h1 h2
  · have e : u = p := Fin.ext h1
    subst e
    refine ⟨Yo, hdo, ?_, ?_⟩
    · rw [schurStep, ite_eq_right fun hc => hc.1 (mem_pivRows_insert.2 (Or.inl rfl))]
      exact hYo
    · rw [entCode, hbo, List.tail_cons, decide_eq_true (mem_insert_self _ _)]
  · obtain ⟨hr, hc, hrp, hcp⟩ := h2
    rw [h.rowPiv hu, decide_eq_false_iff_not] at hrp
    rw [h.colPiv hu', decide_eq_false_iff_not] at hcp
    have hi : (posOf er ec u).1 ∉ pivRows (insert P S) := by
      rw [mem_pivRows_insert, not_or, posOf_fst_eq]
      exact ⟨hr, hrp⟩
    have hj : (posOf er ec u).2 ∉ pivCols (insert P S) := by
      rw [mem_pivCols_insert, not_or, posOf_snd_eq]
      exact ⟨hc, hcp⟩
    have ia := mk_lt_mul hu hp'
    have ib := mk_lt_mul hp hu'
    obtain ⟨Ya, hYa, hda, hca⟩ := h.code ⟨_, ia⟩
    obtain ⟨Yp, hYp, hdp, hcp'⟩ := h.code p
    obtain ⟨Yb, hYb, hdb, hcb⟩ := h.code ⟨_, ib⟩
    rw [posOf_mk hu hp'] at hYa
    rw [posOf_mk hp hu'] at hYb
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hb P hA _ _ hi hj
    obtain ⟨Y, hY, hdY, hYe⟩ :=
      O.schurS_spec hYo hYa hYp hYb hdo hda hdp hdb hA.2.2.2 b₁ b₂ b₃ b₄
    refine ⟨Y, hdY, ?_, ?_⟩
    · rw [schurStep, ite_eq_left ⟨hi, hj⟩]
      exact hY
    · have hn : posOf er ec u ∉ insert P S := by
        rw [mem_insert, not_or]
        refine ⟨fun e => hr (posOf_fst_eq.1 (congrArg Prod.fst e)), fun hm => hrp ?_⟩
        exact mem_pivRows.2 ⟨_, hm, rfl⟩
      rw [decide_eq_false hn, schurS]
      have e1 : entCode F G D z s u = canonCode F z (G z) (D z) Yo := by
        rw [entCode, hbo, List.tail_cons]
      have ea : (u : ℕ) / Nc * Nc + p % Nc = ((⟨_, ia⟩ : Fin (Nr * Nc)) : ℕ) := rfl
      have eb : (p : ℕ) / Nc * Nc + u % Nc = ((⟨_, ib⟩ : Fin (Nr * Nc)) : ℕ) := rfl
      have hl : (canonCode F z (G z) (D z) Y).length = entW F G D z := length_canonCode Y hdY
      rw [e1, ea, hca, hcp', eb, hcb, hYe, fitTo_of_length hl]
  · refine ⟨Yo, hdo, ?_, ?_⟩
    · rw [schurStep, ite_eq_right]
      · exact hYo
      rintro ⟨hi, hj⟩
      rw [mem_pivRows_insert, not_or, posOf_fst_eq] at hi
      rw [mem_pivCols_insert, not_or, posOf_snd_eq] at hj
      refine h2 ⟨hi.1, hj.1, ?_, ?_⟩
      · rw [h.rowPiv hu, decide_eq_false_iff_not]
        exact hi.2
      · rw [h.colPiv hu', decide_eq_false_iff_not]
        exact hj.2
    · have hne : posOf er ec u ≠ P := fun e => h1 (congrArg Fin.val (posOf_injective e))
      rw [hbo]
      congr 1
      exact decide_eq_decide.2 (by rw [mem_insert]; tauto)

/-- **One elimination step on codes** represents the step of `serStep`. -/
theorem stepS_rel (h : StRel F G D z er ec s X S)
    (hal : ∀ u : Fin (Nr * Nc), al (posOf er ec u) = allowS ph M (u / Nc) (u % Nc))
    (hb : StepBound F G D z al X S) :
    StRel F G D z er ec (O.stepS ph Nr Nc M z s) (serStep al (posOf er ec) (X, S)).1
      (serStep al (posOf er ec) (X, S)).2 := by
  have e := h.pivS hal
  unfold stepS serStep firstAdm
  by_cases hp : pivS F G D ph Nr Nc M z s < Nr * Nc
  · have hp' : firstIdx (fun t => admB al (posOf er ec) X S t = true) (Nr * Nc) < Nr * Nc := by
      rw [← e]; exact hp
    have ha : admS F G D ph Nr Nc M z s (pivS F G D ph Nr Nc M z s) = true :=
      firstIdx_spec (p := fun t => admS F G D ph Nr Nc M z s t = true) hp
    have hA := (h.admS hal ⟨_, hp⟩).1 ha
    have hP : posOf er ec ⟨_, hp'⟩ = posOf er ec ⟨_, hp⟩ := congrArg _ (Fin.ext e.symm)
    rw [ite_eq_left hp, dite_eq_left hp', hP]
    show StRel F G D z er ec _ (schurStep X S (posOf er ec ⟨_, hp⟩))
      (insert (posOf er ec ⟨_, hp⟩) S)
    have key := O.newEnt_rel h ⟨_, hp⟩ hA hb
    choose Y hYd hYc hYe using key
    obtain ⟨Dn, hD, -, -⟩ := h
    refine ⟨fun t => if ht : t < Nr * Nc then Y ⟨t, ht⟩ else Dn t, fun t => ?_, fun u => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hYd _
      · exact hD t
    · dsimp only
      rw [dite_eq_left u.2]
      exact hYc u
    · unfold stCode
      refine flatMap_range_congr fun t ht => ?_
      dsimp only
      rw [hYe ⟨t, ht⟩, dite_eq_left ht]
      congr 1
      exact decide_eq_decide.2 ⟨fun h => ⟨ht, h⟩, fun ⟨_, h⟩ => h⟩
  · have hp' :
        ¬ firstIdx (fun t => admB al (posOf er ec) X S t = true) (Nr * Nc) < Nr * Nc := by
      rw [← e]; exact hp
    rw [ite_eq_right hp, dite_eq_right hp']
    exact h

/-- **One phase on codes** represents a phase on series, along an invariant preserved by steps
at admissible pivots under which the Hankel ranks stay within the code width. -/
theorem runS_rel
    (Inv : Matrix ρ κ (SeriesField (F.K z) (Fin (G z)) (A z)) → Finset (ρ × κ) → Prop)
    (hstep : ∀ X S P, Inv X S → Adm al X S P → Inv (schurStep X S P) (insert P S))
    (hbd : ∀ X S, Inv X S → StepBound F G D z al X S)
    (hal : ∀ u : Fin (Nr * Nc), al (posOf er ec u) = allowS ph M (u / Nc) (u % Nc)) (k : ℕ) :
    ∀ {s X S}, StRel F G D z er ec s X S → Inv X S →
      StRel F G D z er ec (loopN (fun _ => O.stepS ph Nr Nc M z) k s)
        (serRun al (posOf er ec) k (X, S)).1 (serRun al (posOf er ec) k (X, S)).2 ∧
      Inv (serRun al (posOf er ec) k (X, S)).1 (serRun al (posOf er ec) k (X, S)).2 := by
  induction k with
  | zero => exact fun h hI => ⟨h, hI⟩
  | succ k ih =>
    intro s X S h hI
    obtain ⟨h', hI'⟩ := ih h hI
    unfold serRun at h' hI' ⊢
    rw [loopN_succ, loopN_succ]
    exact ⟨O.stepS_rel h' hal (hbd _ _ hI'), serStep_inv Inv hstep hI'⟩

end CanonOps

end SkewFP

end Counting
