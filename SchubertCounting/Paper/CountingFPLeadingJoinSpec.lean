module

public import SchubertCounting.Paper.CountingFPLeadingJoinCode
public import SchubertCounting.Paper.CountingFPNormRankBord

/-! # Correctness of the coded join

In the new state order the states of the first system come before the connecting unknowns,
followed by the states of the second system.
-/

@[expose] public section

namespace Counting.LeadingCode

open LinearProgramming FPLinearAlgebra SkewFields SkewFP FPNormRank Matrix

/-- The state numbering of the joined system. -/
def joinEquiv (m h n : ℕ) : Fin (m + (h + n)) ≃ Fin m ⊕ (Fin h ⊕ Fin n) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

/-- The joined system with consecutive state indices. -/
def joinFin {K : Type} [Field K] {g m h n p q : ℕ}
    (S : LinSystem K (Fin g) (Fin m) (Fin h) (Fin p))
    (T : LinSystem K (Fin g) (Fin n) (Fin q) (Fin h)) :
    LinSystem K (Fin g) (Fin (m + (h + n))) (Fin q) (Fin p) :=
  reixSys (joinSys S T) (joinEquiv m h n) (Equiv.refl _) (Equiv.refl _)

private def joinBorderEquiv (m h n p : ℕ) :
    ((Fin m ⊕ (Fin h ⊕ Fin n)) ⊕ Fin p) ≃ Fin (m + (h + n) + p) :=
  (Equiv.sumCongr (joinEquiv m h n).symm (Equiv.refl _)).trans finSumFinEquiv

private def idx {m h n p : ℕ} (i : (Fin m ⊕ (Fin h ⊕ Fin n)) ⊕ Fin p) : ℕ :=
  match i with
  | .inl (.inl i) => i
  | .inl (.inr (.inl i)) => m + i
  | .inl (.inr (.inr i)) => m + h + i
  | .inr i => m + (h + n) + i

private theorem joinBorderEquiv_val {m h n p : ℕ} (i : (Fin m ⊕ (Fin h ⊕ Fin n)) ⊕ Fin p) :
    (joinBorderEquiv m h n p i : ℕ) = idx i := by
  rcases i with (i | i | i) | i <;>
    simp [joinBorderEquiv, joinEquiv, idx, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Nat.add_assoc]

private theorem readBordAt_sum {F : FieldCode} {z : List Bool} {g m p q : ℕ}
    (S : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p))
    {l : ℕ} (hl : l < 2 * g + 1) (i : Fin m ⊕ Fin p) (j : Fin m ⊕ Fin q) :
    sysReadS F z (sysCode F z S) m p q l (finSumFinEquiv i) (finSumFinEquiv j) =
      F.enc z (bordL S l i j) := by
  rw [sysReadS_code S hl (finSumFinEquiv i).isLt (finSumFinEquiv j).isLt,
    bordAt_eq_bordL, dite_eq_left ⟨(finSumFinEquiv i).isLt, (finSumFinEquiv j).isLt⟩]
  simp

section Entries

variable {F : FieldCode} {z : List Bool} {g m h n p q l : ℕ}
  (S : LinSystem (F.K z) (Fin g) (Fin m) (Fin h) (Fin p))
  (T : LinSystem (F.K z) (Fin g) (Fin n) (Fin q) (Fin h)) (hl : l < 2 * g + 1)

include hl in
private theorem readS_ll (i : Fin m) (j : Fin m) :
    sysReadS F z (sysCode F z S) m p h l i j = F.enc z (bordL S l (.inl i) (.inl j)) := by
  simpa only [finSumFinEquiv_apply_left, Fin.val_castAdd] using
    readBordAt_sum S hl (.inl i) (.inl j)

include hl in
private theorem readS_lr (i : Fin m) (j : Fin h) :
    sysReadS F z (sysCode F z S) m p h l i (m + j) = F.enc z (bordL S l (.inl i) (.inr j)) := by
  simpa only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
    Fin.val_natAdd] using readBordAt_sum S hl (.inl i) (.inr j)

include hl in
private theorem readS_rl (i : Fin p) (j : Fin m) :
    sysReadS F z (sysCode F z S) m p h l (m + i) j = F.enc z (bordL S l (.inr i) (.inl j)) := by
  simpa only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
    Fin.val_natAdd] using readBordAt_sum S hl (.inr i) (.inl j)

include hl in
private theorem readT_ll (i : Fin n) (j : Fin n) :
    sysReadS F z (sysCode F z T) n h q l i j = F.enc z (bordL T l (.inl i) (.inl j)) := by
  simpa only [finSumFinEquiv_apply_left, Fin.val_castAdd] using
    readBordAt_sum T hl (.inl i) (.inl j)

include hl in
private theorem readT_lr (i : Fin n) (j : Fin q) :
    sysReadS F z (sysCode F z T) n h q l i (n + j) = F.enc z (bordL T l (.inl i) (.inr j)) := by
  simpa only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
    Fin.val_natAdd] using readBordAt_sum T hl (.inl i) (.inr j)

private theorem readT_rl (i : Fin h) (j : Fin n) :
    sysReadS F z (sysCode F z T) n h q 0 (n + i) j = F.enc z (T.C i j) := by
  simpa only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
    Fin.val_natAdd, bordL, ite_eq_left rfl, LinSystem.bord₀, fromBlocks_apply₂₁] using
    readBordAt_sum T (l := 0) (by omega) (.inr i) (.inl j)

include hl in
private theorem joinEntS_eq_raw (i : (Fin m ⊕ (Fin h ⊕ Fin n)) ⊕ Fin p)
    (j : (Fin m ⊕ (Fin h ⊕ Fin n)) ⊕ Fin q) :
    joinEntS F z (sysCode F z S) (sysCode F z T) m h n p q l (idx i) (idx j) =
      F.enc z (bordL (joinSys S T) l i j) := by
  have hSub₁ (k : ℕ) : m + (h + k) - (m + h) = k := by omega
  have hSub₂ (k : ℕ) : m + (h + (n + k)) - (m + (h + n)) = k := by omega
  rcases i with (i | i | i) | i <;> rcases j with (j | j | j) | j <;>
    have hi := i.isLt <;> have hj := j.isLt <;>
    by_cases hl0 : l = 0
  all_goals
    first | subst l | have hletter : l - 1 < 2 * g := by omega
    simp (disch := omega) [joinEntS, idx, *, ite_eq_left, ite_eq_right,
      readS_ll S hl, readS_lr S hl, readS_rl S hl, readT_ll T hl, readT_lr T hl, readT_rl T,
      bordL, joinSys, LinSystem.bord₀, LinSystem.bordℓ, Matrix.one_apply, F.zero_eq, F.one_eq,
      F.negC_enc, Fin.ext_iff, Nat.add_assoc]
  split_ifs <;> rfl

/-- The coded join gives the signed system with consecutively numbered states. -/
theorem joinCode_eq :
    joinCode F z (sysCode F z S) (sysCode F z T) g m h n p q =
      sysCode F z (joinFin S T) := by
  let N := m + (h + n)
  let R := N + p
  let C := N + q
  unfold joinCode sysCode
  refine List.flatMap_congr fun a ha => ?_
  have ha' : a < (2 * g + 1) * (R * C) := List.mem_range.mp ha
  have hL : a / (R * C) < 2 * g + 1 := Nat.div_lt_of_lt_mul (by
    simpa only [Nat.mul_comm (2 * g + 1)] using ha')
  have hrc : 0 < R * C := Nat.pos_of_ne_zero fun h => by simp [h] at ha'
  have hT := Nat.mod_lt a hrc
  have hR : a % (R * C) / C < R := Nat.div_lt_of_lt_mul (by
    simpa only [Nat.mul_comm R C] using hT)
  have hC : a % (R * C) % C < C := Nat.mod_lt _ (by by_contra hn; simp [show C = 0 by omega] at hrc)
  let i := (joinBorderEquiv m h n p).symm ⟨a % (R * C) / C, hR⟩
  let j := (joinBorderEquiv m h n q).symm ⟨a % (R * C) % C, hC⟩
  have hi : idx i = a % (R * C) / C := by rw [← joinBorderEquiv_val, Equiv.apply_symm_apply]
  have hj : idx j = a % (R * C) % C := by rw [← joinBorderEquiv_val, Equiv.apply_symm_apply]
  rw [bordAt_eq_bordL, dite_eq_left ⟨hR, hC⟩, joinFin, bordL_reixSys]
  change joinEntS F z _ _ m h n p q (a / (R * C)) _ _ = F.enc z (bordL (joinSys S T) _ i j)
  rw [← hi, ← hj]
  exact joinEntS_eq_raw S T hL i j

end Entries

end Counting.LeadingCode
