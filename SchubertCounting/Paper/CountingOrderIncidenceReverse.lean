module

public import SchubertCounting.Paper.CountingPerturbUpdate
public import SchubertCounting.LinearProgramming.Vectors.Search

/-!
# Reverse search for the current update variable

A change replaces one holder. Scanning the changes backwards returns its
last replacement, or the initial holder if no change affected its position.
-/

@[expose] public section

namespace Counting.UpdSystem

open LinearProgramming

/-- The zero-based column number in an update system with only source columns. -/
def columnNumber {m ℓ : ℕ} : UIdx m ℓ 0 → ℕ
  | .inl t => t.val
  | .inr (.inl j) => m + j.val
  | .inr (.inr j) => j.elim0

/-- The column numbers distinguish the variables of the update system. -/
theorem columnNumber_injective (m ℓ : ℕ) : Function.Injective (@columnNumber m ℓ) := by
  intro p q hp
  rcases p with p | (p | p) <;> rcases q with q | (q | q)
  · exact congrArg Sum.inl (Fin.ext hp)
  · change p.val = m + q.val at hp
    omega
  · exact q.elim0
  · change m + p.val = q.val at hp
    omega
  · exact congrArg (fun j => Sum.inr (Sum.inl j)) (Fin.ext (Nat.add_left_cancel hp))
  · exact q.elim0
  · exact p.elim0
  · exact p.elim0
  · exact p.elim0

/-- Zero denotes an absent variable and positive numbers denote the column plus one. -/
def holderNumber {m ℓ : ℕ} : Option (UIdx m ℓ 0) → ℕ
  | none => 0
  | some j => columnNumber j + 1

/-- The encoded holder matches a column plus one exactly when that column holds it. -/
theorem holderNumber_eq_column {m ℓ : ℕ} {v : Option (UIdx m ℓ 0)} {j : UIdx m ℓ 0} :
    holderNumber v = columnNumber j + 1 ↔ v = some j := by
  cases v with
  | none => simp [holderNumber]
  | some p =>
    simp only [holderNumber, Nat.add_right_cancel_iff, Option.some.injEq]
    exact (columnNumber_injective m ℓ).eq_iff

private theorem firstIdx_cons_range (p : ℕ → Prop) [DecidablePred p] (t : ℕ) :
    firstIdx p (t + 1) = if p 0 then 0 else firstIdx (fun j => p (j + 1)) t + 1 := by
  rw [firstIdx, List.range_succ_eq_map, List.findIdx_cons, List.findIdx_map]
  by_cases h : p 0
  · simp [h]
  · simp [h, firstIdx, Function.comp_def]

private theorem reverseFirst_succ (target : ℕ → ℕ) (e t : ℕ) :
    firstIdx (fun j => target (t + 1 - 1 - j) = e) (t + 1) =
      if target t = e then 0 else firstIdx (fun j => target (t - 1 - j) = e) t + 1 := by
  have hIdx :
      firstIdx (fun j => target (t + 1 - 1 - (j + 1)) = e) t =
        firstIdx (fun j => target (t - 1 - j) = e) t := by
    apply firstIdx_congr
    intro j _
    rw [show t + 1 - 1 - (j + 1) = t - 1 - j by omega]
  rw [firstIdx_cons_range, hIdx, Nat.sub_zero, Nat.add_sub_cancel]

/-- Reverse search and sequential replacement give the same encoded holder. -/
theorem reverseHolder_eq {n m ℓ : ℕ} (U : UpdSystem n m ℓ 0)
    (target : ℕ → ℕ) (hTarget : ∀ t : Fin m, target t.val = (U.tgt t).val)
    (e : Fin n) {t : ℕ} (ht : t ≤ m) :
    let offset := firstIdx (fun j => target (t - 1 - j) = e.val) t
    (if offset < t then t - offset else holderNumber (U.ver 0 e)) =
      holderNumber (U.ver t e) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t < m := ht
    dsimp only
    rw [reverseFirst_succ, UpdSystem.ver.eq_2, dite_eq_left ht']
    have he : target t = e.val ↔ e = U.tgt ⟨t, ht'⟩ := by
      rw [hTarget ⟨t, ht'⟩]
      exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
    by_cases h : target t = e.val
    · simp [h, he.mp h, holderNumber, columnNumber]
    · have h' := mt he.mpr h
      rw [ite_eq_right h, ite_eq_right h', ← ih ht'.le]
      let j := firstIdx (fun j => target (t - 1 - j) = e.val) t
      change (if j + 1 < t + 1 then t + 1 - (j + 1) else _) = if j < t then t - j else _
      simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right]

end Counting.UpdSystem
