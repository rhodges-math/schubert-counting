module

public import SchubertCounting.Paper.CountingCoeffPathSeeds

/-!
# Legal path words and the encoded guard

A legal word ends with one terminal inverse block; every earlier factor is an
inverse block and a coefficient of the pencil.
-/

@[expose] public section

namespace Counting

open SkewFields SkewFP CanonFP

/-- The mathematical legal path condition, read from the terminal factor. -/
def coeffPathWordLegal {g : ℕ} (h copies : ℕ) (w : Word (Fin g)) : Prop :=
  match w.reverse with
  | [] => False
  | l :: p =>
    coeffPathTerminal h copies ≤ letIdx l ∧ letIdx l < coeffPathAlphabet h copies ∧
      ∀ j ∈ p, letIdx j < coeffPathTerminal h copies

/-- The empty word is not a legal path. -/
@[simp] theorem coeffPathWordLegal_nil {g : ℕ} (h copies : ℕ) :
    ¬ coeffPathWordLegal h copies ([] : Word (Fin g)) := by
  intro h
  exact h

/-- The final factor has its terminal index and every earlier index is a coefficient factor. -/
theorem coeffPathWordLegal_append {g : ℕ} (h copies : ℕ) (w : Word (Fin g)) (l : Fin g × Bool) :
    coeffPathWordLegal h copies (w ++ [l]) ↔
      coeffPathTerminal h copies ≤ letIdx l ∧ letIdx l < coeffPathAlphabet h copies ∧
        ∀ j ∈ w, letIdx j < coeffPathTerminal h copies := by
  simp [coeffPathWordLegal]

/-- Prepending is legal exactly when the new factor is a coefficient factor and
the old word was legal. -/
theorem coeffPathWordLegal_cons {g : ℕ} (h copies : ℕ) (w : Word (Fin g)) (l : Fin g × Bool)
    (hw : w ≠ []) :
    coeffPathWordLegal h copies (l :: w) ↔
      letIdx l < coeffPathTerminal h copies ∧ coeffPathWordLegal h copies w := by
  induction w using List.reverseRecOn with
  | nil => exact (hw rfl).elim
  | append_singleton p j ih =>
    change coeffPathWordLegal h copies ((l :: p) ++ [j]) ↔
      letIdx l < coeffPathTerminal h copies ∧ coeffPathWordLegal h copies (p ++ [j])
    rw [coeffPathWordLegal_append, coeffPathWordLegal_append]
    simp only [List.forall_mem_cons]
    tauto

private theorem coeffPathTerminalSlot {g : ℕ} (w : Word (Fin g)) (l : Fin g × Bool) :
    slotVal (w ++ [l]) w.length - 1 = letIdx l := by
  unfold slotVal
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private theorem coeffPathEarlierSlot {g : ℕ} (w : Word (Fin g)) (l : Fin g × Bool)
    (i : ℕ) (hi : i < w.length) :
    slotVal (w ++ [l]) i - 1 = letIdx w[i] := by
  unfold slotVal
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

end Counting
