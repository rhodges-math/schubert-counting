import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Disjoint stretches for the rectangular substitution -/

namespace Counting

variable {k : Type*} [Monoid k] {b h l t : ℕ}

/-- The powers on a consecutive stretch, including its starting position. -/
def foldedNodes (γ : k) (start n : ℕ) : Fin n → k :=
  fun j => γ ^ (start + j.val)

/-- The input stretch is first, followed by the output and private stretches. -/
def foldedBandStart (b h : ℕ) : Option (Fin (l + 1)) → ℕ
  | none => 0
  | some j => b + j.val * h

/-- The input stretch has length `b`; every other stretch has length `h`. -/
def foldedBandLength (b h : ℕ) : Option (Fin (l + 1)) → ℕ
  | none => b
  | some _ => h

private def foldedBandIndex (w : (i : Option (Fin (l + 1))) × Fin (foldedBandLength b h i)) : ℕ :=
  foldedBandStart b h w.1 + w.2.val

private theorem foldedBandIndex_lt
    (w : (i : Option (Fin (l + 1))) × Fin (foldedBandLength b h i)) :
    foldedBandIndex w < b + (l + 1) * h := by
  obtain ⟨i, w⟩ := w
  cases i with
  | none =>
    simp only [foldedBandIndex, foldedBandStart, zero_add]
    exact w.isLt.trans_le (Nat.le_add_right _ _)
  | some i =>
    have hi : (i.val + 1) * h ≤ (l + 1) * h := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul, one_mul] at hi
    have hw : w.val < h := w.isLt
    change b + i.val * h + w.val < b + (l + 1) * h
    omega

private theorem foldedBandIndex_inj : Function.Injective
    (foldedBandIndex (b := b) (h := h) (l := l)) := by
  rintro ⟨i, w⟩ ⟨j, v⟩ he
  cases i with
  | none =>
    cases j with
    | none =>
      have h : w = v := Fin.ext (by simpa [foldedBandIndex, foldedBandStart] using he)
      subst v
      rfl
    | some j =>
      have hw : w.val < b := w.isLt
      simp only [foldedBandIndex, foldedBandStart, zero_add] at he
      omega
  | some i =>
    cases j with
    | none =>
      have hv : v.val < b := v.isLt
      simp only [foldedBandIndex, foldedBandStart, zero_add] at he
      omega
    | some j =>
      change b + i.val * h + w.val = b + j.val * h + v.val at he
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_cancel_iff] at he
      have hp : (i, w) = (j, v) := finProdFinEquiv.injective (Fin.ext (by
        change w.val + h * i.val = v.val + h * j.val
        simpa only [Nat.add_comm, Nat.mul_comm] using he))
      cases hp
      rfl

private theorem foldedBandPower_inj (γ : k) (hγ : b + (l + 1) * h ≤ orderOf γ) :
    Function.Injective (fun w => γ ^ foldedBandIndex (b := b) (h := h) (l := l) w) := by
  intro u v he
  apply foldedBandIndex_inj
  exact pow_injOn_Iio_orderOf ((foldedBandIndex_lt u).trans_le hγ)
    ((foldedBandIndex_lt v).trans_le hγ) he

/-- Node values remain distinct when restricted to the starts of complete windows. -/
theorem foldedBandWindows_inj (γ : k) (ht : 0 < t) (hγ : b + (l + 1) * h ≤ orderOf γ) :
    Function.Injective (fun w : (i : Option (Fin (l + 1))) ×
        Fin (foldedBandLength b h i + 1 - t) =>
      γ ^ (foldedBandStart b h w.1 + w.2.val)) := by
  let f (w : (i : Option (Fin (l + 1))) × Fin (foldedBandLength b h i + 1 - t)) :
      (i : Option (Fin (l + 1))) × Fin (foldedBandLength b h i) :=
    ⟨w.1, ⟨w.2.val, by have hw := w.2.isLt; omega⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨i, w⟩ ⟨j, v⟩ he
    have hj : i = j := congrArg Sigma.fst he
    subst j
    have h : w = v := Fin.ext (congrArg (fun a => a.2.val) he)
    subst v
    rfl
  exact (foldedBandPower_inj γ hγ).comp hf

/-- The input nodes and any one other stretch form a list of distinct central nodes. -/
theorem foldedBandInterp_inj (γ : k) (hγ : b + (l + 1) * h ≤ orderOf γ) (i : Fin (l + 1)) :
    Function.Injective
      (Fin.append (foldedNodes γ 0 b) (foldedNodes γ (foldedBandStart b h (some i)) h)) := by
  let f : Fin (b + h) → (j : Option (Fin (l + 1))) × Fin (foldedBandLength b h j) :=
    Fin.addCases (fun j => ⟨none, j⟩) (fun j => ⟨some i, j⟩)
  let g (u : (j : Option (Fin (l + 1))) × Fin (foldedBandLength b h j)) : Fin (b + h) :=
    match u with
    | ⟨none, j⟩ => Fin.castAdd h j
    | ⟨some _, j⟩ => Fin.natAdd b j
  have hf : Function.LeftInverse g f := by
    intro j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;> simp [f, g]
  have he : Fin.append (foldedNodes γ 0 b) (foldedNodes γ (foldedBandStart b h (some i)) h) =
      (fun w => γ ^ foldedBandIndex (b := b) (h := h) (l := l) w) ∘ f := by
    have hL (a : Fin b) : f (Fin.castAdd h a) = ⟨none, a⟩ := by simp [f]
    have hR (a : Fin h) : f (Fin.natAdd b a) = ⟨some i, a⟩ := by simp [f]
    funext j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · rw [Fin.append_left, Function.comp_apply, hL]
      rfl
    · rw [Fin.append_right, Function.comp_apply, hR]
      rfl
  rw [he]
  exact (foldedBandPower_inj γ hγ).comp hf.injective

end Counting
