module

public import SchubertCounting.Paper.CountingFoldedCounts
public import SchubertCounting.Paper.CountingFoldedPositions

/-! # Summing the vanishing dimensions in the rectangular test -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {l s b h t u : ℕ}

/-- The input, private and output rank bounds cannot hold simultaneously for a basis of
the interpolated coefficient space. -/
theorem foldedBand_contradiction (γ : k) (p : Fin t → Fin (b + h) → E)
    (degrees : Fin t → Fin (b + h)) (hdeg : Function.Injective degrees)
    (hupper : ∀ i c, (degrees i).val < c.val → p i c = 0)
    (hlead : ∀ i, p i (degrees i) ≠ 0)
    (hl : 0 < l) (hu : 0 < u) (hs : u ≤ s) (hut : u ≤ t) (ht : t ≤ l * u)
    (hgap : h = b + 2 * l * l * s) (hγ : b + (l + 1) * h ≤ orderOf γ)
    (hInput : rightRank (foldedStretch γ p 0 b) = u)
    (hPrivate : ∀ i : Fin l, u ≤ foldedVanishDim γ p (b + i.succ.val * h) h)
    (hOutput : rightRank (foldedStretch γ p b h) ≤ l * u - u) : False := by
  have hPos : 0 < t := hu.trans_le hut
  have hsPos : 0 < s := hu.trans_le hs
  have hPosH : 0 < h := by rw [hgap]; positivity
  have hlh : h ≤ (l + 1) * h := by
    simpa only [one_mul] using Nat.mul_le_mul_right h (show 1 ≤ l + 1 by omega)
  have hDegrees : Function.Injective (fun i => γ ^ (degrees i).val) := by
    intro i j hij
    apply hdeg
    apply Fin.ext
    refine pow_injOn_Iio_orderOf ?_ ?_ hij
    · exact (degrees i).isLt.trans_le ((Nat.add_le_add_left hlh b).trans hγ)
    · exact (degrees j).isLt.trans_le ((Nat.add_le_add_left hlh b).trans hγ)
  have hWindow := foldedStretch_bound γ p (show 0 < b + h by omega) degrees hupper hlead
    hDegrees (foldedBandStart (l := l) b h) (foldedBandLength b h)
    (foldedBandWindows_inj γ hPos hγ)
  rw [Fintype.sum_option, Fin.sum_univ_succ] at hWindow
  simp only [foldedBandStart, foldedBandLength, Fin.val_zero, zero_mul, add_zero] at hWindow
  rw [← Finset.mul_sum, ← Nat.mul_add, foldedVanishDim_eq γ p 0 b, hInput] at hWindow
  have hpSum : l * u ≤ ∑ i : Fin l, foldedVanishDim γ p (b + i.succ.val * h) h := by
    have hp := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin l))) fun i _ => hPrivate i
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using hp
  have hOutDefect := foldedVanishDim_eq γ p b h
  have hVanish : t + u ≤ foldedVanishDim γ p b h +
      ∑ i : Fin l, foldedVanishDim γ p (b + i.succ.val * h) h := by omega
  have hh : t ≤ h + 1 := by
    have hts : t ≤ l * s := ht.trans (Nat.mul_le_mul_left _ hs)
    have hmul : l * s ≤ (2 * l) * (l * s) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (l * s) (show 1 ≤ 2 * l by omega)
    have hgap' : h = b + (2 * l) * (l * s) := hgap.trans (by ac_rfl)
    omega
  refine foldedCounts_conflict hl hu hs hut ht hh hgap (le_trans ?_ hWindow)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (h + 1 - t) hVanish) _

end Counting
