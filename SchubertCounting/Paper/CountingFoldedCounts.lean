module

public import SchubertCounting.Paper.CountingFoldedRectMath

/-! # The numerical contradiction in rectangular folded interpolation -/

@[expose] public section

namespace Counting

/-- The lower bound from the private and output stretches contradicts the total
folded window bound at the prescribed gap between the input and output lengths. -/
theorem foldedCounts_conflict {l s b h t u : ℕ}
    (hl : 0 < l) (hu : 0 < u) (hs : u ≤ s) (htu : u ≤ t) (ht : t ≤ l * u)
    (hh : t ≤ h + 1) (hgap : h = b + 2 * l * l * s)
    (hbound : (b + 1 - t) * (t - u) + (h + 1 - t) * (t + u) ≤ t * (b + h - 1)) :
    False := by
  have hPosT : 0 < t := hu.trans_le htu
  have hPosS : 0 < s := hu.trans_le hs
  have hPosH : 0 < h := by rw [hgap]; positivity
  have hb : ((b : ℤ) + 1 - t) ≤ ((b + 1 - t : ℕ) : ℤ) := by omega
  have hH : ((h + 1 - t : ℕ) : ℤ) = (h : ℤ) + 1 - t := by omega
  have htU : ((t - u : ℕ) : ℤ) = (t : ℤ) - u := by omega
  have hd : ((b + h - 1 : ℕ) : ℤ) = (b : ℤ) + h - 1 := by omega
  have hz := Int.ofNat_le.mpr hbound
  simp only [Nat.cast_add, Nat.cast_mul] at hz
  rw [hH, htU, hd] at hz
  have hLower := (mul_le_mul_of_nonneg_right hb (show 0 ≤ (t : ℤ) - u by omega))
  have hInt :
      ((b : ℤ) + 1 - t) * (t - u) + (h + 1 - t) * (t + u) ≤ t * (b + h - 1) :=
    (add_le_add hLower le_rfl).trans hz
  have hIdentity :
      ((b : ℤ) + 1 - t) * (t - u) + (h + 1 - t) * (t + u) - t * (b + h - 1) =
        u * (h - b) - t * (2 * t - 3) := by ring
  have hSmall := sub_nonpos.mpr hInt
  rw [hIdentity, sub_nonpos] at hSmall
  have hZ : (h : ℤ) = b + 2 * l * l * s := by exact_mod_cast hgap
  have hgapZ : (h : ℤ) - b = 2 * l * l * s := by rw [hZ]; ring
  have htZ : (t : ℤ) ≤ (l : ℤ) * u := by exact_mod_cast ht
  have hsZ : (u : ℤ) ≤ s := by exact_mod_cast hs
  have hLarge : 2 * (t : ℤ) ^ 2 ≤ (u : ℤ) * (h - b) := calc
    _ ≤ 2 * ((l : ℤ) * u) ^ 2 := by gcongr
    _ = 2 * l * l * u * u := by ring
    _ ≤ 2 * l * l * s * u := by gcongr
    _ = _ := by rw [hgapZ]; ring
  have hPos : 0 < (t : ℤ) := by exact_mod_cast hPosT
  nlinarith only [hSmall, hLarge, hPos]

end Counting
