module

public import SchubertCounting.Paper.CountingFPCanonInverse

/-!
# Polynomial-time canonical arithmetic: canonical form, products and inverses

Canonical form, products and inverses use the same coded comparison. The rank cap controls the
output codes, and the normalized remainder of the inverse has its own polynomial cap.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP

/-- Canonical arithmetic for a coded comparison in the prescribed weight order. -/
def canonOpsOfCompare (F : FieldCode) {G D : List Bool → ℕ}
    {A : (z : List Bool) → Fin (G z) → ℤ} {cmp : List Bool → WordCmp}
    (hG : UnaryFn G) (hD : UnaryFn D) (hcmp : CmpFP cmp)
    (hComp : ∀ z, ∀ u v : List (Fin (G z) × Bool), u.length ≤ D z → v.length ≤ D z →
      (cmp z (G z) (D z) (wordCode (G z) (D z) u) (wordCode (G z) (D z) v) = true ↔
        wordPrec (A z) u v))
    (hRem : ∀ z,
      let R := invRemainderWidth (G z) (D z)
      ∀ u v : List (Fin (G z) × Bool), u.length ≤ R → v.length ≤ R →
        (cmp z (G z) R (wordCode (G z) R u) (wordCode (G z) R v) = true ↔ wordPrec (A z) u v)) :
    CanonOps F G D A where
  formS z s := canonS F z s (cmp z) (G z) (2 * D z) (D z)
  mulS z x y := mulCanonS F z (cmp z) (G z) (D z) (D z) (D z) x y
  invS z x := invCanonS F z (cmp z) (G z) (D z) x
  formS_FP hZ hX := canonS_FP hcmp hZ hX (hG.comp hZ) ((UnaryFn.const 2).mul (hD.comp hZ))
    (hD.comp hZ)
  mulS_FP hZ hX hY := mulCanonS_FP hcmp hZ hX hY (hG.comp hZ) (hD.comp hZ) (hD.comp hZ)
    (hD.comp hZ)
  invS_FP hZ hX := invCanonS_FP hcmp hZ (hG.comp hZ) (hD.comp hZ) hX
  formS_spec z _ Rp x hd he hr := by
    obtain ⟨X, hcan, -, hcode⟩ := canonS_series_spec Rp x hd (hComp z) he hr
    exact ⟨X, hcan, hcode⟩
  mulS_spec z P Q x y hP hQ hPx hQy hr := by
    obtain ⟨X, hcan, -, hcode⟩ := mulCanonS_spec P Q x y hP hQ hPx hQy (hComp z) hr
    exact ⟨X, hcan, hcode⟩
  invS_spec z P x hP hx hPx hr := by
    obtain ⟨X, hcan, -, hcode⟩ := invCanonS_spec hP hx hPx (hComp z) (hRem z) hr
    exact ⟨X, hcan, hcode⟩

/-- Polynomial-time canonical arithmetic in the Magnus order. -/
def magnusCanonOps (F : FieldCode) {G D : List Bool → ℕ} (hG : UnaryFn G) (hD : UnaryFn D) :
    CanonOps F G D :=
  canonOpsOfCompare F hG hD magWordB_FP (fun _ => magWordB_spec) (fun _ => magWordB_spec)

end CanonFP
end Counting
