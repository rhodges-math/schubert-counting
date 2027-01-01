module

public import SchubertCounting.Paper.CountingFPCanonProduct
public import SchubertCounting.Paper.CountingFPMagnusCost

/-!
# Polynomial-time canonical products

The product representation is constructed by the cancellation iteration, the cut sum and the
reduction filter. Computing its canonical form gives a result at the target rank bound.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP

/-- The product of two canonical codes, put in canonical form at the given width. -/
def mulCanonS (F : FieldCode) (z : List Bool) (cmp : WordCmp)
    (g Rx Ry D : ℕ) (x y : List Bool) : List Bool :=
  canonS F z (prodRepS F z (repSFromCanon g Rx x) (repSFromCanon g Ry y) g Rx Ry)
    cmp g (filterWidth g (Rx + Ry)) D

/-- The product of canonical codes is the canonical code of the product series. -/
theorem mulCanonS_spec {F : FieldCode} {z : List Bool} {g Rx Ry D : ℕ}
    {a : Fin g → ℤ} {cmp : WordCmp} (P Q : CanonData (Fin g × Bool) (F.K z))
    (x y : SeriesField (F.K z) (Fin g) a) (hP : IsCanonOf a P x) (hQ : IsCanonOf a Q y)
    (hPx : P.dim ≤ Rx) (hQy : Q.dim ≤ Ry)
    (hcmp : ∀ u v : List (Fin g × Bool), u.length ≤ D → v.length ≤ D →
      (cmp g D (wordCode g D u) (wordCode g D v) = true ↔ wordPrec a u v))
    (hrank : hankelRank ((CentralCoeffs.free (F.K z) a).wordCoeff (x * y)) ≤ D) :
    ∃ B, IsCanonOf a B (x * y) ∧ B.dim ≤ D ∧
      mulCanonS F z cmp g Rx Ry D (canonCode F z g Rx P) (canonCode F z g Ry Q) =
        canonCode F z g D B := by
  have hcx : P.rep.PositiveCycles a :=
    IsFullCanon.positiveCycles a hP (wellFounded_wordCoeff a _ x hP.eval)
  have hcy : Q.rep.PositiveCycles a :=
    IsFullCanon.positiveCycles a hQ (wellFounded_wordCoeff a _ y hQ.eval)
  have hprod : (CentralCoeffs.free (F.K z) a).wordCoeff (x * y) = (numProdRep P.rep Q.rep).eval :=
    funext fun w => by
      rw [numProdRep_eval, LinRep.wordCoeff_mul _ _ hP.eval hQ.eval hcx hcy]
  have hsize : filterWidth g (P.dim + Q.dim) ≤ filterWidth g (Rx + Ry) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add hPx hQy)
  rw [mulCanonS, repSFromCanon_code P hPx, repSFromCanon_code Q hQy,
    prodRepS_code P.rep Q.rep hPx hQy]
  exact canonS_series_spec _ (x * y) hsize hcmp hprod hrank

/-- The canonical product is polynomial-time with a polynomial-time word comparison. -/
theorem mulCanonS_FP {F : FieldCode} {Z X Y : List Bool → List Bool}
    {G Rx Ry D : List Bool → ℕ} {cmp : List Bool → WordCmp}
    (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hG : UnaryFn G) (hRx : UnaryFn Rx) (hRy : UnaryFn Ry) (hD : UnaryFn D) :
    (fun q => mulCanonS F (Z q) (cmp (Z q)) (G q) (Rx q) (Ry q) (D q) (X q) (Y q)) ∈ FP :=
  canonS_FP hcmp hZ (prodRepS_FP hZ (repSFromCanon_FP hG hRx hX) (repSFromCanon_FP hG hRy hY)
    hG hRx hRy) hG (filterWidth_unary hG (hRx.add hRy)) hD

end CanonFP
end Counting
