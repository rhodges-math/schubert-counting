module

public import SchubertCounting.Paper.CountingCoeffPathWordSelect
public import SchubertCounting.Paper.CountingRankRoundMain
public import SchubertCounting.Paper.CountingRankSecondBound

/-! # Exact packing and rank of selected path panels -/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP CanonFP FPNormRank OptFP

private theorem coeffSelectWords_ofFn {g d n r : ℕ} (paths : List (Word (Fin g)))
    (hCount : paths.length = n) (hPaths : paths.length ≤ d) (hSize : r ≤ n)
    (idx : Fin r → Fin n) (pick : ℕ → ℕ) (hPick : ∀ i : Fin r, pick i.val = (idx i).val) :
    coeffSelectWordListS g d r (listCode g d paths) pick =
      listCode g d (List.ofFn fun i => paths.getD (idx i).val []) := by
  let f (i : Fin r) := paths.getD (idx i).val []
  let picked := List.ofFn f
  have hLength : picked.length = r := List.length_ofFn
  have hBound : picked.length ≤ d := hLength.le.trans (hSize.trans (hCount ▸ hPaths))
  have hRange (i : ℕ) (hi : i < picked.length) : pick i < paths.length := by
    let j : Fin r := ⟨i, hi.trans_le hLength.le⟩
    rw [hPick j, hCount]
    exact (idx j).isLt
  have hWords (i : ℕ) (hi : i < picked.length) : paths.getD (pick i) [] = picked.getD i [] := by
    let j : Fin r := ⟨i, hi.trans_le hLength.le⟩
    rw [show pick i = (idx j).val from hPick j, List.getD_eq_get picked [] ⟨i, hi⟩]
    change f j = (List.ofFn f).get ⟨i, hi⟩
    rw [List.get_ofFn]
    exact congrArg f (Fin.ext rfl)
  simpa only [hLength] using
    coeffSelectWordListS_eq paths picked hPaths hBound pick hRange hWords

section Rank

variable {E : Type*} [DivisionRing E] {p q : ℕ}

/-- Selecting both pivot lists gives an invertible square minor. -/
theorem coeffPathSelectedMinor_unit (A : Matrix (Fin p) (Fin q) E) :
    IsUnit (A.submatrix (normalizeBasisRows A) (colBasisIdx A)) :=
  echelonRows_isUnit (selectedBasisMatrix A) (colBasis_full A)

private theorem coeffPathRank_rows (A : Matrix (Fin p) (Fin q) E) :
    rightRank A ≤ p := by
  have hInjective : Function.Injective (normalizeBasisRows A) :=
    (echelonRows_strictMono (selectedBasisMatrix A) (colBasis_full A)).injective
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hInjective

end Rank

section Codes

variable {F : FieldCode} {G D : List Bool → ℕ} {A : (z : List Bool) → Fin (G z) → ℤ}
  (O : CanonOps F G D A) {z : List Bool} {g d m p q : ℕ}
  (S : LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin q) (Fin p))
  (hD : widthD (G z) (m + p) ≤ D z)
  {J : Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) (A z))}
  (hL : S.square (A z) * J = 1) (hR : J * S.square (A z) = 1)

include hD hL hR

end Codes

end Counting
