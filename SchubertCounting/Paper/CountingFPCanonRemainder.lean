module

public import SchubertCounting.Paper.CountingFPCanonPath
public import SchubertCounting.Paper.CountingFPCanonAddOne
public import SchubertCounting.Paper.CountingFPCanonMul

/-!
# The normalized remainder for inversion

The first term determines an inverse monomial. Its product with the given representation is
subtracted from the empty-word indicator and put in canonical form.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- The inverse monomial of the leading term. -/
def invLeadS (F : FieldCode) (z : List Bool) (g D : ℕ) (x : List Bool) : List Bool :=
  let j := firstStateS F z g D x
  invPathS F z g D (wordAt g D x j) (entAt F z x (termOff F z g D) j)

/-- The representation width for the normalized remainder. -/
def invRemainderWidth (g D : ℕ) : ℕ := filterWidth g (D + 1 + D) + 1

/-- The canonical form of the remainder `1 - g f`. -/
def invRemainderS (F : FieldCode) (z : List Bool) (cmp : WordCmp) (g D : ℕ)
    (x : List Bool) : List Bool :=
  let lead := invLeadS F z g D x
  let gf := prodRepS F z lead (repSFromCanon g D x) g (D + 1) D
  let r := addOneS F z gf g (filterWidth g (D + 1 + D)) true
  let W := invRemainderWidth g D
  canonS F z r cmp g W W

section Spec

variable {F : FieldCode} {z : List Bool} {g D : ℕ} {a : Fin g → ℤ}
  {x : SeriesField (F.K z) (Fin g) a} {P : CanonData (Fin g × Bool) (F.K z)}

/-- The leading state of a canonical series has a reduced word and nonzero coefficient. -/
theorem leadMonomial_data (hP : IsCanonOf a P x) {j : Fin P.dim}
    (hj : firstTerm P.rep.term = some j) :
    FreeGroup.IsReduced (P.words j) ∧
      (CentralCoeffs.free (F.K z) a).wordCoeff x (P.words j) = P.rep.term j ∧
      P.rep.term j ≠ 0 ∧ x.coeff (wordElt a (P.words j)) = P.rep.term j ∧
      ∀ v, x.coeff v ≠ 0 → wordElt a (P.words j) ≤ v := by
  have hwf := wellFounded_wordCoeff a _ x hP.eval
  obtain ⟨he, hne, -⟩ := IsFullCanon.firstTerm_spec hP hwf hj
  obtain ⟨hc, -, hmin, -, -⟩ := full_firstTerm a x hP hj
  have hred : FreeGroup.IsReduced (P.words j) := by
    by_contra hn
    exact hne (he.symm.trans (CentralCoeffs.wordCoeff_of_not_isReduced _ hn))
  exact ⟨hred, he, hne, hc, hmin⟩

/-- The code read from the leading state is the inverse monomial representation. -/
theorem invLeadS_code (hP : IsCanonOf a P x) (hD : P.dim ≤ D) {j : Fin P.dim}
    (hj : firstTerm P.rep.term = some j) :
    invLeadS F z g D (canonCode F z g D P) =
      repCode F z g (D + 1) (LinRep.gRep (P.words j) (P.rep.term j)) := by
  rw [invLeadS]
  dsimp only
  rw [firstStateS_code P hD j hj, wordAt_canonCode P hD j,
    entAt_term P hD (j.isLt.trans_le hD), padVec, dite_eq_left j.isLt]
  exact invPathS_code (P.words j) ((canonWord_length_lt hP j).le.trans hD) (P.rep.term j)

/-- The normalized remainder computed on codes is full canonical. -/
theorem invRemainderS_spec {cmp : WordCmp} (hP : IsCanonOf a P x) (hD : P.dim ≤ D)
    {j : Fin P.dim} (hj : firstTerm P.rep.term = some j)
    (hcmp : ∀ u v : List (Fin g × Bool), u.length ≤ invRemainderWidth g D →
      v.length ≤ invRemainderWidth g D →
      (cmp g (invRemainderWidth g D) (wordCode g (invRemainderWidth g D) u)
        (wordCode g (invRemainderWidth g D) v) = true ↔ wordPrec a u v)) :
    ∃ B, IsCanonOf a B (1 - LinRep.gSeries a (P.words j) (P.rep.term j) * x) ∧
      B.dim ≤ invRemainderWidth g D ∧
      invRemainderS F z cmp g D (canonCode F z g D P) =
        canonCode F z g (invRemainderWidth g D) B := by
  let w := P.words j
  let c := P.rep.term j
  let M := LinRep.gRep w c
  let gf := LinRep.gSeries a w c * x
  let Q := numProdRep M P.rep
  let T := addOneRep true Q
  have hg : (CentralCoeffs.free (F.K z) a).wordCoeff (LinRep.gSeries a w c) = M.eval :=
    wordCoeff_monomial (isReduced_invRev (leadMonomial_data hP hj).1) _
  have hmc : M.PositiveCycles a := LinRep.positiveCycles_pathRep _ _
  have hpc : P.rep.PositiveCycles a :=
    IsFullCanon.positiveCycles a hP (wellFounded_wordCoeff a _ x hP.eval)
  have hgf : (CentralCoeffs.free (F.K z) a).wordCoeff gf = Q.eval := funext fun w => by
    rw [numProdRep_eval, LinRep.wordCoeff_mul _ _ hg hP.eval hmc hpc]
  have hT : (CentralCoeffs.free (F.K z) a).wordCoeff (1 - gf) = T.eval := funext fun w => by
    rw [show T.eval w = _ from addOneRep_eval true Q w]
    rw [sub_eq_add_neg, CentralCoeffs.wordCoeff_add, wordCoeff_one, LinRep.eval_oneRep,
      wordCoeff_neg, hgf, ite_eq_left rfl]
  have hM : (FreeGroup.invRev w).length + 1 ≤ D + 1 := by
    rw [FreeGroup.invRev_length]
    exact Nat.succ_le_succ ((canonWord_length_lt hP j).le.trans hD)
  have ht : filterWidth g ((FreeGroup.invRev w).length + 1 + P.dim) + 1 ≤ invRemainderWidth g D :=
    Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.add_le_add hM hD))
  have hrank : hankelRank ((CentralCoeffs.free (F.K z) a).wordCoeff (1 - gf)) ≤
      invRemainderWidth g D := by
    rw [hT]
    exact T.hankelRank_eval_le.trans (by
      rw [Fintype.card_fin]
      exact_mod_cast ht)
  have hQ : filterWidth g ((FreeGroup.invRev w).length + 1 + P.dim) ≤
      filterWidth g (D + 1 + D) := Nat.mul_le_mul_right _ (Nat.add_le_add hM hD)
  rw [invRemainderS]
  dsimp only
  rw [invLeadS_code hP hD hj, repSFromCanon_code P hD,
    prodRepS_code M P.rep hM hD, show numProdRep M P.rep = Q from rfl, addOneS_code Q hQ true]
  exact canonS_series_spec T (1 - gf) ht hcmp hT hrank

end Spec

section Polytime
variable {F : FieldCode} {Z X : List Bool → List Bool} {G D : List Bool → ℕ}
  {cmp : List Bool → WordCmp}

/-- The inverse monomial is polynomial-time on canonical codes. -/
theorem invLeadS_FP (hZ : Z ∈ FP) (hG : UnaryFn G) (hD : UnaryFn D) (hX : X ∈ FP) :
    (fun q => invLeadS F (Z q) (G q) (D q) (X q)) ∈ FP := by
  have hj := firstStateS_unary (F := F) hZ hG hD hX
  exact invPathS_FP hZ hG hD (wordAt_FP hG hD hX hj)
    (blockOf_mem_FP (F.w_unary.comp hZ) (drop_mem_FP hX (termOff_unary (F := F) hZ hG hD)) hj)

/-- The width of the normalized remainder is a polynomial-time unary number. -/
theorem invRemainderWidth_unary (hG : UnaryFn G) (hD : UnaryFn D) :
    UnaryFn fun q => invRemainderWidth (G q) (D q) :=
  (filterWidth_unary hG ((hD.add (UnaryFn.const 1)).add hD)).add (UnaryFn.const 1)

/-- The canonical form of the normalized remainder is polynomial-time on codes. -/
theorem invRemainderS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hG : UnaryFn G)
    (hD : UnaryFn D) (hX : X ∈ FP) :
    (fun q => invRemainderS F (Z q) (cmp (Z q)) (G q) (D q) (X q)) ∈ FP := by
  have hD₁ := hD.add (UnaryFn.const 1)
  have hProd := prodRepS_FP (F := F) hZ (invLeadS_FP (F := F) hZ hG hD hX)
    (repSFromCanon_FP hG hD hX) hG hD₁ hD
  have hAdd := addOneS_FP (F := F) hZ hProd hG (filterWidth_unary hG (hD₁.add hD)) true
  exact canonS_FP hcmp hZ hAdd hG (invRemainderWidth_unary hG hD) (invRemainderWidth_unary hG hD)

end Polytime

end CanonFP
end Counting
