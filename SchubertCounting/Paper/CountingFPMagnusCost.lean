module

public import SchubertCounting.Paper.CountingFPMagnusOrder
public import SchubertCounting.Paper.CountingFPCanonFormFP

/-!
# Word comparison at integer costs

A word's primary value is the signed sum of the costs of its letters. The primary comparison
precedes the Magnus comparison and the length and dictionary tie breakers. The costs are stored
as fixed-width integer words.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix NCSeries

/-- The primary value of a coded word from the encoded generator costs. -/
def wordWeightS (W g D : ℕ) (A c : List Bool) : List Bool :=
  sumWords W (fun i =>
    let l := slotS g c i
    let a := blockOf W A ((l - 1) / 2)
    if l % 2 = 0 then wneg a else a) (wlenS g D c)

private theorem costSum_eq_sum {g : ℕ} (a : Fin g → ℤ) (x : List (Fin g × Bool)) :
    costSum a x = ∑ i ∈ Finset.range x.length,
      x[i]?.elim 0 (fun l => if l.2 then a l.1 else -a l.1) := by
  induction x with
  | nil => rfl
  | cons l x ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simpa only [costSum, List.map_cons, List.sum_cons, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.elim_some, add_comm] using
      congrArg (fun s => (if l.2 then a l.1 else -a l.1) + s) ih

/-- The primary value on codes is the encoded signed sum of the costs. -/
theorem wordWeightS_code {W g D : ℕ} (a : Fin g → ℤ) (u : List (Fin g × Bool)) (hu : u.length ≤ D) :
    wordWeightS W g D (vecStr W (padVec a) g) (wordCode g D u) = word W (costSum a u) := by
  rw [wordWeightS, wlenS_wordCode u hu, costSum_eq_sum]
  refine sumWords_eq fun i hi => ?_
  rw [slotS_wordCode u (hi.trans_le hu), slotVal, List.getElem?_eq_getElem hi]
  rcases u[i] with ⟨j, _ | _⟩
  · change (if (2 * (j : ℕ) + 1 + 1) % 2 = 0 then _ else _) = _
    have he : (2 * (j : ℕ) + 1 + 1) % 2 = 0 := by omega
    have hd : (2 * (j : ℕ) + 1 + 1 - 1) / 2 = j := by omega
    rw [ite_eq_left he]
    change wneg (blockOf W (vecStr W (padVec a) g) ((2 * (j : ℕ) + 1 + 1 - 1) / 2)) =
      word W (-a j)
    rw [hd, blockOf_vecStr j.isLt, wneg_word]
    simp [padVec, j.isLt]
  · change (if (2 * (j : ℕ) + 1) % 2 = 0 then _ else _) = _
    have he : (2 * (j : ℕ) + 1) % 2 ≠ 0 := by omega
    have hd : (2 * (j : ℕ) + 1 - 1) / 2 = j := by omega
    rw [ite_eq_right he]
    change blockOf W (vecStr W (padVec a) g) ((2 * (j : ℕ) + 1 - 1) / 2) = word W (a j)
    rw [hd, blockOf_vecStr j.isLt]
    simp [padVec, j.isLt]

/-- The coded comparison at integer costs. -/
def costWordB (W g D : ℕ) (A u v : List Bool) : Bool :=
  let d := wsub (wordWeightS W g D A u) (wordWeightS W g D A v)
  msb d || (!magWordNZ d && magWordB g D u v)

private theorem cost_wordPrec {g : ℕ} (a : Fin g → ℤ) (u v : List (Fin g × Bool)) :
    wordPrec a u v ↔ costSum a u < costSum a v ∨
      costSum a u = costSum a v ∧ wordPrec (fun _ => 0) u v := by
  have hzero (w : List (Fin g × Bool)) : costSum (fun _ => 0) w = 0 := by
    induction w with
    | nil => rfl
    | cons l w ih => simpa only [costSum, List.map_cons, List.sum_cons, neg_zero, ite_self,
        zero_add] using ih
  have he (h : FreeGroup.mk u = FreeGroup.mk v) : costSum a u = costSum a v := by
    rw [← rho_mk_eq_costSum, ← rho_mk_eq_costSum, h]
  simp only [wordPrec, wordLt, wordProd_freeLetter, CostGroup.lt_iff,
    (CostGroup.ofFreeGroup _).injective.eq_iff]
  let Glt := (magnusSeries (FreeGroup.mk u)).toLexSeries <
    (magnusSeries (FreeGroup.mk v)).toLexSeries
  let Tie := FreeGroup.mk u = FreeGroup.mk v ∧
    (v.length < u.length ∨ u.length = v.length ∧ List.Lex letterLt u v)
  let zeroCosts : Fin g → ℤ := fun _ => 0
  change (rho a (FreeGroup.mk u) < rho a (FreeGroup.mk v) ∨
    rho a (FreeGroup.mk u) = rho a (FreeGroup.mk v) ∧ Glt) ∨ Tie ↔
    costSum a u < costSum a v ∨ costSum a u = costSum a v ∧
      ((rho zeroCosts (FreeGroup.mk u) < rho zeroCosts (FreeGroup.mk v) ∨
        rho zeroCosts (FreeGroup.mk u) = rho zeroCosts (FreeGroup.mk v) ∧ Glt) ∨ Tie)
  dsimp only [zeroCosts]
  simp only [rho_mk_eq_costSum, hzero, lt_irrefl, true_and, false_or]
  have hTie : Tie → costSum a u = costSum a v := fun h => he h.1
  tauto

/-- Summing a coded word's signed costs is polynomial-time. -/
theorem wordWeightS_FP {W G D : List Bool → ℕ} {A X : List Bool → List Bool}
    (hW : UnaryFn W) (hG : UnaryFn G) (hD : UnaryFn D) (hA : A ∈ FP) (hX : X ∈ FP) :
    (fun q => wordWeightS (W q) (G q) (D q) (A q) (X q)) ∈ FP := by
  have hW' := hW.comp pairFst_mem_FP
  have hl := slotS_unary (hG.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx
  have ha := blockOf_mem_FP hW' (mem_FP_comp pairFst_mem_FP hA)
    ((hl.sub (UnaryFn.const 1)).div (UnaryFn.const 2))
  exact sumWords_mem_FP hW (wlenS_unary hG hD hX)
    (FPPred.ite_mem_FP (FPPred.eq (hl.mod (UnaryFn.const 2)) (UnaryFn.const 0)) (wneg_mem_FP ha) ha)
    fun _ _ => by
      dsimp only
      split
      · rw [length_wneg, length_blockOf]
      · exact length_blockOf _ _ _

/-- Canonical form on codes for a represented series, given comparison in its weight order. -/
theorem canonS_series_spec {F : FieldCode} {z : List Bool} {g R d D : ℕ}
    {a : Fin g → ℤ} {cmp : WordCmp} (Rp : LinRep (F.K z) (Fin g × Bool) (Fin d))
    (x : SeriesField (F.K z) (Fin g) a) (hd : d ≤ R)
    (hcmp : ∀ u v : List (Fin g × Bool), u.length ≤ D → v.length ≤ D →
      (cmp g D (wordCode g D u) (wordCode g D v) = true ↔ wordPrec a u v))
    (hrep : (CentralCoeffs.free (F.K z) a).wordCoeff x = Rp.eval)
    (hrank : hankelRank ((CentralCoeffs.free (F.K z) a).wordCoeff x) ≤ D) :
    ∃ P, IsCanonOf a P x ∧ P.dim ≤ D ∧
      canonS F z (repCode F z g R Rp) cmp g R D = canonCode F z g D P := by
  have hw := wellFounded_wordCoeff a Rp x hrep
  rw [hrep] at hw hrank
  obtain ⟨P, hp, hdim, hcode⟩ := canonS_spec Rp hd hcmp hrank (hR_wordPrec a) hw
  refine ⟨P, ?_, hdim, hcode⟩
  unfold IsCanonOf
  rw [hrep]
  exact hp

end CanonFP
end Counting
