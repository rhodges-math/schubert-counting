module

public import SchubertCounting.Paper.CountingFPCanonRemainder
public import SchubertCounting.Paper.CountingFPCanonGeom

/-!
# The inverse in full canonical form

For the normalized remainder, collect the restart representation with its return matrices
and apply the reduction filter. Add the empty word and multiply by the inverse monomial.
If the remainder vanishes, the inverse monomial already represents the inverse.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- One plus the filtered collected restart representation. -/
def inverseTailRep {K : Type} [Field K] {g d : ℕ}
    (P : LinRep K (Fin g × Bool) (Fin d)) :=
  addOneRep false (P.geomRep.filter.reindex (filterNum g d))

/-- One plus the filtered collected restart representation on codes. -/
def inverseTailS (F : FieldCode) (z x : List Bool) (g R : ℕ) : List Bool :=
  addOneS F z (filterRepS F z (geomRepS F z x g R) g R) g (filterWidth g R) false

/-- The code of the collected geometric representation with the constant term restored. -/
theorem inverseTailS_code {F : FieldCode} {z : List Bool} {g R d : ℕ}
    (P : LinRep (F.K z) (Fin g × Bool) (Fin d)) (hP : d ≤ R) :
    inverseTailS F z (repCode F z g R P) g R =
      repCode F z g (filterWidth g R + 1) (inverseTailRep P) := by
  have hwidth : filterWidth g d ≤ filterWidth g R := Nat.mul_le_mul_right _ hP
  rw [inverseTailS, geomRepS_code P hP, filterRepS_code P.geomRep hP,
    addOneS_code _ hwidth false]
  rfl

/-- The code of the collected geometric representation is polynomial-time. -/
theorem inverseTailS_FP {F : FieldCode} {Z X : List Bool → List Bool} {G R : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G) (hR : UnaryFn R) :
    (fun q => inverseTailS F (Z q) (X q) (G q) (R q)) ∈ FP :=
  addOneS_FP hZ (filterRepS_FP hZ (geomRepS_FP hZ hX hG hR) hG hR) hG
    (filterWidth_unary hG hR) false

/-- The inverse computed on canonical codes. -/
def invCanonS (F : FieldCode) (z : List Bool) (cmp : WordCmp) (g D : ℕ)
    (x : List Bool) : List Bool :=
  let R := invRemainderWidth g D
  let r := invRemainderS F z cmp g D x
  let lead := invLeadS F z g D x
  if canonZeroS F z g R r then canonS F z lead cmp g (D + 1) D
  else
    let q := inverseTailS F z (repSFromCanon g R r) g R
    let W := filterWidth g R + 1
    canonS F z (prodRepS F z q lead g W (D + 1)) cmp g (filterWidth g (W + (D + 1))) D

section Spec

variable {F : FieldCode} {z : List Bool} {g D : ℕ} {a : Fin g → ℤ}
  {x : SeriesField (F.K z) (Fin g) a} {P : CanonData (Fin g × Bool) (F.K z)}

private theorem invLead_coeff (hP : IsCanonOf a P x) {j : Fin P.dim}
    (hj : firstTerm P.rep.term = some j) :
    (CentralCoeffs.free (F.K z) a).wordCoeff (LinRep.gSeries a (P.words j) (P.rep.term j)) =
      (LinRep.gRep (P.words j) (P.rep.term j)).eval :=
  wordCoeff_monomial (isReduced_invRev (leadMonomial_data hP hj).1) _

private theorem inverseProduct_coeff (hP : IsCanonOf a P x) {j : Fin P.dim}
    (hj : firstTerm P.rep.term = some j) {B : CanonData (Fin g × Bool) (F.K z)}
    (hB : IsCanonOf a B (1 - LinRep.gSeries a (P.words j) (P.rep.term j) * x)) :
    (CentralCoeffs.free (F.K z) a).wordCoeff x⁻¹ =
      (numProdRep (inverseTailRep B.rep) (LinRep.gRep (P.words j) (P.rep.term j))).eval := by
  let w := P.words j
  let c := P.rep.term j
  let g₀ := LinRep.gSeries a w c
  let r := 1 - g₀ * x
  let W := CentralCoeffs.free (F.K z) a
  obtain ⟨hred, hv, hc, hval, hmin⟩ := leadMonomial_data hP hj
  have hgf := LinRep.coeff_gSeries_mul_one hred x hv hc
  have h0 : r.coeff 1 = 0 := by
    change (1 - g₀ * x).coeff 1 = 0
    rw [MNSeries.coeff_sub, hgf, MNSeries.coeff_one_one, sub_self]
  have hwf := wellFounded_wordCoeff a B.rep r hB.eval
  have hpos : ∀ u, W.wordCoeff r u ≠ 0 → 1 < wordProd (freeLetter a) u := by
    intro u hu
    rw [wordCoeff_free] at hu
    split_ifs at hu with hur
    · rw [← wordElt_eq_wordProd]
      exact support_one_sub_gSeries_mul a x hval hc hmin _ hu
    · exact absurd rfl hu
  have hcy : B.rep.PositiveCycles a := IsFullCanon.positiveCycles a hB hwf
  have hp : B.rep.PositivePieces a := IsFullCanon.positivePieces a hB hwf hpos
  have hMM : ∀ l, B.rep.trans l * B.rep.trans (letterInv l) = 0 :=
    IsFullCanon.trans_mul_trans_inv hB
  have huv : B.rep.start ⬝ᵥ B.rep.term = 0 := by
    have he := congrFun hB.eval []
    rw [LinRep.eval, LinRep.mat_nil, Matrix.one_mulVec, wordCoeff_free,
      ite_eq_left (by simp [FreeGroup.IsReduced]), show wordElt a ([] : Word (Fin g)) = 1 from
        (wordElt_eq_one (by simp [FreeGroup.IsReduced])).2 rfl, h0] at he
    exact he.symm
  have hgeom := LinRep.wordCoeff_geom B.rep hcy hp hMM huv hB.eval
  have hgfx : g₀ * x ≠ 0 := fun he => by rw [he, MNSeries.coeff_zero] at hgf; exact zero_ne_one hgf
  have hg₀ := left_ne_zero_of_mul hgfx
  have hr : 1 - r = g₀ * x := sub_sub_cancel _ _
  have hsum : (1 - r)⁻¹ = 1 + r * (1 - r)⁻¹ := by
    calc (1 - r)⁻¹ = ((1 - r) + r) * (1 - r)⁻¹ := by rw [sub_add_cancel, one_mul]
      _ = 1 + r * (1 - r)⁻¹ := by rw [add_mul, mul_inv_cancel₀ (by rwa [hr])]
  have htail : W.wordCoeff ((1 - r)⁻¹) = (inverseTailRep B.rep).eval := by
    funext p
    rw [hsum, CentralCoeffs.wordCoeff_add, wordCoeff_one, LinRep.eval_oneRep, inverseTailRep,
      addOneRep_eval, ite_eq_right (by decide : ¬(false = true)), LinRep.eval_reindex, hgeom]
    rfl
  have htailC : (inverseTailRep B.rep).PositiveCycles a := positiveCycles_addOneRep _ _
    (LinRep.positiveCycles_reindex _ (LinRep.positiveCycles_filter _
      (B.rep.positiveCycles_geomRep hcy hp)))
  have hinv : x⁻¹ = (1 - r)⁻¹ * g₀ := by
    rw [hr, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hg₀, mul_one]
  funext p
  rw [hinv, numProdRep_eval]
  exact congrFun (LinRep.wordCoeff_mul _ _ htail (invLead_coeff hP hj) htailC
    (LinRep.positiveCycles_pathRep _ _)) p

/-- The coded inverse is a full canonical representation of the inverse series. -/
theorem invCanonS_spec {cmp : WordCmp} (hP : IsCanonOf a P x) (hx : x ≠ 0) (hD : P.dim ≤ D)
    (hcmp : ∀ u v : List (Fin g × Bool), u.length ≤ D → v.length ≤ D →
      (cmp g D (wordCode g D u) (wordCode g D v) = true ↔ wordPrec a u v))
    (hcmpR : ∀ u v : List (Fin g × Bool), u.length ≤ invRemainderWidth g D →
      v.length ≤ invRemainderWidth g D →
      (cmp g (invRemainderWidth g D) (wordCode g (invRemainderWidth g D) u)
        (wordCode g (invRemainderWidth g D) v) = true ↔ wordPrec a u v))
    (hrank : hankelRank ((CentralCoeffs.free (F.K z) a).wordCoeff x⁻¹) ≤ D) :
    ∃ B, IsCanonOf a B x⁻¹ ∧ B.dim ≤ D ∧
      invCanonS F z cmp g D (canonCode F z g D P) = canonCode F z g D B := by
  obtain ⟨j, hj⟩ : ∃ j, firstTerm P.rep.term = some j := by
    cases he : firstTerm P.rep.term with
    | none => exact absurd (full_firstTerm_none a x hP he) hx
    | some j => exact ⟨j, rfl⟩
  obtain ⟨B, hB, hb, hcode⟩ := invRemainderS_spec hP hD hj hcmpR
  let L := LinRep.gRep (P.words j) (P.rep.term j)
  let W := filterWidth g (invRemainderWidth g D) + 1
  let g₀ := LinRep.gSeries a (P.words j) (P.rep.term j)
  let r := 1 - g₀ * x
  have hL : (FreeGroup.invRev (P.words j)).length + 1 ≤ D + 1 := by
    rw [FreeGroup.invRev_length]
    exact Nat.succ_le_succ ((canonWord_length_lt hP j).le.trans hD)
  have hTail : filterWidth g B.dim + 1 ≤ W :=
    Nat.succ_le_succ (Nat.mul_le_mul_right _ hb)
  unfold invCanonS
  simp only [hcode, invLeadS_code hP hD hj, canonZeroS_eq B hb]
  by_cases hz : canonIsZero B = true
  · rw [ite_eq_left hz]
    have hnone : firstTerm B.rep.term = none := by
      unfold canonIsZero at hz
      cases he : firstTerm B.rep.term with
      | none => rfl
      | some k => simp [he] at hz
    have hr : r = 0 := full_firstTerm_none a r hB hnone
    have hgx : g₀ * x = 1 := (sub_eq_zero.1 hr).symm
    have hg : x⁻¹ = g₀ := by
      calc x⁻¹ = (g₀ * x) * x⁻¹ := by rw [hgx, one_mul]
        _ = g₀ := by rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
    have hcoeff : (CentralCoeffs.free (F.K z) a).wordCoeff x⁻¹ = L.eval := by
      rw [hg]
      exact invLead_coeff hP hj
    exact canonS_series_spec L x⁻¹ hL hcmp hcoeff hrank
  · rw [ite_eq_right hz, repSFromCanon_code B hb, inverseTailS_code B.rep hb,
      prodRepS_code (inverseTailRep B.rep) L hTail hL]
    have hd : filterWidth g (filterWidth g B.dim + 1 +
        ((FreeGroup.invRev (P.words j)).length + 1)) ≤ filterWidth g (W + (D + 1)) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add hTail hL)
    exact canonS_series_spec _ x⁻¹ hd hcmp (inverseProduct_coeff hP hj hB) hrank

end Spec

section Polytime

variable {F : FieldCode} {Z X : List Bool → List Bool} {G D : List Bool → ℕ}
  {cmp : List Bool → WordCmp}

/-- The full canonical inverse is polynomial-time with a polynomial-time word comparison. -/
theorem invCanonS_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hG : UnaryFn G)
    (hD : UnaryFn D) (hX : X ∈ FP) :
    (fun q => invCanonS F (Z q) (cmp (Z q)) (G q) (D q) (X q)) ∈ FP := by
  have hR := invRemainderWidth_unary hG hD
  have hr := invRemainderS_FP (F := F) hcmp hZ hG hD hX
  have hlead := invLeadS_FP (F := F) hZ hG hD hX
  have hq := inverseTailS_FP (F := F) hZ (repSFromCanon_FP hG hR hr) hG hR
  have hD₁ := hD.add (UnaryFn.const 1)
  have hw := (filterWidth_unary hG hR).add (UnaryFn.const 1)
  have hprod := prodRepS_FP (F := F) hZ hq hlead hG hw hD₁
  exact FPPred.ite_mem_FP (FPPred.of_flag (canonZeroS_FP (F := F) hZ hr hG hR))
    (canonS_FP hcmp hZ hlead hG hD₁ hD)
    (canonS_FP hcmp hZ hprod hG (filterWidth_unary hG (hw.add hD₁)) hD)

end Polytime

end CanonFP
end Counting
