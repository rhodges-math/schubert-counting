module

public import SchubertCounting.Paper.CountingFPCanonWordOrd
public import SchubertCounting.Paper.CountingFPCanonStep
public import SchubertCounting.Paper.CountingFPMagnusDescend

/-!
# Comparing word codes in the Magnus order

The sign of the first nonzero Magnus coefficient of the quotient gives the group comparison.
If all coefficients through the word length vanish, the quotient is the identity. The word
order then compares the lengths and, for equal lengths, the letter numbers.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix NCSeries

/-- Sum the entries of the final Magnus row. -/
def magRowSumS (W n : ℕ) (r : List Bool) : List Bool := sumWords W (blockOf W r) n

private theorem magRowSumS_code (W : ℕ) {g : ℕ} (x : List (Fin g × Bool))
    (p : List (Fin g)) :
    magRowSumS W (x.length + 1) (vecStr W (padVec (magRow x p)) (x.length + 1)) =
      word W (magRow x p ⬝ᵥ wordCol x []) := by
  rw [magRowSumS, wordCol_nil, dotProduct]
  simp only [mul_one]
  rw [show (∑ i, magRow x p i) = ∑ i ∈ Finset.range (x.length + 1), padVec (magRow x p) i by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [padVec, i.isLt]]
  exact sumWords_eq fun _ hi => blockOf_vecStr hi

/-- The sign test for the first Magnus coefficient on codes. -/
def magPosS (g D : ℕ) (x : List Bool) : Bool :=
  let L := wlenS g D x
  let n := L + 1
  let W := magWidth n
  let d := magFirstS g D x
  if d < L then
    let r := magDescS W g x n (d + 1) (magFirstRow W n)
    let c := magRowSumS W n r
    magWordNZ c && !msb c
  else false

private theorem magFirstS_lt_iff {g D : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D) :
    magFirstS g D (wordCode g D x) < x.length ↔ (posDegs x).Nonempty := by
  rw [magFirstS_code x hx, firstIdx_lt_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    refine ⟨i + 1, ?_⟩
    simp only [posDegs, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ht⟩
  · rintro ⟨m, hm⟩
    simp only [posDegs, Finset.mem_filter, Finset.mem_Icc] at hm
    refine ⟨m - 1, by omega, ?_⟩
    simpa only [show m - 1 + 1 = m by omega] using hm.2

/-- Comparing a group element with the identity on codes gives the Magnus comparison. -/
theorem magPosS_wordCode {g D : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D) :
    magPosS g D (wordCode g D x) = magnusPos x := by
  rw [magPosS]
  dsimp only
  rw [wlenS_wordCode x hx]
  by_cases h : (posDegs x).Nonempty
  · let m := (posDegs x).min' h
    have hm := Finset.min'_mem _ h
    change m ∈ posDegs x at hm
    simp only [posDegs, Finset.mem_filter, Finset.mem_Icc] at hm
    have hd := (magFirstS_lt_iff x hx).2 h
    set p := magnusDescend x (firstRow x) m
    have hp : p.length = m := (magnusDescend_spec _ hm.2).1
    rw [ite_eq_left hd, magFirstS_min x hx h, magFirstRow_code, ← magRow_nil x,
      magDescS_code x hx [] (by simp; omega) (by simpa only [magRow_nil] using hm.2)]
    simp only [List.nil_append, magRow_nil, magRowSumS_code]
    rw [magnusPos, dite_eq_left h]
    have hfit : Fits (magWidth (x.length + 1)) (magRow x p ⬝ᵥ wordCol x []) :=
      fits_magRow_dot x p [] (by simp [hp]; omega)
    rw [Bool.eq_iff_iff, Bool.and_eq_true, magWordNZ_word hfit, Bool.not_eq_true', msb_word hfit,
      decide_eq_false_iff_not, decide_eq_true_iff, magRow_dot, List.append_nil]
    change (wordCol x p 0 ≠ 0 ∧ ¬wordCol x p 0 < 0) ↔ 0 < wordCol x p 0
    omega
  · rw [ite_eq_right (mt (magFirstS_lt_iff x hx).1 h), magnusPos, dite_eq_right h]

section Polytime
variable {W G D N : List Bool → ℕ} {X R : List Bool → List Bool}

private theorem magRowSumS_FP (hW : UnaryFn W) (hN : UnaryFn N) (hR : R ∈ FP) :
    (fun q => magRowSumS (W q) (N q) (R q)) ∈ FP :=
  sumWords_mem_FP hW hN
    (blockOf_mem_FP (hW.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hR) UnaryFn.idx)
    (fun _ _ => length_blockOf ..)

/-- The comparison of a coded group element with the identity is polynomial-time. -/
theorem magPosS_FP (hG : UnaryFn G) (hD : UnaryFn D) (hX : X ∈ FP) :
    FPPred fun q => magPosS (G q) (D q) (X q) = true := by
  have hl := wlenS_unary hG hD hX
  have hn := hl.add (UnaryFn.const 1)
  have hW := magWidth_unary hn
  have hd := magFirstS_unary hG hD hX
  have hr := magDescS_FP hW hG hn (hd.add (UnaryFn.const 1)) hX (magFirstRow_FP hW hn)
  have hc := magRowSumS_FP hW hn hr
  refine ((FPPred.lt hd hl).and ((magWordNZ_FP hc).and (FPPred.of_flag (msb_mem_FP hc)).not)).of_iff
    fun q => ?_
  by_cases h : magFirstS (G q) (D q) (X q) < wlenS (G q) (D q) (X q)
  · simp [magPosS, h]
  · simp [magPosS, h]

end Polytime

/-- The Magnus order on word codes, with the length and dictionary tie breaker. -/
def magWordB (g D : ℕ) (u v : List Bool) : Bool :=
  let q := quotW g D u v
  magPosS g (2 * D) q ||
    (decide (magFirstS g (2 * D) q = wlenS g (2 * D) q) && wordTieB g D u v)

/-- The code comparison agrees with the word order at zero costs. -/
theorem magWordB_spec {g D : ℕ} (u v : List (Fin g × Bool))
    (hu : u.length ≤ D) (hv : v.length ≤ D) :
    magWordB g D (wordCode g D u) (wordCode g D v) = true ↔ wordPrec (fun _ => 0) u v := by
  let q := FreeGroup.invRev u ++ v
  have hq : q.length ≤ 2 * D := by simp [q]; omega
  have hf : FreeGroup.mk q = (FreeGroup.mk u)⁻¹ * FreeGroup.mk v := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk]
  have he : FreeGroup.mk q = 1 ↔ FreeGroup.mk u = FreeGroup.mk v := by
    rw [hf, inv_mul_eq_one]
  have hzero (w : List (Fin g × Bool)) : costSum (fun _ => 0) w = 0 := by
    induction w with
    | nil => rfl
    | cons ℓ w ih => simpa only [costSum, List.map_cons, List.sum_cons, neg_zero, ite_self,
        zero_add] using ih
  rw [magWordB]
  dsimp only
  rw [quotW_wordCode u v hu hv]
  change (magPosS g (2 * D) (wordCode g (2 * D) q) || _) = true ↔ _
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, magPosS_wordCode q hq,
    magnusPos_iff, hf, ← magnus_lt_iff,
    wlenS_wordCode q hq, magFirstS_eq_length q hq, he, wordTieB_wordCode u v hu hv]
  unfold wordPrec wordLt
  rw [wordProd_freeLetter, wordProd_freeLetter, CostGroup.lt_iff,
    (CostGroup.ofFreeGroup _).injective.eq_iff]
  let a : Fin g → ℤ := fun _ => 0
  let Glt := (magnusSeries (FreeGroup.mk u)).toLexSeries <
    (magnusSeries (FreeGroup.mk v)).toLexSeries
  change _ ↔ (rho a (FreeGroup.mk u) < rho a (FreeGroup.mk v) ∨
    rho a (FreeGroup.mk u) = rho a (FreeGroup.mk v) ∧ Glt) ∨ _
  rw [rho_mk_eq_costSum, rho_mk_eq_costSum, hzero u, hzero v]
  simp [Glt]

/-- The zero-cost word comparison is polynomial-time. -/
theorem magWordB_FP : CmpFP (fun _ => magWordB) := by
  intro G D Z U V _ hG hD hU hV
  have hD₂ := (UnaryFn.const 2).mul hD
  have hq := quotW_FP hG hD hU hV
  exact ((magPosS_FP hG hD₂ hq).or
    ((FPPred.eq (magFirstS_unary hG hD₂ hq) (wlenS_unary hG hD₂ hq)).and
      (wordTieB_FP hG hD hU hV))).of_iff fun q => by simp [magWordB]

end CanonFP
end Counting
