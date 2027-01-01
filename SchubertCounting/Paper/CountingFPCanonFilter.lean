module

public import SchubertCounting.Paper.CountingFPCanonArithCode

/-!
# The reduction filter on representation codes

Each state is paired with the last letter or the empty marker. The transition to a letter marker
is omitted when the source marker records its inverse. The filter on codes computes the reduction
filter of a linear representation.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- The dimension bound after adjoining a last-letter marker to the states. -/
def filterWidth (g d : ℕ) : ℕ := d * (2 * g + 1)

/-- The last-letter marker numbered with the empty marker first. -/
def filterMem (g : ℕ) : Option (Fin g × Bool) ≃ Fin (2 * g + 1) :=
  (Equiv.optionCongr (letterNum g)).trans (finSuccEquiv _).symm

/-- Row-major numbering of the states of the reduction filter. -/
def filterNum (g d : ℕ) : Fin d × Option (Fin g × Bool) ≃ Fin (filterWidth g d) :=
  (Equiv.prodCongr (Equiv.refl _) (filterMem g)).trans finProdFinEquiv

private theorem filterNum_div {g d : ℕ} (a : Fin d × Option (Fin g × Bool)) :
    (filterNum g d a : ℕ) / (2 * g + 1) = a.1 := by
  have hm := (filterMem g a.2).isLt
  change ((filterMem g a.2 : ℕ) + (2 * g + 1) * (a.1 : ℕ)) / (2 * g + 1) = _
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hm, zero_add]

private theorem filterNum_mod {g d : ℕ} (a : Fin d × Option (Fin g × Bool)) :
    (filterNum g d a : ℕ) % (2 * g + 1) = filterMem g a.2 := by
  have hm := (filterMem g a.2).isLt
  change ((filterMem g a.2 : ℕ) + (2 * g + 1) * (a.1 : ℕ)) % (2 * g + 1) = _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

private theorem filterMem_none (g : ℕ) : (filterMem g none : ℕ) = 0 := by
  change ((finSuccEquiv (2 * g)).symm none : ℕ) = _
  rw [finSuccEquiv_symm_none]
  rfl

private theorem filterMem_some {g : ℕ} (l : Fin g × Bool) :
    (filterMem g (some l) : ℕ) = letIdx l + 1 := by
  change ((finSuccEquiv (2 * g)).symm (some (letterNum g l)) : ℕ) = _
  rw [finSuccEquiv_symm_some]
  rfl

private theorem filterNone {g : ℕ} (a : Option (Fin g × Bool)) :
    (filterMem g a : ℕ) = 0 ↔ a = none := by
  rw [← filterMem_none g, ← Fin.ext_iff, (filterMem g).injective.eq_iff]

private theorem filterSome {g : ℕ} (a : Option (Fin g × Bool)) (l : Fin g × Bool) :
    (filterMem g a : ℕ) = letIdx l + 1 ↔ a = some l := by
  rw [← filterMem_some l, ← Fin.ext_iff, (filterMem g).injective.eq_iff]

variable (F : FieldCode)

/-- Start entry of the reduction filter. -/
def filterStartS (z s : List Bool) (g R d i : ℕ) : List Bool :=
  let w := 2 * g + 1
  if i / w < d ∧ i % w = 0 then stE F z s R (i / w) else F.zero z

/-- Transition entry of the reduction filter. -/
def filterTransS (z s : List Bool) (g R d l i j : ℕ) : List Bool :=
  let w := 2 * g + 1
  if i / w < d ∧ j / w < d ∧ j % w = l + 1 ∧ i % w ≠ invLetterNum l + 1 then
    trE F z s R l (i / w) (j / w)
  else F.zero z

/-- Terminal entry of the reduction filter. -/
def filterTermS (z s : List Bool) (g R d i : ℕ) : List Bool :=
  let w := 2 * g + 1
  if i / w < d then tmE F z s g R (i / w) else F.zero z

/-- The reduction filter of a linear representation on codes. -/
def filterRepS (z s : List Bool) (g R : ℕ) : List Bool :=
  let d := uval s
  repFromEntries g (filterWidth g R) (filterWidth g d)
    (filterStartS F z s g R d) (filterTransS F z s g R d) (filterTermS F z s g R d)

section Spec
variable {F} {z : List Bool} {g R d : ℕ} (P : LinRep (F.K z) (Fin g × Bool) (Fin d))
  (hP : d ≤ R)

include hP

private theorem filterStartS_num (a : Fin d × Option (Fin g × Bool)) :
    filterStartS F z (repCode F z g R P) g R d (filterNum g d a) = F.enc z (P.filter.start a) := by
  rw [filterStartS]
  dsimp only
  rw [filterNum_div, filterNum_mod]
  rcases a with ⟨i, _ | l⟩
  · rw [ite_eq_left ⟨i.isLt, filterMem_none g⟩, stE_repCode_fin P hP]
    rfl
  · have hf : ¬((i : ℕ) < d ∧ (filterMem g (some l) : ℕ) = 0) := fun h => by
      have he : some l = none := (filterNone (some l)).1 h.2
      cases he
    rw [ite_eq_right hf, F.zero_eq]
    rfl

private theorem filterTermS_num (a : Fin d × Option (Fin g × Bool)) :
    filterTermS F z (repCode F z g R P) g R d (filterNum g d a) = F.enc z (P.filter.term a) := by
  rw [filterTermS]
  dsimp only
  rw [filterNum_div, ite_eq_left a.1.isLt, tmE_repCode_fin P hP]
  rfl

private theorem filterTransS_num (a b : Fin d × Option (Fin g × Bool)) (l : Fin g × Bool) :
    filterTransS F z (repCode F z g R P) g R d (letIdx l) (filterNum g d a) (filterNum g d b) =
      F.enc z (P.filter.trans l a b) := by
  rw [filterTransS]
  dsimp only
  rw [filterNum_div, filterNum_div, filterNum_mod, filterNum_mod,
    invLetterNum_letIdx, LinRep.filter_trans]
  have h₁ := filterSome b.2 l
  have h₂ := filterSome a.2 (letterInv l)
  by_cases ht : b.2 = some l ∧ a.2 ≠ some (letterInv l)
  · rw [ite_eq_left ⟨a.1.isLt, b.1.isLt, h₁.2 ht.1, mt h₂.1 ht.2⟩,
      ite_eq_left ht, trE_repCode_fin P hP]
  · have hf : ¬((a.1 : ℕ) < d ∧ (b.1 : ℕ) < d ∧ (filterMem g b.2 : ℕ) = letIdx l + 1 ∧
        (filterMem g a.2 : ℕ) ≠ letIdx (letterInv l) + 1) := fun h =>
      ht ⟨h₁.1 h.2.2.1, mt h₂.2 h.2.2.2⟩
    rw [ite_eq_right hf, ite_eq_right ht, F.zero_eq]

/-- The reduction filter on codes computes the representation on the numbered filtered states. -/
theorem filterRepS_code :
    filterRepS F z (repCode F z g R P) g R =
      repCode F z g (filterWidth g R) (P.filter.reindex (filterNum g d)) := by
  rw [filterRepS, uval_repCode P hP]
  have hw : 0 < 2 * g + 1 := by omega
  have hd (i : ℕ) : i / (2 * g + 1) < d ↔ i < filterWidth g d :=
    Nat.div_lt_iff_lt_mul hw
  apply repFromEntries_eq
  · intro i _
    by_cases hi : i < filterWidth g d
    · obtain ⟨a, ha⟩ := (filterNum g d).surjective ⟨i, hi⟩
      have he : (filterNum g d a : ℕ) = i := congrArg Fin.val ha
      rw [padVec, dite_eq_left hi, ← ha, ← he]
      change _ = F.enc z (P.filter.start ((filterNum g d).symm (filterNum g d a)))
      rw [Equiv.symm_apply_apply]
      exact filterStartS_num P hP a
    · rw [padVec, dite_eq_right hi, filterStartS, ite_eq_right (fun h => hi ((hd i).1 h.1)),
        F.zero_eq]
  · intro l i j hl _ _
    let L := letOf l hl
    have hL : letIdx L = l := letIdx_letOf hl
    by_cases h : i < filterWidth g d ∧ j < filterWidth g d
    · obtain ⟨a, ha⟩ := (filterNum g d).surjective ⟨i, h.1⟩
      obtain ⟨b, hb⟩ := (filterNum g d).surjective ⟨j, h.2⟩
      have ea : (filterNum g d a : ℕ) = i := congrArg Fin.val ha
      have eb : (filterNum g d b : ℕ) = j := congrArg Fin.val hb
      rw [padTrans, dite_eq_left hl, padMat, dite_eq_left h, ← ha, ← hb, ← ea, ← eb]
      change _ = F.enc z (P.filter.trans L ((filterNum g d).symm (filterNum g d a))
        ((filterNum g d).symm (filterNum g d b)))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simpa only [hL] using filterTransS_num P hP a b L
    · rw [padTrans, dite_eq_left hl, padMat, dite_eq_right h, filterTransS,
        ite_eq_right (fun ht => h ⟨(hd i).1 ht.1, (hd j).1 ht.2.1⟩), F.zero_eq]
  · intro i _
    by_cases hi : i < filterWidth g d
    · obtain ⟨a, ha⟩ := (filterNum g d).surjective ⟨i, hi⟩
      have he : (filterNum g d a : ℕ) = i := congrArg Fin.val ha
      rw [padVec, dite_eq_left hi, ← ha, ← he]
      change _ = F.enc z (P.filter.term ((filterNum g d).symm (filterNum g d a)))
      rw [Equiv.symm_apply_apply]
      exact filterTermS_num P hP a
    · rw [padVec, dite_eq_right hi, filterTermS, ite_eq_right (fun h => hi ((hd i).1 h)), F.zero_eq]

end Spec

section Polytime

variable {F} {Z S : List Bool → List Bool} {G R D I J L : List Bool → ℕ}

/-- The width of a filtered representation is polynomial-time. -/
theorem filterWidth_unary (hG : UnaryFn G) (hD : UnaryFn D) :
    UnaryFn fun q => filterWidth (G q) (D q) :=
  hD.mul (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1))

private theorem filterStartS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hR : UnaryFn R)
    (hD : UnaryFn D) (hI : UnaryFn I) :
    (fun q => filterStartS F (Z q) (S q) (G q) (R q) (D q) (I q)) ∈ FP :=
  let hw := ((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)
  FPPred.ite_mem_FP
    ((FPPred.lt (hI.div hw) hD).and (FPPred.eq (hI.mod hw) (UnaryFn.const 0)))
    (stE_FP hZ hS hR (hI.div hw)) (F.zero_FP' hZ)

private theorem filterTransS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hR : UnaryFn R)
    (hD : UnaryFn D) (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => filterTransS F (Z q) (S q) (G q) (R q) (D q) (L q) (I q) (J q)) ∈ FP := by
  have hw := ((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)
  exact FPPred.ite_mem_FP ((FPPred.lt (hI.div hw) hD).and ((FPPred.lt (hJ.div hw) hD).and
    ((FPPred.eq (hJ.mod hw) (hL.add (UnaryFn.const 1))).and
      (FPPred.eq (hI.mod hw) ((invLetterNum_unary hL).add (UnaryFn.const 1))).not)))
    (trE_FP hZ hS hR hL (hI.div hw) (hJ.div hw)) (F.zero_FP' hZ)

private theorem filterTermS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hR : UnaryFn R)
    (hD : UnaryFn D) (hI : UnaryFn I) :
    (fun q => filterTermS F (Z q) (S q) (G q) (R q) (D q) (I q)) ∈ FP :=
  let hw := ((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)
  FPPred.ite_mem_FP (FPPred.lt (hI.div hw) hD) (tmE_FP hZ hS hG hR (hI.div hw)) (F.zero_FP' hZ)

/-- The reduction filter is polynomial-time on representation codes. -/
theorem filterRepS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hR : UnaryFn R) :
    (fun q => filterRepS F (Z q) (S q) (G q) (R q)) ∈ FP := by
  have hw := filterWidth_unary hG hR
  have hG' := hG.comp pairFst_mem_FP
  have hR' := hR.comp pairFst_mem_FP
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hS' := mem_FP_comp pairFst_mem_FP hS
  have hd' := uval_unary hS'
  have hw' := hw.comp pairFst_mem_FP
  have hsq := hw'.mul hw'
  exact repFromEntries_FP hG hw (filterWidth_unary hG (uval_unary hS))
    (filterStartS_FP hZ' hS' hG' hR' hd' UnaryFn.idx)
    (filterTransS_FP hZ' hS' hG' hR' hd' (UnaryFn.idx.div hsq)
      ((UnaryFn.idx.mod hsq).div hw') ((UnaryFn.idx.mod hsq).mod hw'))
    (filterTermS_FP hZ' hS' hG' hR' hd' UnaryFn.idx)

end Polytime

end CanonFP
end Counting
