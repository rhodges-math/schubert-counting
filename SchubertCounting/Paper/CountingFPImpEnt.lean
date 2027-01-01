module

public import SchubertCounting.Paper.CountingFPImpCode
public import SchubertCounting.Paper.CountingFPNormRankCode
public import SchubertCounting.FPLinearAlgebra.ExtCodeArith

/-!
# Entries of chain substitutions on codes

A coefficient entry of the chain matrix is copied from the current substitution or read
from a signed matrix unit. Its code is therefore a field entry, zero, one, or minus one.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module FPLinearAlgebra Complexity LinearProgramming SkewFP CanonFP

variable (F : FieldCode) (z : List Bool)

/-- One entry of the chain substitution on codes. -/
def chainEntryS (ys rows tags : List Bool) (e h N : ℕ) (rd : Bool) (f p q : ℕ) : List Bool :=
  let g := e * (h * h)
  let r := p / h
  let c := q / h
  if c = 0 then F.zero z
  else
    let j := (c - 1) / N
    let b := (c - 1) % N
    let w := wordAt g N rows j
    let len := wlenS g N w
    let y := ryS F z ys h f (p % h) (q % h)
    let digit := dirDigit h f (p % h) (q % h)
    if r = 0 then
      if rd ∧ b = len then
        let tag := slotS g tags j
        if tag = 0 then y else if tag = digit then F.one z else F.zero z
      else F.zero z
    else
      let i := (r - 1) / N
      let a := (r - 1) % N
      if i = j ∧ a ≤ len then
        if b = a then y
        else if b + 1 = a ∧ slotS g w b = digit then F.negC z (F.one z) else F.zero z
      else F.zero z

/-- The chain substitution code, laid out in the same order as a substitution. -/
def chainSubCode (ys rows tags : List Bool) (e h N r : ℕ) (rd : Bool) : List Bool :=
  let H := (r * N + 1) * h
  (List.range (e * (H * H))).flatMap fun k =>
    chainEntryS F z ys rows tags e h N rd (k / (H * H)) (k % (H * H) / H) (k % (H * H) % H)

private theorem tag_match {e h : ℕ} (d : Direction e h) (f : Fin e) (a b : Fin h) :
    chainTagVal (some d) = dirDigit h f a b ↔ f = d.1 ∧ a = d.2.1 ∧ b = d.2.2 := by
  rw [chainTagVal, Option.elim_some, letIdx_dirLetter, eq_comm, dirDigit_eq_iff (f, a, b) d]
  obtain ⟨d, x, y⟩ := d
  simp

variable {e h N : ℕ} (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))
  (Ls : List (List (Direction e h) × Option (Direction e h))) (hLs : Ls.length ≤ N)
  (hN : ∀ i : Fin Ls.length, (Ls.get i).1.length ≤ N)

include hLs hN in
private theorem chainEntryS_eq_block (rd : Bool) (f : Fin e) (a b : Fin h)
    (u v : Option (Fin Ls.length × Fin N)) :
    chainEntryS F z (subCode F z e h Y) (chainRowsCode N Ls) (chainTagsCode N Ls) e h N rd
        f (impSlotEquiv Ls.length N h (u, a)) (impSlotEquiv Ls.length N h (v, b)) =
      F.enc z (progBlk (fun a b f' => Y f' a b) (dirCoeffs (F.K z)) Ls.get rd u v a b f) := by
  have hy : ryS F z (subCode F z e h Y) h f a b = F.enc z (Y f a b) := by
    rw [ryS_subCode Y f.2 a.2 b.2]
    simp [yAt, f.2, a.2, b.2]
  simp only [chainEntryS, (impSlotEquiv_div_mod u a).1, (impSlotEquiv_div_mod u a).2,
    (impSlotEquiv_div_mod v b).1, (impSlotEquiv_div_mod v b).2]
  rcases u with _ | ⟨i, p⟩ <;> rcases v with _ | ⟨j, q⟩
  · simp [impSlotNum, progBlk, F.zero_eq]
  · have hj := FieldCode.div_mod_pos (a := j.val) q.2
    simp only [impSlotNum, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hj.1, hj.2,
      eq_self, ite_true, progBlk]
    rw [wlenS_chainRowsCode Ls hLs j (hN j), slotS_chainTagsCode Ls hLs j]
    by_cases hr : rd ∧ q.val = Ls[j.val].1.length
    · cases he : (Ls.get j).2 with
      | none => simp [hr, chainTagVal, ptMat, Option.elim, hy]
      | some d =>
        have ht : chainTagVal (some d) ≠ 0 := by simp [chainTagVal]
        by_cases hd : f = d.1 ∧ a = d.2.1 ∧ b = d.2.2
        <;> simp [hr, ht, tag_match, hd, ptMat, Option.elim, dirCoeffs, F.one_eq, F.zero_eq]
    · simp [hr, F.zero_eq]
  · simp [impSlotNum, progBlk, F.zero_eq]
  · have hi := FieldCode.div_mod_pos (a := i.val) p.2
    have hj := FieldCode.div_mod_pos (a := j.val) q.2
    simp only [impSlotNum, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hi.1, hi.2, hj.1, hj.2,
      progBlk]
    rw [wlenS_chainRowsCode Ls hLs j (hN j), slotS_chainRowsCode Ls hLs j q.2]
    by_cases hij : i = j
    · subst j
      simp only [eq_self, true_and, ite_true, chainBlk, Fin.ext_iff]
      by_cases hle : p.val ≤ Ls[i.val].1.length
      · by_cases hpq : q.val = p.val
        · simp [hle, hpq, hy]
        · by_cases hs : q.val + 1 = p.val
          · cases he : Ls[i.val].1.reverse[q.val]? with
            | none => simp [hle, hpq, hs, chainTagVal, Option.elim_none, dirDigit, F.zero_eq]
            | some d =>
              by_cases hd : f = d.1 ∧ a = d.2.1 ∧ b = d.2.2
              <;> simp [hle, hpq, hs, tag_match, Option.elim_some, dirCoeffs, hd,
                Matrix.neg_apply, F.negC_enc, F.one_eq, F.zero_eq]
          · simp [hle, hpq, hs, F.zero_eq]
      · simp [hle, F.zero_eq]
    · have hn : i.val ≠ j.val := fun he => hij (Fin.ext he)
      simp [hij, hn, F.zero_eq]

include hLs hN in
/-- An entry read from the chain substitution code encodes its corresponding field entry. -/
theorem chainEntryS_eq (rd : Bool) (f : Fin e) (p q : Fin ((Ls.length * N + 1) * h)) :
    chainEntryS F z (subCode F z e h Y) (chainRowsCode N Ls) (chainTagsCode N Ls) e h N rd f p q =
      F.enc z (chainSubstitution Y N Ls rd f p q) := by
  obtain ⟨⟨u, a⟩, rfl⟩ := (impSlotEquiv Ls.length N h).surjective p
  obtain ⟨⟨v, b⟩, rfl⟩ := (impSlotEquiv Ls.length N h).surjective q
  rw [chainEntryS_eq_block F z Y Ls hLs hN]
  simp [chainSubstitution]

include hLs hN in
/-- **The chain substitution code encodes the reindexed chain matrix's coefficients.** -/
theorem chainSubCode_eq (rd : Bool) :
    chainSubCode F z (subCode F z e h Y) (chainRowsCode N Ls) (chainTagsCode N Ls)
      e h N Ls.length rd =
      subCode F z e ((Ls.length * N + 1) * h) (chainSubstitution Y N Ls rd) := by
  unfold chainSubCode
  conv_rhs => unfold subCode
  refine List.flatMap_congr fun k hk => ?_
  let H := (Ls.length * N + 1) * h
  have hf : k / (H * H) < e := div_lt_of_lt_mul' (List.mem_range.1 hk)
  have hmod : k % (H * H) < H * H := mod_lt_of_lt_mul' (List.mem_range.1 hk)
  have hp : k % (H * H) / H < H := div_lt_of_lt_mul' hmod
  have hq : k % (H * H) % H < H := mod_lt_of_lt_mul' hmod
  rw [chainEntryS_eq F z Y Ls hLs hN rd ⟨_, hf⟩ ⟨_, hp⟩ ⟨_, hq⟩]
  unfold yAt
  rw [dite_eq_left ⟨hf, hp, hq⟩]

end FPNormRank

end Counting
