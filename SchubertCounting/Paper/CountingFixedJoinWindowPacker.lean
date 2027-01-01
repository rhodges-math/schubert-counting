
module

public import SchubertCounting.Paper.CountingFixedJoinCongruenceCode
public import SchubertCounting.LinearProgramming.Vectors.Matrix

/-! # Packing a selected family of join windows for the blocked solve -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming

variable (F : FieldCode)

/-- Collect the base, individual, and simultaneous windows from their scalar entries. -/
def writeJoinWindowsS (z : List Bool) (d : JoinSolveShape)
    (entry : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Bool) : List Bool :=
  let c := d.source * d.passive
  let r := ((d.letters + 2) * d.source * d.precision) * d.passive
  (List.range (r * c)).flatMap fun t =>
    let i := t / c / d.passive
    let j := t % c
    let p := i / d.precision
    fitTo (F.w z) (entry (p / d.source) (p % d.source) (i % d.precision)
      (j / d.passive) ((t / c) % d.passive) (j % d.passive))

/-- Writing the windows of a solve takes polynomial time when each entry does. -/
theorem writeJoinWindowsS_FP {Z : List Bool → List Bool} {D : List Bool → JoinSolveShape}
    {entry : List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Bool}
    (hZ : Z ∈ FP) (h : JoinSolveShape.Unary D)
    (he : (fun v =>
      let q := pairFst v
      let d := D q
      let t := (pairSnd v).length
      let c := d.source * d.passive
      let i := t / c / d.passive
      let j := t % c
      let p := i / d.precision
      entry q (p / d.source) (p % d.source) (i % d.precision)
        (j / d.passive) ((t / c) % d.passive) (j % d.passive)) ∈ FP) :
    (fun q => writeJoinWindowsS F (Z q) (D q) (entry q)) ∈ FP := by
  have hr := (((h.letters.add (UnaryFn.const 2)).mul h.source).mul h.precision).mul h.passive
  have hc := h.source.mul h.passive
  exact flatMap_range_mem_FP' (hr.mul hc)
    (fitTo_mem_FP (F.w_unary.comp (mem_FP_comp pairFst_mem_FP hZ)) he)

/-- Each in-range entry of the packed data agrees with the entry used to form it. -/
theorem writeJoinWindowsS_read (z : List Bool) (d : JoinSolveShape)
    (entry : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Bool)
    (p : Fin (d.letters + 2)) (i j : Fin d.source) (t : Fin d.precision) (u v : Fin d.passive)
    (hx : (entry p.val i.val t.val j.val u.val v.val).length = F.w z) :
    joinWindowEntryS F z (writeJoinWindowsS F z d entry) d p.val i.val t.val j.val u.val v.val =
      entry p.val i.val t.val j.val u.val v.val := by
  let a := ((p.val * d.source + i.val) * d.precision + t.val) * d.passive + u.val
  let b := j.val * d.passive + v.val
  have ha := mul_add_lt (mul_add_lt (mul_add_lt p.isLt i.isLt) t.isLt) u.isLt
  have hb := mul_add_lt j.isLt v.isLt
  have hL := FieldCode.div_mod_pos (a := a) hb
  have hP := FieldCode.div_mod_pos (a := p.val) i.isLt
  have hT := FieldCode.div_mod_pos (a := p.val * d.source + i.val) t.isLt
  have hU := FieldCode.div_mod_pos (a := (p.val * d.source + i.val) * d.precision + t.val) u.isLt
  have hV := FieldCode.div_mod_pos (a := j.val) v.isLt
  unfold joinWindowEntryS FieldCode.ent writeJoinWindowsS
  rw [blockOf_flatMap (fun _ => length_fitTo _ _) _ _ (mul_add_lt ha hb)]
  let c := d.source * d.passive
  let o := a * c + b
  change fitTo (F.w z) (entry (o / c / d.passive / d.precision / d.source)
    (o / c / d.passive / d.precision % d.source) (o / c / d.passive % d.precision)
    (o % c / d.passive) (o / c % d.passive) (o % c % d.passive)) = _
  have ho : o / c = a ∧ o % c = b := hL
  rw [ho.1, ho.2]
  change fitTo (F.w z) (entry (a / d.passive / d.precision / d.source)
    (a / d.passive / d.precision % d.source) (a / d.passive % d.precision)
    (b / d.passive) (a % d.passive) (b % d.passive)) = _
  have hAu : a / d.passive = (p.val * d.source + i.val) * d.precision + t.val := hU.1
  have hAv : a % d.passive = u.val := hU.2
  have hBu : b / d.passive = j.val := hV.1
  have hBv : b % d.passive = v.val := hV.2
  rw [hAu, hAv, hBu, hBv, hT.1, hT.2, hP.1, hP.2]
  exact fitTo_of_length hx

end Counting.FixedJoin
