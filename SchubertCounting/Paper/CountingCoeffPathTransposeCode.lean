module

public import SchubertCounting.Paper.CountingFPNormRankBord

/-! # Transposing a bordered system code -/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP

/-- Transpose the coefficient borders of the system. -/
def transposeLin {K ι m p q : Type*} [Field K]
    (S : LinSystem K ι m q p) : LinSystem K ι m p q :=
  ⟨S.Q₀.transpose, fun x => (S.Qℓ x).transpose, -S.C.transpose, -S.B.transpose⟩

/-- The constant border and every letter border are transposed. -/
theorem bordL_transposeLin {K m p q : Type*} [Field K] {g : ℕ}
    (S : LinSystem K (Fin g) m q p) (l : ℕ) :
    bordL (transposeLin S) l = (bordL S l).transpose := by
  unfold bordL
  split_ifs
  · ext (i | i) (j | j) <;> simp [LinSystem.bord₀, transposeLin]
  · ext (i | i) (j | j) <;> simp [LinSystem.bordℓ, transposeLin]
  · rfl

/-- Transpose each scalar border as a row-major array. -/
def transposeLinS (F : FieldCode) (z X : List Bool) (g m p q : ℕ) : List Bool :=
  let r := m + p
  let c := m + q
  let s := c * r
  (List.range ((2 * g + 1) * s)).flatMap fun v =>
    blockOf (F.w z) X (v / s * (r * c) + (v % s % r * c + v % s / r))

/-- Transposing the code gives the ordinary code of the transposed borders. -/
theorem transposeLinS_eq (F : FieldCode) {z : List Bool} {g m p q : ℕ}
    (S : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p)) :
    transposeLinS F z (sysCode F z S) g m p q = sysCode F z (transposeLin S) := by
  unfold transposeLinS sysCode
  refine List.flatMap_congr fun v hv => ?_
  let r := m + p
  let c := m + q
  let s := c * r
  let l := v / s
  let i := v % s / r
  let j := v % s % r
  have hv' := List.mem_range.mp hv
  have hl : l < 2 * g + 1 := div_lt_of_lt_mul' hv'
  have hvi : v % s < c * r := mod_lt_of_lt_mul' hv'
  have hi : i < c := div_lt_of_lt_mul' hvi
  have hj : j < r := mod_lt_of_lt_mul' hvi
  have hji : j * c + i < r * c := mk_lt_mul hj hi
  change blockOf (F.w z) (sysCode F z S) (l * (r * c) + (j * c + i)) =
    F.enc z (bordAt F z (transposeLin S) l i j)
  obtain ⟨hd, hm⟩ := FieldCode.div_mod_pos (a := j) hi
  rw [blockOf_sysCode S hl hji, hd, hm, bordAt_eq_bordL, bordAt_eq_bordL,
    dite_eq_left ⟨hj, hi⟩, dite_eq_left ⟨hi, hj⟩, bordL_transposeLin]
  rfl

/-- The border transpose is polynomial-time. -/
theorem transposeLinS_FP (F : FieldCode) {Z X : List Bool → List Bool} {G M P Q : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G) (hM : UnaryFn M)
    (hP : UnaryFn P) (hQ : UnaryFn Q) :
    (fun z => transposeLinS F (Z z) (X z) (G z) (M z) (P z) (Q z)) ∈ FP := by
  let hr := hM.add hP
  let hc := hM.add hQ
  let hs := hc.mul hr
  let hv := UnaryFn.idx.mod hs.lift
  exact flatMap_range_mem_FP' ((((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul hs)
    (blockOf_mem_FP ((F.w_unary.comp hZ).comp pairFst_mem_FP)
      (mem_FP_comp pairFst_mem_FP hX) (((UnaryFn.idx.div hs.lift).mul (hr.mul hc).lift).add
        (((hv.mod hr.lift).mul hc.lift).add (hv.div hr.lift))))

end Counting.FPNormRank
