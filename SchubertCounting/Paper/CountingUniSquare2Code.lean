module

public import SchubertCounting.Paper.CountingUniSquareCode
public import SchubertCounting.Paper.CountingUniSquare2Size

/-! # Lemma 7.37: the tuple of Construction 7.36 is computed in polynomial time

The input is a finite field `K` of characteristic two, given by the multiplication table of a
basis over `𝔽₂` (`R.base`), with `s = R.sizeBound z` and `m₀ = R.letters z = R.active z + 1`
in unary. `FoldedTupleShape.universal_square_complexity` collects Lemma 7.37:

* `h_* = R.tupleSize z` is computed in polynomial time (from the unary data), and the tuple
  `T = (T_1, …, T_{m₀-1})` is computed in deterministic polynomial bit time by
  `R.tupleCode` (quadratic towers by Artin–Schreier steps with a trace-one constant found on a
  basis, `γ` of order `> b_γ` among the first `b_γ² + 1` nonzero trials, interpolation, the
  cyclic deformations at `β`, the products `Q_i(β) Q_0(β)⁻¹` and restriction of scalars);
* on every valid input with `s ≥ 1`, the output encodes `D.tuple` for a datum `D` of
  Construction 7.36 over `K`, with `D.size = h_*` (`tupleCode_uniSquare`);
* `h_* ≤ 1184 m₀⁴ s⁵ (1 + log₂ m₀ + log₂ s)` (`uniSize_log_bound`).
-/

@[expose] public section

namespace Counting.FoldedTupleShape

open Matrix Module FPFields FPLinearAlgebra Complexity LinearProgramming

variable (R : FoldedTupleShape)

/-- The size `h_* = b_r d_z [F : K]` computed from the input satisfies
`h_* ≤ 1184 m₀⁴ s⁵ (1 + log₂ m₀ + log₂ s)` whenever `s ≥ 1`. -/
theorem tupleSize_le_log (z : List Bool) (hs : 0 < R.sizeBound z) :
    R.tupleSize z ≤ 1184 * R.letters z ^ 4 * R.sizeBound z ^ 5 *
      (1 + Nat.log 2 (R.letters z) + Nat.log 2 (R.sizeBound z)) := by
  have hq : 1 < 2 ^ R.base.dim z := Nat.one_lt_two_pow (R.base.dim_pos z).ne'
  have h := uniSize_log_bound hq hs (Nat.succ_pos (R.active z))
  rw [← foldedBinaryWorkingDegree_eq (R.base.dim_pos z)] at h
  exact h

/-- **Lemma 7.37.** Let `K` be a finite field of characteristic two given by the multiplication
table of a basis over `𝔽₂`, and `s, m₀ ≥ 1` in unary. Construction 7.36 is well defined; `h_*`
is computed in polynomial time and the tuple `T` in deterministic polynomial bit time; on every
valid input the output encodes the tuple of a datum of Construction 7.36 of size `h_*`; and
`h_* ≤ 1184 m₀⁴ s⁵ (1 + log₂ m₀ + log₂ s)`. -/
theorem universal_square_complexity :
    R.tupleCode ∈ FP ∧ UnaryFn R.tupleSize ∧
      ∀ z, R.base.Valid z → 0 < R.sizeBound z →
        R.tupleSize z ≤ 1184 * R.letters z ^ 4 * R.sizeBound z ^ 5 *
          (1 + Nat.log 2 (R.letters z) + Nat.log 2 (R.sizeBound z)) ∧
        ∃ (_ : Fintype (R.base.code.K z)) (F₁ L₁ M₁ : Type) (_ : Field F₁) (_ : Field L₁)
          (_ : Field M₁) (_ : Fintype F₁) (_ : Finite L₁) (_ : Finite M₁)
          (_ : Algebra (R.base.code.K z) F₁) (_ : Algebra F₁ L₁) (_ : Algebra F₁ M₁)
          (_ : Algebra L₁ M₁) (_ : Algebra (R.base.code.K z) M₁) (_ : IsScalarTower F₁ L₁ M₁)
          (_ : IsScalarTower (R.base.code.K z) F₁ M₁)
          (D : UniSquareData (R.base.code.K z) F₁ L₁ M₁ (R.sizeBound z) (R.active z)),
          D.size = R.tupleSize z ∧
            R.tupleCode z = FPNormRank.subCode R.base.code z (R.active z) D.size D.tuple :=
  ⟨R.tupleCode_FP, R.tupleSize_unary, fun z hv hs =>
    ⟨R.tupleSize_le_log z hs, R.tupleCode_uniSquare z hv hs⟩⟩

end Counting.FoldedTupleShape
