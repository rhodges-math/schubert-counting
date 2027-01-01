module

public import SchubertCounting.Paper.CountingOrderDigitBinaryTable
public import SchubertCounting.Paper.CountingOrderDigitRunSpec

/-! # Reading the input pencil into a packed affine system -/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LeadingCode LinearProgramming Matrix OrderDigitPort SkewFields

/-- Repack only the bounded coefficient entries of the determinant-order input. -/
def samplePortAffineCode (s g h : ℕ) (data : List Bool) : List Bool :=
  (List.range ((g + h + 1) * (s * s))).flatMap fun k =>
    coefficientWord s data (k / (s * s)) (k % (s * s) / s) (k % (s * s) % s)

/-- The bounded entry reader is polynomial-time in the agreed unary dimensions. -/
theorem samplePortAffineCode_FP {S G H : List Bool → ℕ} {A : List Bool → List Bool}
    (hS : UnaryFn S) (hG : UnaryFn G) (hH : UnaryFn H) (hA : A ∈ FP) :
    (fun w => samplePortAffineCode (S w) (G w) (H w) (A w)) ∈ FP := by
  have hSS := hS.mul hS
  have hPos := UnaryFn.idx.mod hSS.lift
  have hsR := hPos.div hS.lift
  have hsC := hPos.mod hS.lift
  have hTable := blockOf_mem_FP
    ((hSS.mul (UnaryFn.const 2)).lift) (mem_FP_comp pairFst_mem_FP hA) (UnaryFn.idx.div hSS.lift)
  exact flatMap_range_mem_FP' (((hG.add hH).add (UnaryFn.const 1)).mul hSS)
    (blockOf_mem_FP (UnaryFn.const 2) hTable ((hsR.mul hS.lift).add hsC))

/-- Embed the input coefficients into the table field and number the two groups consecutively. -/
noncomputable def samplePortAffineCoefficients (z : List Bool) {s g h : ℕ}
    (C : Option (Fin g ⊕ Fin h) → Matrix (Fin s) (Fin s) (ZMod 2)) :
    Option (Fin (g + h)) → Matrix (Fin s) (Fin s) (sampleBinaryTableField.K z) :=
  fun l => (C (l.map finSumFinEquiv.symm)).map (sampleBinaryTableEmbed z)

private theorem samplePortCoefficientIndex {g h : ℕ} (l : Fin (g + h + 1)) :
    coefficientIndex ((finSuccEquiv (g + h) l).map finSumFinEquiv.symm) = l.val := by
  refine Fin.cases ?_ (fun j => ?_) l
  · simp [coefficientIndex, finSuccEquiv_zero]
  · simp [coefficientIndex, finSuccEquiv_succ]

/-- A table satisfying the port's entrywise readback gives the canonical packed affine code. -/
theorem samplePortAffineCode_eq (z : List Bool) {s g h : ℕ}
    (C : Option (Fin g ⊕ Fin h) → Matrix (Fin s) (Fin s) (ZMod 2)) {data : List Bool}
    (hRead : CoefficientReadback C data) :
    samplePortAffineCode s g h data =
      domainAffineCode (F := sampleBinaryTableField) (z := z)
          (samplePortAffineCoefficients z C) := by
  unfold samplePortAffineCode domainAffineCode subCode
  refine List.flatMap_congr fun k hk => ?_
  have hk' : k < (g + h + 1) * (s * s) := List.mem_range.mp hk
  have hs : 0 < s := by
    by_contra hn
    have h0 : s = 0 := by omega
    simp [h0] at hk'
  have hA : k / (s * s) < g + h + 1 := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hs hs)).mpr hk'
  have hI : k % (s * s) / s < s := (Nat.div_lt_iff_lt_mul hs).mpr (Nat.mod_lt _ (Nat.mul_pos hs hs))
  have hJ : k % (s * s) % s < s := Nat.mod_lt _ hs
  let l : Fin (g + h + 1) := ⟨_, hA⟩
  let i : Fin s := ⟨_, hI⟩
  let j : Fin s := ⟨_, hJ⟩
  let t := (finSuccEquiv (g + h) l).map finSumFinEquiv.symm
  have hL : coefficientIndex t = l.val := samplePortCoefficientIndex l
  rw [yAt, dite_eq_left ⟨hA, hI, hJ⟩]
  change coefficientWord s data l.val i.val j.val =
    sampleBinaryTableField.enc z (sampleBinaryTableEmbed z (C t i j))
  rw [← hL, hRead, sampleBinaryTableEncode]

/-- Build the full triangular realization of the unweighted input pencil. -/
noncomputable def samplePortRankInputS (z : List Bool) (s g h : ℕ) (data : List Bool) : List Bool :=
  domainRankCodeS sampleBinaryTableField z (samplePortAffineCode s g h data) (g + h) s s

end Counting.FPNormRank
