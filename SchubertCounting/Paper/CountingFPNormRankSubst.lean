module

public import SchubertCounting.Paper.CountingFPNormRankCode
public import SchubertCounting.FPLinearAlgebra.ExtCodeArith

/-!
# Zero substitutions and principal corners on codes

The rank algorithm starts at the zero substitution and reduces the size of a substitution
by taking the same leading principal corner of each of its matrices.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra Complexity LinearProgramming SkewFP

variable (F : FieldCode) (z : List Bool)

/-- The code of the zero substitution. -/
def zeroSubS (e h : ℕ) : List Bool :=
  (List.range (e * (h * h))).flatMap fun _ => F.zero z

/-- The zero substitution code agrees with the substitution encoding. -/
theorem zeroSubS_eq (e h : ℕ) :
    zeroSubS F z e h = subCode F z e h (fun _ => 0) := by
  simp [zeroSubS, subCode, yAt, F.zero_eq]

/-- Write the leading principal corners of size `k` from a substitution of size `h`. -/
def subCornerS (ys : List Bool) (e h k : ℕ) : List Bool :=
  (List.range (e * (k * k))).flatMap fun v =>
    ryS F z ys h (v / (k * k)) (v % (k * k) / k) (v % (k * k) % k)

/-- The principal corner operation on codes computes the code of the restriction. -/
theorem subCornerS_eq {e h k : ℕ} (hk : k ≤ h) (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)) :
    subCornerS F z (subCode F z e h Y) e h k =
      subCode F z e k (fun f => (Y f).submatrix (Fin.castLE hk) (Fin.castLE hk)) := by
  unfold subCornerS
  conv_rhs => unfold subCode
  refine List.flatMap_congr fun v hv => ?_
  have hv' := List.mem_range.1 hv
  have hrem := mod_lt_of_lt_mul' hv'
  have hf := div_lt_of_lt_mul' hv'
  have ha := div_lt_of_lt_mul' hrem
  have hb := mod_lt_of_lt_mul' hrem
  have ha' := ha.trans_le hk
  have hb' := hb.trans_le hk
  rw [ryS_subCode Y hf ha' hb']
  have hb0 : v / (k * k) < e ∧ v % (k * k) / k < h ∧ v % (k * k) % k < h := ⟨hf, ha', hb'⟩
  have hk0 : v / (k * k) < e ∧ v % (k * k) / k < k ∧ v % (k * k) % k < k := ⟨hf, ha, hb⟩
  simp only [yAt, dite_eq_left hb0, dite_eq_left hk0, Matrix.submatrix_apply]
  rfl

variable {z}

/-- Writing the zero substitution is polynomial-time. -/
theorem zeroSubS_FP {Z : List Bool → List Bool} {E H : List Bool → ℕ}
    (hZ : Z ∈ FP) (hE : UnaryFn E) (hH : UnaryFn H) :
    (fun q => zeroSubS F (Z q) (E q) (H q)) ∈ FP :=
  flatMap_range_mem_FP' (hE.mul (hH.mul hH)) (F.zero_FP' (mem_FP_comp pairFst_mem_FP hZ))

/-- Restricting a substitution to its principal corners is polynomial-time. -/
theorem subCornerS_FP {Z Ys : List Bool → List Bool} {E H K : List Bool → ℕ}
    (hZ : Z ∈ FP) (hYs : Ys ∈ FP) (hE : UnaryFn E) (hH : UnaryFn H) (hK : UnaryFn K) :
    (fun q => subCornerS F (Z q) (Ys q) (E q) (H q) (K q)) ∈ FP := by
  have hk := hK.comp pairFst_mem_FP
  have hn := hk.mul hk
  have hi := UnaryFn.idx
  exact flatMap_range_mem_FP' (hE.mul (hK.mul hK)) (ryS_FP (F := F)
    (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hYs) (hH.comp pairFst_mem_FP)
    (hi.div hn) ((hi.mod hn).div hk) ((hi.mod hn).mod hk))

end FPNormRank

end Counting
