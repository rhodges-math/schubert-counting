module

public import SchubertCounting.Paper.CountingProbePairCodeSolve
public import SchubertCounting.Paper.CountingJoinCongruenceExactCode

/-!
# The coded update of one list computes the update on windows

On the code of a window `W` and the code of the probe tuple `S`, every coded entry of the
system, right-hand side and readout of (8.27), (8.28) is the code of the corresponding entry
over `K`; the coded column solver then returns the code of `tblUpdate`.

* `tblAtS_enc`, `tupAtS_enc`: reading a coded window or tuple.
* `tblEntriesS_eq`: a matrix written entry by entry is the code `congruenceMatrixCode`.
* `tblUpdateS_enc`: **the coded update is the code of `tblUpdate`.**
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix FixedJoin

variable {F : FieldCode} {z : List Bool}

/-- Reading a coded window gives the code of the entry (and of `0` out of range). -/
theorem tblAtS_enc {n k : ℕ} (W : Matrix (Fin n × Fin k) (Fin n) (F.K z)) (a t c : ℕ) :
    tblAtS F z (coeffWindowCode F W) n k a t c = F.enc z (tblAt W a t c) := by
  unfold tblAtS tblAt
  by_cases h : a < n ∧ t < k ∧ c < n
  · rw [ite_eq_left h, dite_eq_left h]
    exact coeffWindowCode_entry F W ⟨a, h.1⟩ ⟨t, h.2.1⟩ ⟨c, h.2.2⟩
  · rw [ite_eq_right h, dite_eq_right h, F.zero_eq]

/-- Reading a coded tuple gives the code of the entry (and of `0` out of range). -/
theorem tupAtS_enc {m l : ℕ} (S : Fin m → Matrix (Fin l) (Fin l) (F.K z)) (f a b : ℕ) :
    tupAtS F z (FPNormRank.subCode F z m l S) m l f a b = F.enc z (FPNormRank.yAt S f a b) := by
  unfold tupAtS
  by_cases h : f < m ∧ a < l ∧ b < l
  · rw [ite_eq_left h, FPNormRank.ryS_subCode S h.1 h.2.1 h.2.2]
  · rw [ite_eq_right h, FPNormRank.yAt, dite_eq_right h, F.zero_eq]

/-- **A matrix written entry by entry is its code.** If entry `(i, j)` of the rule is the code of
`A (em i) (en j)`, then `tblEntriesS` is `congruenceMatrixCode em en A`. -/
theorem tblEntriesS_eq {r c : ℕ} {M N : Type*} (em : Fin r ≃ M) (en : Fin c ≃ N)
    (A : Matrix M N (F.K z)) (e : ℕ → ℕ → List Bool)
    (he : ∀ (i : Fin r) (j : Fin c), e i j = F.enc z (A (em i) (en j))) :
    tblEntriesS F z r c e = congruenceMatrixCode em en A := by
  unfold tblEntriesS congruenceMatrixCode FieldCode.matEnc
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have hc : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at ht'
  have hi : t / c < r := (Nat.div_lt_iff_lt_mul hc).mpr ht'
  have hj : t % c < c := Nat.mod_lt _ hc
  rw [he ⟨t / c, hi⟩ ⟨t % c, hj⟩, fitTo_of_length (F.length_enc _ _)]
  simp only [CanonFP.padRect, hi, hj, and_self, dite_true, Matrix.submatrix_apply]

variable {m l n k : ℕ} (nT g b : ℕ) (S : Fin m → Matrix (Fin l) (Fin l) (F.K z))
  (bits : List Bool) (W : Matrix (Fin n × Fin k) (Fin n) (F.K z))

local notation "DD" => tblDims nT g b m l n k
local notation "WC" => coeffWindowCode F W
local notation "SC" => FPNormRank.subCode F z m l S

private theorem tblProdS_enc (i a c t : ℕ) :
    tblProdS F z WC DD i a c t = F.enc z (tblProd DD (tblAt W) i a c t) := by
  unfold tblProdS tblProd
  split_ifs <;> simp only [tblAtS_enc, F.addC_enc, F.negC_enc, F.zero_eq, add_zero]

private theorem tblLetterS_enc (i x x' : ℕ) :
    tblLetterS F z SC DD i x x' = F.enc z (tblLetter (FPNormRank.yAt S) i x x') := by
  unfold tblLetterS tblLetter
  split_ifs <;> simp only [tupAtS_enc, F.one_eq, F.zero_eq]

private theorem tblSysCoeffS_enc (u R R' : ℕ) :
    tblSysCoeffS F z WC SC bits DD u R R' =
      F.enc z (tblSysCoeff DD (FPNormRank.yAt S) (bitAt bits) (tblAt W) u R R') := by
  unfold tblSysCoeffS tblSysCoeff
  refine F.sumC_enc z fun i _ => ?_
  split_ifs
  · rw [tblLetterS_enc, tblProdS_enc, F.mul_enc]
  · rw [F.zero_eq]

private theorem tblSysS_enc (u v : ℕ) :
    tblSysS F z WC SC bits DD u v =
      F.enc z (tblSys DD (FPNormRank.yAt S) (bitAt bits) (tblAt W) u v) := by
  unfold tblSysS tblSys
  split_ifs
  · exact tblSysCoeffS_enc nT g b S bits W _ _ _
  · rw [F.zero_eq]

private theorem tblRhsS_enc (u c : ℕ) :
    tblRhsS F z WC DD u c = F.enc z (tblRhs DD (tblAt W) u c) := by
  unfold tblRhsS tblRhs tblRhsCoeffS tblRhsCoeff
  split_ifs <;> simp only [tblAtS_enc, F.zero_eq]

private theorem tblReadS_enc (o t v : ℕ) :
    tblReadS F z WC DD o t v = F.enc z (tblRead DD (tblAt W) o t v) := by
  unfold tblReadS tblRead tblReadCoeffS tblReadCoeff
  split_ifs <;> simp only [tblAtS_enc, F.zero_eq]

private theorem symm_fst_val {k' : ℕ} (o : Fin (n * k')) :
    ((finProdFinEquiv.symm o).1 : ℕ) = o.val / k' := by
  simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]

private theorem symm_snd_val {k' : ℕ} (o : Fin (n * k')) :
    ((finProdFinEquiv.symm o).2 : ℕ) = o.val % k' := by
  simp [finProdFinEquiv_symm_apply, Fin.coe_modNat]

/-- **The coded update of one list is the code of `tblUpdate`**, for the code of a window and
the code of a tuple, with the bits `bitAt bits` read from a list. -/
theorem tblUpdateS_enc :
    tblUpdateS F z WC SC bits DD = coeffWindowCode F (tblUpdate nT g b S (bitAt bits) W) := by
  unfold tblUpdateS tblUpdate
  have hA := tblEntriesS_eq (F := F) (z := z) (Equiv.refl (Fin (DD).rows))
    (Equiv.refl (Fin (DD).rows))
    (Matrix.of fun u v : Fin (DD).rows => tblSys DD (FPNormRank.yAt S) (bitAt bits) (tblAt W) u v)
    (tblSysS F z WC SC bits DD) fun i j => tblSysS_enc nT g b S bits W i j
  have hB := tblEntriesS_eq (F := F) (z := z) (Equiv.refl (Fin (DD).rows)) (Equiv.refl (Fin n))
    (Matrix.of fun (u : Fin (DD).rows) (c : Fin n) => tblRhs DD (tblAt W) u c)
    (tblRhsS F z WC DD) fun i j => tblRhsS_enc nT g b W i j
  have hC := tblEntriesS_eq (F := F) (z := z) finProdFinEquiv.symm (Equiv.refl (Fin (DD).rows))
    (Matrix.of fun (o : Fin n × Fin (2 * k)) (v : Fin (DD).rows) =>
      tblRead DD (tblAt W) o.1 o.2 v)
    (fun o v => tblReadS F z WC DD (o / (2 * (DD).precision)) (o % (2 * (DD).precision)) v)
    fun i j => by
      rw [tblReadS_enc nT g b W]
      simp only [Matrix.of_apply, Equiv.refl_apply, symm_fst_val, symm_snd_val]
  rw [hA, hB, hC]
  exact congruenceReadS_matrix_exact F _ _ _ _ _ _ _

end Counting.ProbePair
