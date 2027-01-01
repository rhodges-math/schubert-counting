module

public import SchubertCounting.Paper.CountingFPRoundAffine
public import SchubertCounting.Paper.CountingFPRoundTrials
public import SchubertCounting.Paper.CountingRankRoundFinal

/-!
# Moving ordinary substitution entries

After finding a full-rank specialization, replace each ordinary entry by a base-field scalar
while preserving the chosen whole-block square.
-/

@[expose] public section

namespace Counting.FPNormRank

open SkewFields Matrix FPLinearAlgebra LinearProgramming SkewFP Complexity

/-- The matrix family read from its row-major list of entries. -/
def roundEntry {L : Type*} {e h : ℕ} (x : ℕ → L) (f : Fin e) : Matrix (Fin h) (Fin h) L :=
  fun p q => x (roundSlot h f p q)

/-- The code of the family read from a list of entries is the code of the list. -/
theorem subCode_roundEntry (F : FieldCode) (z : List Bool) (e h : ℕ) (x : ℕ → F.K z) :
    subCode F z e h (roundEntry x) = F.vecEnc z x (e * (h * h)) := by
  refine List.flatMap_congr fun v hv => ?_
  have hv' := List.mem_range.mp hv
  have hf := div_lt_of_lt_mul' hv'
  have hp := div_lt_of_lt_mul' (mod_lt_of_lt_mul' hv')
  have hq := mod_lt_of_lt_mul' (mod_lt_of_lt_mul' hv')
  rw [yAt, dite_eq_left ⟨hf, hp, hq⟩]
  congr 1
  change x (v / (h * h) * (h * h) + (v % (h * h) / h * h + v % (h * h) % h)) = _
  rw [Nat.div_add_mod', Nat.div_add_mod']

/-- The entries of the given substitution, flattened in row-major order. -/
def roundEntryVals {L : Type*} [Zero L] {e h : ℕ}
    (Y : Fin e → Matrix (Fin h) (Fin h) L) (v : ℕ) : L :=
  yAt Y (v / (h * h)) (v % (h * h) / h) (v % (h * h) % h)

/-- Reading back the flattened entries recovers the family. -/
theorem roundEntry_vals {L : Type*} [Zero L] {e h : ℕ}
    (Y : Fin e → Matrix (Fin h) (Fin h) L) : roundEntry (roundEntryVals Y) = Y := by
  funext f
  ext p q
  change roundEntryVals Y (roundSlot h f p q) = Y f p q
  have h₁ := FieldCode.div_mod_pos (a := f.val) (mk_lt_mul p.isLt q.isLt)
  have h₂ := FieldCode.div_mod_pos (a := p.val) q.isLt
  simp only [roundEntryVals, roundSlot, h₁.1, h₁.2, h₂.1, h₂.2, yAt, f.isLt, p.isLt, q.isLt,
    and_self, dite_eq_left]

private noncomputable def roundEntryDir {L : Type*} [Field L] {e h : ℕ}
    (j : Fin (e * (h * h))) (f : Fin e) : Matrix (Fin h) (Fin h) L :=
  let p := (roundSlotEquiv e h).symm j
  if f = p.1 then Matrix.single p.2.1 p.2.2 (1 : L) else 0

private theorem roundEntry_eq_sum {L : Type*} [Field L] {e h : ℕ}
    (x : ℕ → L) (f : Fin e) :
    roundEntry x f = ∑ j : Fin (e * (h * h)), x j.val • roundEntryDir j f := by
  rw [← Equiv.sum_comp (roundSlotEquiv e h)]
  simp only [roundEntryDir, Equiv.symm_apply_apply, roundSlotEquiv_val]
  exact congrFun (eq_sum_single_fam (roundEntry x)) f

/-- The ordinary entry move preserves the rank on the selected whole-block square. -/
theorem exists_roundEntry_update {L : Type*} [Field L] [DecidableEq L] {e h g n k s T i : ℕ}
    (C : Fin e → Matrix (Fin n) (Fin n) (SkewD L g)) (R S : Fin k → Fin n)
    (a : ℕ → L) (ha : Set.InjOn a (Set.Iio T)) (hT : s < T) (x : ℕ → L)
    (hi : i < e * (h * h)) (hx : s ≤ rightRank (wholeSub (tensMat C (roundEntry (h := h) x)) R S)) :
    ∃ l < T, s ≤ rightRank
      (wholeSub (tensMat C (roundEntry (h := h) (Function.update x i (a l)))) R S) := by
  let N := fun j : Fin (e * (h * h)) =>
    wholeSub (tensMat C (roundEntryDir (L := L) j)) R S
  have he (y : ℕ → L) : wholeSub (tensMat C (roundEntry (h := h) y)) R S =
      ∑ j : Fin (e * (h * h)), y j.val • N j := by
    rw [show roundEntry y = _ from funext (roundEntry_eq_sum (h := h) y), tensMat_sum_smul]
    ext p q
    simp only [N, wholeSub, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  rw [he] at hx
  obtain ⟨l, hl, hr⟩ := exists_round_update N a ha hT x hi hx
  exact ⟨l, hl, by rwa [he]⟩

/-- Transfer each field code to another field, retaining the order of entries. -/
def roundMapCodes (W d : ℕ) (map : List Bool → List Bool) (s : List Bool) : List Bool :=
  (List.range d).flatMap fun i => map (blockOf W s i)

/-- Transferring polynomially many field entries is polynomial-time. -/
theorem roundMapCodes_FP {Map : List Bool → List Bool → List Bool} {Z X : List Bool → List Bool}
    {W D : List Bool → ℕ} (hW : UnaryFn W) (hD : UnaryFn D) (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hMap : ∀ {Z' X' : List Bool → List Bool}, Z' ∈ FP → X' ∈ FP →
      (fun q => Map (Z' q) (X' q)) ∈ FP) :
    (fun q => roundMapCodes (W q) (D q) (Map (Z q)) (X q)) ∈ FP :=
  flatMap_range_mem_FP' hD (hMap (mem_FP_comp pairFst_mem_FP hZ)
    (blockOf_mem_FP (hW.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx))

end Counting.FPNormRank
