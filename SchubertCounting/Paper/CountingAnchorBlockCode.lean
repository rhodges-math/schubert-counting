module

public import SchubertCounting.Paper.CountingAnchorBlockPencil
public import SchubertCounting.Paper.CountingAnchorPencilColCodeSpec

/-!
# The codes of the pencil of Lemma 6.10, its rows and its columns

On the input of a balanced triple and a label, the strings `AnchorPencil.pencilCode`,
`AnchorPencil.rowsCode` and `AnchorPencil.columnCode` are the codes, read by Theorem 6.12, of the
pencil `A` of Lemma 6.10 over a field of characteristic two, of its rows `ρ_p` for the lower
positions in order, and of its column `σ_a` for each anchor `a`.

* `blockSize_primeIn`: the written size is `s = |S| + M`.
* `blockPencilCode_eq`: the code of the pencil.
* `blockRowList`: the rows `ρ_p` of the pencil, for the lower positions in order.
-/

@[expose] public section

namespace Counting.AnchorBlock

open Incidence PrimeChart OrderIncidenceCode UpdSystem VecVer FPLinearAlgebra FixedJoin
  AnchorPencil AnchorColumn BruhatIntervals.TypeA Matrix

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
  (hb : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hu : (permutationCoxeterSystem n).BruhatLE u w)
  (hv : (permutationCoxeterSystem n).BruhatLE v w) (j : LowerPos n → LowerPos n)
  (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
  (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w))

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Sch" => schedule α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "Y" => primeIn u v w j E 0

include hn in
/-- The written size is the size `s = |S| + M` of the pencil of Lemma 6.10. -/
theorem blockSize_primeIn : pencilSize Y = blockSize u v w := by
  have hy : tripOf Y = tripleCode u v w := tripOf_primeIn u v w
  rw [pencilSize, changeCount_eq_schedule_length u v w hy (by omega),
    nAl_of u v w hy (by omega)]

include hn in
/-- The written pencil has one coefficient matrix for each letter and the constant. -/
private theorem letterCount_primeIn :
    originalLetterCount Y = paramCount α ζ + paramCount α′ ζ := by
  have hy : tripOf Y = tripleCode u v w := tripOf_primeIn u v w
  have h0 := nPar_eq_paramCount u v w hy (by omega) 0
  have h1 := nPar_eq_paramCount u v w hy (by omega) 1
  change nPar Y 0 = paramCount α ζ at h0
  change nPar Y 1 = paramCount α′ ζ at h1
  rw [originalLetterCount, h0, h1]

/-- The coefficient matrix with number `t` in the coded order is that of the letter
`productAffineLetterEnum t`. -/
private theorem letterNumber_enum {d : ℕ}
    (t : Fin (paramCount α ζ + paramCount α′ ζ + 1)) :
    coefficientNumber (d := d) ((FixedJoin.productAffineLetterEnum _ _ t).map
      (originalLetter α α′ ζ)) = t.val := by
  refine Fin.cases ?_ (fun t => ?_) t
  · simp only [FixedJoin.productAffineLetterEnum_zero, Option.map_none]
    rfl
  · obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective t
    rw [FixedJoin.productAffineLetterEnum_succ, Option.map_some]
    change completionLetterNumber _ + 1 = _
    rw [completionLetterNumber_original, Fin.val_succ]
    rcases k with i | i <;> rfl

include hn hb hu hv hL in
open Classical in
/-- **The code of the pencil** of Lemma 6.10 over a field of characteristic two. -/
theorem blockPencilCode_eq (F : FieldCode) (c : List Bool) (hNeg : (-1 : F.K c) = 1) :
    pencilCode F c Y =
      productAffineCode F (blockCoeffs u v w (F.K c) (anchorObs ζ (Label.ofData j E))) := by
  have hy : tripOf Y = tripleCode u v w := tripOf_primeIn u v w
  have hRead (q : Fin M) : ancPos Y q.val =
      (posIdx n (anchorObs ζ (Label.ofData j E) q)).val := by
    have h := ancPos_of j E 0 hn hb hu hv hL ((allowedNumber ζ) q)
    rwa [show allowedRank ((allowedNumber ζ) q) = q.val by
      simp [allowedRank, allowedNumber]] at h
  unfold pencilCode productAffineCode FPNormRank.subCode
  rw [letterCount_primeIn u v w hn, blockSize_primeIn u v w hn]
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.1 ht
  set s := blockSize u v w
  have hs : 0 < s * s := Nat.pos_of_ne_zero fun h => by simp [h] at ht'
  have h1 : t / (s * s) < paramCount α ζ + paramCount α′ ζ + 1 :=
    Nat.div_lt_of_lt_mul (by rwa [mul_comm] at ht')
  have h2 : t % (s * s) / s < s := Nat.div_lt_of_lt_mul (Nat.mod_lt _ hs)
  have h3 : t % (s * s) % s < s := Nat.mod_lt _ (Nat.pos_of_mul_pos_left hs)
  rw [FPNormRank.yAt, dite_eq_left ⟨h1, h2, h3⟩, Function.comp_apply, blockCoeffs, submatrix_apply,
    rowSquarePencil_eq_bit u v w hy (by omega) (F.K c) hNeg _ (fun q => ancPos Y q) hRead,
    letterNumber_enum u v w]
  by_cases hbit : coefficientBit Y 0 (t % (s * s) / s) (t % (s * s) % s)
      (ancPos Y (t % (s * s) / s - changeCount Y)) (t / (s * s))
  · rw [ite_eq_left hbit, ite_eq_left hbit, F.one_eq]
  · rw [ite_eq_right hbit, ite_eq_right hbit, F.zero_eq]

/-- The rows `ρ_p` of the pencil, for the lower positions in order. -/
noncomputable def blockRowList (K : Type) [Field K] : List (Fin (blockSize u v w) → K) :=
  List.ofFn fun q : Fin (numLower n) => fun i =>
    anchorRow α α′ ζ (lowerNumber n q) (rowIdx u v w i)

end Counting.AnchorBlock
