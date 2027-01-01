module

public import SchubertCounting.Paper.CountingAnchorBasisCode
public import SchubertCounting.Paper.CountingPrimeCostOrder
public import SchubertCounting.Paper.CountingAnchorPencilCode

/-!
# Theorem 6.16 for a strictly Monge basis given in binary

Theorem 6.16 takes the strictly Monge basis `ω` of `ℚ^N` as an input, with its rational
coordinates in binary (`basisCode`), and decides consistency in polynomial time in the bit
length of `w`, `L` and `ω`.

* `DecidesConsistencyBasis`, `ConsistencyBasisInP`: Theorem 6.16 on these codes.
* `AnchorBasis.stdCode`: the code of the basis (6.18), written in polynomial time from the code
  of the triple (`stdCode_eq`).
* `consistencyInP_of_basis`: Theorem 6.16 for the basis (6.18) (`ConsistencyInP`) follows.
-/

@[expose] public section

namespace Counting

open Complexity Encodings BruhatIntervals.TypeA LinearProgramming PrimeChart VecVer

/-- A language decides consistency for every strictly Monge basis: on the codes of a balanced
triple `(u, v; w)` with `u ≤ w` and `v ≤ w`, of a partition `j` and a matrix `𝓔`, and of a
linearly independent strictly Monge family `ω` of vectors of `ℚ^N`, it accepts exactly when
`(j, 𝓔)` is a label of `w` consistent for `ω`. -/
def DecidesConsistencyBasis (test : Language) : Prop :=
  ∀ (n : ℕ) (u v w : Equiv.Perm (Fin n)), 0 < n →
    (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v →
    (permutationCoxeterSystem n).BruhatLE u w → (permutationCoxeterSystem n).BruhatLE v w →
    ∀ j : LowerPos n → LowerPos n, (∀ e, j e ≤ e) → (∀ e, j (j e) = j e) →
    ∀ E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
      (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ,
    ∀ ω : LowerPos n → Fin (numLower n) → ℚ, LinearIndependent ℚ ω → IsStrictMonge ω →
      (pair (pair (tripleCode u v w) (labelCode j E)) (basisCode ω) ∈ test ↔
        Label.ofData j E ∈ consistentLabels (Fin.revPerm * u) (Fin.revPerm * v)
          (Fin.revPerm * w) ω)

/-- **Theorem 6.16**: a deterministic polynomial-time procedure decides, for a strictly Monge
basis `ω` given by its rational coordinates in binary, whether a label of a balanced triple is
consistent for `ω`, in polynomial time in the bit length of `w`, `L` and `ω`. -/
def ConsistencyBasisInP : Prop :=
  ∃ test : Language, test ∈ P ∧ DecidesConsistencyBasis test

namespace AnchorBasis

/-- The integers of the code of the basis (6.18), read from the code of a triple: the digit of
coordinate `⌊k/2⌋ mod N` of the position with number `⌊k/2⌋ / N` (`k` even), or the
denominator `1` (`k` odd). -/
noncomputable def stdEntry (y : List Bool) (k : ℕ) : ℤ :=
  if k % 2 = 0 then
    (stdDigit (AnchorPencil.primeOf y) (k / 2 / numLower (nOf (AnchorPencil.primeOf y)))
      (k / 2 % numLower (nOf (AnchorPencil.primeOf y))) : ℤ)
  else 1

/-- **The code of the basis (6.18)**, written from the code of a triple: width `2`, then the
digits and the denominators `1`. -/
noncomputable def stdCode (y : List Bool) : List Bool :=
  List.replicate 2 true ++ false ::
    (List.range (2 * (numLower (nOf (AnchorPencil.primeOf y)) *
      numLower (nOf (AnchorPencil.primeOf y))))).flatMap fun k => word 2 (stdEntry y k)

/-- The code of the basis (6.18) is computed in polynomial time. -/
theorem stdCode_mem_FP : stdCode ∈ FP := by
  have hY := AnchorPencil.primeOf_mem_FP
  have hN : UnaryFn fun y => numLower (nOf (AnchorPencil.primeOf y)) :=
    numLower_unary (nOf_unary hY)
  have hK : UnaryFn fun q => (pairSnd q).length / 2 := UnaryFn.index.div (UnaryFn.const 2)
  have hD : UnaryFn fun q => stdDigit (AnchorPencil.primeOf (pairFst q))
      ((pairSnd q).length / 2 / numLower (nOf (AnchorPencil.primeOf (pairFst q))))
      ((pairSnd q).length / 2 % numLower (nOf (AnchorPencil.primeOf (pairFst q)))) :=
    stdDigit_unary (mem_FP_comp pairFst_mem_FP hY) (hK.div hN.lift) (hK.mod hN.lift)
  have hP : FPPred fun q : List Bool => (pairSnd q).length % 2 = 0 :=
    FPPred.eq (UnaryFn.index.mod (UnaryFn.const 2)) (UnaryFn.const 0)
  have hE : WordFn (fun _ => 2) fun q => stdEntry (pairFst q) (pairSnd q).length :=
    WordFn.ite hP (WordFn.ofNat (UnaryFn.const 2) hD) (WordFn.const (UnaryFn.const 2) 1)
  have hL : (fun y => (List.range (2 * (numLower (nOf (AnchorPencil.primeOf y)) *
      numLower (nOf (AnchorPencil.primeOf y))))).flatMap fun k => word 2 (stdEntry y k)) ∈ FP :=
    flatMap_range_mem_FP' (e := fun y k => word 2 (stdEntry y k))
      ((UnaryFn.const 2).mul (hN.mul hN)) hE.mem_FP
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP [true, true, false]) hL)
    fun y => ?_
  rw [stdCode]
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]

private theorem flatMap_range_congr {f g : ℕ → List Bool} {m : ℕ} (h : ∀ k < m, f k = g k) :
    (List.range m).flatMap f = (List.range m).flatMap g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      ih fun k hk => h k (by omega), List.flatMap_singleton, List.flatMap_singleton,
      h m (by omega)]

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (hn : 0 < n) (j : LowerPos n → LowerPos n)
  {d : ℕ} (E : Matrix (Fin d) (Fin d) ℤ)

local notation "y₀" => pair (tripleCode u v w) (labelCode j E)

private theorem primeOf_input : AnchorPencil.primeOf y₀ = primeIn u v w j E 0 := by
  simp only [AnchorPencil.primeOf, primeIn, List.replicate_zero]

include hn

private theorem nOf_input : nOf (AnchorPencil.primeOf y₀) = n := by
  rw [primeOf_input]
  exact nOf_of u v w (tripOf_primeIn u v w) hn

/-- The integers of the code of the basis (6.18) are those written from the code of the
triple. -/
theorem basisEntry_std {k : ℕ} (hk : k < 2 * (numLower n * numLower n)) :
    basisEntry (stdWeight (n := n)) k = stdEntry y₀ k := by
  have hk2 : k / 2 < numLower n * numLower n := by omega
  have hN := pos_of_lt_mul_self hk2
  set e : LowerPos n := (posIdx n).symm ⟨k / 2 / numLower n, Nat.div_lt_of_lt_mul hk2⟩
  set t : Fin (numLower n) := ⟨k / 2 % numLower n, Nat.mod_lt _ hN⟩
  have he : ((posIdx n e : Fin (numLower n)) : ℕ) = k / 2 / numLower n := by
    simp only [e, OrderIso.apply_symm_apply]
  have hs := stdDigit_of u v w (y := primeIn u v w j E 0) (tripOf_primeIn u v w) hn e t
  rw [he] at hs
  unfold basisEntry stdEntry
  rw [dite_eq_left_of_eq_true (eq_true hk2), primeOf_input, nOf_of u v w (tripOf_primeIn u v w) hn]
  split_ifs
  · change (stdWeight e t).num = _
    rw [← hs, Rat.num_natCast]
  · change ((stdWeight e t).den : ℤ) = 1
    rw [← hs, Rat.den_natCast, Nat.cast_one]

omit hn in
private theorem natAbs_stdEntry_le (k : ℕ) : (stdEntry y₀ k).natAbs ≤ 1 := by
  unfold stdEntry stdDigit
  split_ifs <;> simp

/-- **The code of the basis (6.18)** is written from the code of the triple; its width is `2`. -/
theorem stdCode_eq : stdCode y₀ = basisCode (stdWeight (n := n)) := by
  have hN : 0 < numLower n := (posIdx n ⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩).pos
  have h1 : 1 < 2 * (numLower n * numLower n) := by nlinarith
  have hsup : ((Finset.range (2 * (numLower n * numLower n))).sup fun k =>
      (basisEntry (stdWeight (n := n)) k).natAbs.size) = 1 := by
    refine le_antisymm (Finset.sup_le fun k hk => ?_) ?_
    · rw [basisEntry_std u v w hn j E (Finset.mem_range.1 hk)]
      exact Nat.size_le.2 (by have := natAbs_stdEntry_le u v w j E k; omega)
    · refine le_trans ?_ (Finset.le_sup (f := fun k =>
        (basisEntry (stdWeight (n := n)) k).natAbs.size) (Finset.mem_range.2 h1))
      rw [basisEntry_std u v w hn j E h1]
      simp [stdEntry]
  have hW : basisWidth (stdWeight (n := n)) = 2 := by rw [basisWidth, hsup]
  rw [stdCode, basisCode, hW, nOf_input u v w hn j E]
  exact congrArg (fun l => List.replicate 2 true ++ false :: l)
    (flatMap_range_congr fun k hk => by rw [basisEntry_std u v w hn j E hk])

end AnchorBasis

open AnchorBasis in
/-- **Theorem 6.16 for the basis (6.18).** Theorem 6.16 for every strictly Monge basis given in
binary gives the polynomial-time consistency test for the basis (6.18), since the code of (6.18) is
written in polynomial time from the code of the triple. -/
theorem consistencyInP_of_basis (h : ConsistencyBasisInP) : ConsistencyInP := by
  obtain ⟨test, hP, hdec⟩ := h
  have hF : (fun y => pair y (stdCode y)) ∈ FP := mem_FP_pair id_mem_FP stdCode_mem_FP
  refine ⟨{y | pair y (stdCode y) ∈ test}, RelativizedClasses.mem_P_of_fpPred
    (((RelativizedClasses.fpPred_of_mem_P hP).comp hF).of_iff fun _ => Iff.rfl), ?_⟩
  intro n u v w hn hbal hu hv j hj1 hj2 E
  change pair _ (stdCode _) ∈ test ↔ _
  rw [stdCode_eq u v w hn j E]
  exact hdec n u v w hn hbal hu hv j hj1 hj2 E stdWeight linearIndependent_stdWeight
    isStrictMonge_stdWeight

end Counting
