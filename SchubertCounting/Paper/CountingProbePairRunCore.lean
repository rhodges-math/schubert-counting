module

public import SchubertCounting.Paper.CountingProbePairRunChain
public import SchubertCounting.Paper.CountingProbePairRunPair

/-!
# The answers of the algorithm (proof of Theorem 6.12)

At the probe tuples `S_X`, `S_Y` of the tuples of Construction 7.36 and every positive multiple
`h` of `h_0`, the answer the algorithm returns for the block `(r, c)` (`probePairAnswer`: `+∞`
for a zero block of `A_0(S_X, S_Y)⁻¹`, else the order stored by `tblRun`) is
`min_{i,j} ord_π([A_a(𝖷, 𝖸)⁻¹_{r,c}]_{ij})`, and `A_0(S_X, S_Y)` is invertible exactly when
`A_a(𝖷, 𝖸)` is. The sizes of the tuples enter as variables `n_X = h_X`, `n_Y = h_Y`.

* `tupleCast`: a tuple of matrices of side `a n` as one of side `a n'` for `n = n'`.
* `abs_wordInt_lt`: a word of length `W` stands for an integer of absolute value `< 2^W`.
* `tupleSize_pos`: the tuples of Construction 7.36 have positive size.
* `answer_core`: the answers at the probe tuples.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields FixedJoin BitStep Preserve
  ScalarBlocks

noncomputable section

/-- A tuple of matrices of side `a n` read as a tuple of side `a n'`, for `n = n'`. -/
def tupleCast {R : Type*} {m a n n' : ℕ} (h : n = n')
    (T : Fin m → Matrix (Fin (a * n)) (Fin (a * n)) R) :
    Fin m → Matrix (Fin (a * n')) (Fin (a * n')) R :=
  h ▸ T

/-- The cast tuple is the tuple, up to the size. -/
theorem tupleCast_heq {R : Type*} {m a n n' : ℕ} (h : n = n')
    (T : Fin m → Matrix (Fin (a * n)) (Fin (a * n)) R) : HEq (tupleCast h T) T := by
  subst h
  rfl

/-- The code of the cast tuple is the code of the tuple. -/
theorem subCode_tupleCast (F : FieldCode) (z : List Bool) {m a n n' : ℕ} (h : n = n')
    (T : Fin m → Matrix (Fin (a * n)) (Fin (a * n)) (F.K z)) :
    FPNormRank.subCode F z m (a * n') (tupleCast h T) = FPNormRank.subCode F z m (a * n) T := by
  subst h
  rfl

private theorem binValLE_pos : ∀ x : List Bool, true ∈ x → 0 < binValLE x
  | [], h => absurd h List.not_mem_nil
  | b :: x, h => by
    rw [binValLE_cons]
    cases b
    · have := binValLE_pos x (by simpa using h)
      simp only [Bool.toNat_false]
      omega
    · simp

/-- **A word of length `W` stands for an integer of absolute value less than `2^W`.** -/
theorem abs_wordInt_lt (x : List Bool) : |wordInt x| < 2 ^ x.length := by
  have h := Nat.fromBitsLE_lt_pow_length x
  rw [← Complexity.binValLE_eq_fromBitsLE] at h
  have h' : (binValLE x : ℤ) < 2 ^ x.length := by exact_mod_cast h
  unfold wordInt
  split_ifs with hm
  · have hmem : true ∈ x := by
      unfold msb at hm
      cases hx : x[x.length - 1]? with
      | none => rw [hx] at hm; exact absurd hm (by decide)
      | some v =>
        rw [hx, Option.getD_some] at hm
        exact hm ▸ List.mem_of_getElem? hx
    have h1 : (1 : ℤ) ≤ binValLE x := by exact_mod_cast binValLE_pos x hmem
    rw [abs_lt]
    constructor <;> linarith
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact h'

/-- **The tuples of Construction 7.36 have positive size** `h_* > 0`. -/
theorem tupleSize_pos (Q : FoldedTupleShape) (z : List Bool) : 0 < Q.tupleSize z := by
  unfold FoldedTupleShape.tupleSize FoldedTupleShape.totalDegree FoldedTupleShape.cycle
    FoldedTupleShape.orbit foldedCycle foldedOrbitCount
  exact Nat.mul_pos (by positivity)
    (Nat.mul_pos (by positivity) (foldedBinaryWorkingDegree_pos _ _ _))

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {F L M F' L' M' : Type} [Field F]
  [Field L] [Field M] [Field F'] [Field L'] [Field M'] [Algebra K F] [Algebra K M] [Algebra F L]
  [Algebra F M] [Algebra L M] [Algebra K F'] [Algebra K M'] [Algebra F' L'] [Algebra F' M']
  [Algebra L' M'] [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] [IsScalarTower K F M]
  [Fintype F'] [Finite L'] [Finite M'] [IsScalarTower F' L' M'] [IsScalarTower K F' M']

/-- **The answers at the probe tuples** (proof of Theorem 6.12). Let `T_X = UX.tuple` (size
`n_X`) and `T_Y = UY.tuple` (size `n_Y`) be the tuples of Construction 7.36, `S_X`, `S_Y` their
probe tuples at the basis index `0`, `h > 0` a multiple of `h_0`, `t ≤ s`, and let every
`|a_i| < 2^W`. Then `A_a(𝖷, 𝖸)` is invertible exactly when `A_0(S_X, S_Y)` is, and then the
answer of the algorithm for the block `(r, c)`, with `b = ps`, is
`min_{i,j} ord_π([A_a(𝖷, 𝖸)⁻¹_{r,c}]_{ij})`. -/
theorem answer_core {s mF mG h t nX nY : ℕ} (UX : UniSquareData K F L M s mF)
    (UY : UniSquareData K F' L' M' (2 * budget UX) mG) (hh : 0 < h) (hdiv : pairH0 UX UY ∣ h)
    (hts : t ≤ s) (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (hnX : UX.size = nX) (hnY : UY.size = nY)
    (SX : Fin mF → Matrix (Fin ((mF + 2) * nX)) (Fin ((mF + 2) * nX)) K)
    (SY : Fin mG → Matrix (Fin ((mG + 2) * nY)) (Fin ((mG + 2) * nY)) K)
    (hSX : HEq SX (probeTuple UX.tuple ⟨0, UniSquareData.size_pos' UX⟩))
    (hSY : HEq SY (probeTuple UY.tuple ⟨0, UniSquareData.size_pos' UY⟩)) (W : ℕ)
    (aX aY : ℕ → ℤ) (ha : ∀ l, |runCosts (mF := mF) (mG := mG) aX aY l| < (2 : ℤ) ^ W) :
    (IsUnit (scalarOrdinarySquare C (runCosts aX aY) h h) ↔ IsUnit (initMat C SX SY)) ∧
    (IsUnit (initMat C SX SY) → ∀ r c : Fin t,
      probePairAnswer nX nY ((mF + 2) * nX * s) W SX SY aX aY (initMat C SX SY) r c =
        blockMinOrder (Ring.inverse (scalarOrdinarySquare C (runCosts aX aY) h h)) r c) := by
  subst hnX hnY
  obtain rfl := eq_of_heq hSX
  obtain rfl := eq_of_heq hSY
  rw [initMat_eq_pairMat0]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hU : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] {R : Type} [Ring R]
        (A : Matrix ι ι R), IsUnit A := fun A => isUnit_of_subsingleton A
    exact ⟨⟨fun _ => hU _, fun _ => hU _⟩, fun _ r => r.elim0⟩
  obtain ⟨h1, h2⟩ := pair_answers UX UY hh hdiv ⟨0, UniSquareData.size_pos' UX⟩
    ⟨0, UniSquareData.size_pos' UY⟩ ht hts C (runCosts aX aY) ha
  refine ⟨h1, fun hU r c => ?_⟩
  obtain ⟨hz, hnz⟩ := h2 hU r c
  unfold probePairAnswer
  rw [initBlock_eq]
  split_ifs with hB
  · exact (hz hB).symm
  · have hb : 0 < budget UX :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (UniSquareData.size_pos' UX)) (by omega)
    have hP0 := (isUnit_pairPencil_zero C _ _).mpr hU
    have hT0 : IsTable (6 * budget UX) (initTable (pqBlock (Ring.inverse
        (pairMat0 C (probeX UX ⟨0, UniSquareData.size_pos' UX⟩)
          (probeY UY ⟨0, UniSquareData.size_pos' UY⟩))) r c) (6 * budget UX))
        (runBlock C 0 (probeX UX ⟨0, UniSquareData.size_pos' UX⟩)
          (probeY UY ⟨0, UniSquareData.size_pos' UY⟩) r c) := by
      rw [runBlock, pqBlock_zero C _ _ hU]
      exact isTable_init hB _
    obtain ⟨T', hR', he⟩ := tblRun_runRel C _ _ (UniSquareData.size_pos' UX)
      (UniSquareData.size_pos' UY) (budget UX)
      (yUpdates_uni UX UY hh hdiv ⟨0, _⟩ ⟨0, _⟩ ht hts C)
      (xUpdates_uni UX UY hh hdiv ⟨0, _⟩ ⟨0, _⟩ ht hts C) hb hP0 hT0 aX aY ha
    rw [(hnz hB).2 T' hR']
    exact congrArg _ he

end

end Counting.ProbePair
