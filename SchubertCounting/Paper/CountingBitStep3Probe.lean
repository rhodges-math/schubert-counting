module

public import SchubertCounting.Paper.CountingBitStepSetup

/-! # Construction 8.12: the probe tuple, (8.18) and invertibility at the probe tuple

For a tuple `T = (T_1, …, T_{m_*})` of `n × n` matrices over `K` and a basis index `e`, the probe
tuple `S = probeTuple T e` has size `p = (m_* + 2) n`. Its matrices are partitioned into blocks
of size `n` indexed by `0, …, m_* + 1` (block `j` holds the indices `j n, …, j n + n - 1`):
`T_i` in every diagonal block, `E_{ee}` in block `(0, i)`, `T_i E_{ee}` in block `(0, m_* + 1)`,
and zero elsewhere (`probeBlock`).

* `probe_slices`: **(8.18)**, `Π^T A(S) Π = [∑_i A_i ⊗ (S_i)_{j,k}]_{j,k}` for the permutation
  `Π = probeEquiv` and the blocks `(S_i)_{j,k} = optBlock T e i j k` (`S_0 = Id_p`).
* `probe_pairBlock`: the diagonal blocks are `A(T)` and all off-diagonal blocks outside block
  row `0` vanish.
* `probe_isUnit_iff`: `A(S)` is invertible exactly when `A(T)` is (first part of Lemma 8.16);
  `probe_inverse`: the inverse of `Π^T A(S) Π` is `probeInv`, with diagonal blocks `A(T)⁻¹`
  and block `(0, k)` equal to `-A(T)⁻¹ X_k A(T)⁻¹` for the block `X_k` of `Π^T A(S) Π`.
* `outMat_single_apply`: the output for `η_r = e_r^T`, `η_c = e_c` is the block
  `A(S)⁻¹_{r,c}` of (8.2).
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

section Blocks

variable {β ι R : Type*}

/-- Block `(j, k)` of a matrix indexed by pairs (block index, index inside a block). -/
def pairBlock (M : Matrix (β × ι) (β × ι) R) (j k : β) : Matrix ι ι R :=
  Matrix.of fun x y => M (j, x) (k, y)

/-- Matrices with the same blocks are equal. -/
theorem eq_of_pairBlock {M N : Matrix (β × ι) (β × ι) R}
    (h : ∀ j k, pairBlock M j k = pairBlock N j k) : M = N :=
  Matrix.ext fun x y => congrFun (congrFun (h x.1 y.1) x.2) y.2

/-- Blocks of a product: `(M N)_{j,k} = ∑_l M_{j,l} N_{l,k}`. -/
theorem pairBlock_mul [Fintype β] [Fintype ι] [NonUnitalNonAssocSemiring R]
    (M N : Matrix (β × ι) (β × ι) R) (j k : β) :
    pairBlock (M * N) j k = ∑ l, pairBlock M j l * pairBlock N l k := by
  refine Matrix.ext fun x y => ?_
  simp [pairBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- The blocks of the identity. -/
theorem pairBlock_one [DecidableEq β] [DecidableEq ι] [Zero R] [One R] (j k : β) :
    pairBlock (1 : Matrix (β × ι) (β × ι) R) j k = if j = k then 1 else 0 := by
  refine Matrix.ext fun x y => ?_
  by_cases h : j = k
  · subst h
    simp [pairBlock, Matrix.one_apply]
  · simp [pairBlock, h]

end Blocks

variable {K : Type*} [Field K] {m n : ℕ}

section Index

/-- The block index of the letter `i` in Construction 8.12 (the letters are numbered
`1, …, m_*`; block `0` is the probe row and block `m_* + 1` the last block). -/
def probeCol (i : Fin m) : Fin (m + 2) := i.succ.castSucc

/-- The letter `i` sits in block `i + 1`. -/
theorem val_probeCol (i : Fin m) : (probeCol i : ℕ) = i + 1 := by
  simp [probeCol]

/-- A letter block is not the probe row block `0`. -/
theorem probeCol_ne_zero (i : Fin m) : probeCol i ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [val_probeCol] at this
  simp at this

/-- The probe row block `0` is not a letter block. -/
theorem zero_ne_probeCol (i : Fin m) : (0 : Fin (m + 2)) ≠ probeCol i :=
  (probeCol_ne_zero i).symm

/-- A letter block is not the last block. -/
theorem probeCol_ne_last (i : Fin m) : probeCol i ≠ Fin.last (m + 1) := by
  intro h
  have := congrArg Fin.val h
  rw [val_probeCol, Fin.val_last] at this
  omega

/-- The last block is not a letter block. -/
theorem last_ne_probeCol (i : Fin m) : Fin.last (m + 1) ≠ probeCol i :=
  (probeCol_ne_last i).symm

/-- Distinct letters sit in distinct blocks. -/
theorem probeCol_inj {i i' : Fin m} : probeCol i = probeCol i' ↔ i = i' := by
  simp [probeCol]

/-- The last block is not block `0`. -/
theorem last_ne_zero' : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := by
  intro h
  have := congrArg Fin.val h
  simp at this

/-- Block `0` is not the last block. -/
theorem zero_ne_last' : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) :=
  last_ne_zero'.symm

end Index

section Construction

/-- **Construction 8.12**, block `(j, k)` of `S_i`: `T_i` on the diagonal, `E_{ee}` in block
`(0, i)`, `T_i E_{ee}` in block `(0, m_* + 1)` and zero elsewhere. -/
def probeBlock (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) (i : Fin m)
    (j k : Fin (m + 2)) : Matrix (Fin n) (Fin n) K :=
  if j = k then T i
  else if j = 0 ∧ k = probeCol i then Matrix.single e e 1
  else if j = 0 ∧ k = Fin.last (m + 1) then T i * Matrix.single e e 1 else 0

/-- **Construction 8.12.** The probe tuple `S = (S_1, …, S_{m_*})` of `p × p` matrices over `K`,
`p = (m_* + 2) n`: block `j` of size `n` holds the indices `j n, …, j n + n - 1`, and block
`(j, k)` of `S_i` is `probeBlock T e i j k` (the basis column `e_1` of the text is the basis
column `e`, so `E_{11}` is `E_{ee}`). -/
def probeTuple (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) :
    Fin m → Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K :=
  fun i => Matrix.of fun x y =>
    probeBlock T e i (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1
      (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2

/-- Block `(j, k)` of size `n` of a matrix of size `(m + 2) n`. -/
def probeBlk {R : Type*} (X : Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) R)
    (j k : Fin (m + 2)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun x y => X (finProdFinEquiv (j, x)) (finProdFinEquiv (k, y))

/-- The blocks of the probe matrices are those of Construction 8.12. -/
theorem probeBlk_probeTuple (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) (i : Fin m)
    (j k : Fin (m + 2)) : probeBlk (probeTuple T e i) j k = probeBlock T e i j k := by
  refine Matrix.ext fun x y => ?_
  simp only [probeBlk, probeTuple, Matrix.of_apply, Equiv.symm_apply_apply]

/-- The blocks `(S_i)_{j,k}` for `0 ≤ i ≤ m_*`, with `S_0 = Id_p` (`none` is the index `0`). -/
def optBlock (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) :
    Option (Fin m) → Fin (m + 2) → Fin (m + 2) → Matrix (Fin n) (Fin n) K
  | none, j, k => if j = k then 1 else 0
  | some i, j, k => probeBlock T e i j k

/-- The blocks of `S_i`, including `S_0 = Id_p`. -/
theorem probeBlk_optLetter (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n)
    (i : Option (Fin m)) (j k : Fin (m + 2)) :
    probeBlk (optLetter (probeTuple T e) i) j k = optBlock T e i j k := by
  cases i with
  | none =>
    refine Matrix.ext fun x y => ?_
    by_cases h : j = k
    · subst h
      simp [probeBlk, optBlock, optLetter, Matrix.one_apply]
    · simp [probeBlk, optBlock, optLetter, h]
  | some i => exact probeBlk_probeTuple T e i j k

/-- The diagonal blocks of `S_i` are `T_i` (and `Id_n` for `S_0`). -/
theorem optBlock_diag (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) (i : Option (Fin m))
    (j : Fin (m + 2)) : optBlock T e i j j = optLetter T i := by
  cases i <;> simp [optBlock, probeBlock, optLetter]

/-- Off the diagonal, the blocks outside block row `0` vanish. -/
theorem optBlock_off (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) (i : Option (Fin m))
    {j k : Fin (m + 2)} (hj : j ≠ 0) (hjk : j ≠ k) : optBlock T e i j k = 0 := by
  cases i <;> simp [optBlock, probeBlock, hj, hjk]

/-- Block `(0, i)` of the `S_l` is `E_{ee}` for `l = i` and zero otherwise. -/
theorem optBlock_probeCol (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) (i : Fin m) :
    (fun l => optBlock T e l 0 (probeCol i)) = individual (K := K) (some i) e := by
  funext l
  cases l with
  | none => simp [optBlock, individual, zero_ne_probeCol]
  | some l =>
    by_cases h : l = i
    · subst h
      simp [optBlock, probeBlock, individual, zero_ne_probeCol]
    · have h' : probeCol i ≠ probeCol l := fun h'' => h (probeCol_inj.mp h'').symm
      simp [optBlock, probeBlock, individual, zero_ne_probeCol, h, h', probeCol_ne_last]

/-- Block `(0, m_* + 1)` of `S_l` is `T_l E_{ee}`, and zero for `S_0`. -/
theorem optBlock_last (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) :
    (fun l => optBlock T e l 0 (Fin.last (m + 1))) = simultaneous T e := by
  funext l
  cases l with
  | none => simp [optBlock, simultaneous]
  | some l => simp [optBlock, probeBlock, simultaneous, last_ne_probeCol]

end Construction

section Slices

variable {E : Type*} [DivisionRing E] [Algebra K E] {a : ℕ}

/-- The permutation `Π` of (8.18): `(j, (u, x)) ↦ (u, j n + x)`; its columns are those of
`Id_a ⊗ ι_j` for the block columns `ι_j` of `Id_p`. -/
def probeEquiv (a m n : ℕ) : Fin (m + 2) × (Fin a × Fin n) ≃ Fin a × Fin ((m + 2) * n) where
  toFun x := (x.2.1, finProdFinEquiv (x.1, x.2.2))
  invFun y := ((finProdFinEquiv.symm y.2).1, (y.1, (finProdFinEquiv.symm y.2).2))
  left_inv x := by simp only [Equiv.symm_apply_apply]
  right_inv y := by simp only [Prod.mk.eta, Equiv.apply_symm_apply]

/-- **(8.18)** `Π^T A(S) Π = [∑_{i=0}^{m_*} A_i ⊗ (S_i)_{j,k}]_{0 ≤ j,k ≤ m_*+1}`. -/
theorem probe_slices (A : Option (Fin m) → Matrix (Fin a) (Fin a) E)
    (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) :
    (tensMat A (optLetter (probeTuple T e))).submatrix (probeEquiv a m n) (probeEquiv a m n) =
      Matrix.of fun x y => tensMat A (fun i => optBlock T e i x.1 y.1) x.2 y.2 := by
  refine Matrix.ext fun x y => ?_
  simp only [submatrix_apply, of_apply, tensMat, probeEquiv, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← probeBlk_optLetter]
  rfl

/-- The block `X_k = ∑_i A_i ⊗ (S_i)_{0,k}` in block row `0` of (8.18). -/
def probeRowBlock (A : Option (Fin m) → Matrix (Fin a) (Fin a) E)
    (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) (k : Fin (m + 2)) :
    Matrix (Fin a × Fin n) (Fin a × Fin n) E :=
  tensMat A fun i => optBlock T e i 0 k

private theorem tensMat_zero' (A : Option (Fin m) → Matrix (Fin a) (Fin a) E) :
    tensMat A (fun _ => (0 : Matrix (Fin n) (Fin n) K)) = 0 := by
  refine Matrix.ext fun x y => ?_
  simp [tensMat]

/-- By (8.18), every diagonal block of `Π^T A(S) Π` is `A(T)`, block `(0, k)` is `X_k`, and all
off-diagonal blocks outside block row `0` vanish. -/
theorem probe_pairBlock (A : Option (Fin m) → Matrix (Fin a) (Fin a) E)
    (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) (j k : Fin (m + 2)) :
    pairBlock ((tensMat A (optLetter (probeTuple T e))).submatrix (probeEquiv a m n)
      (probeEquiv a m n)) j k =
      if j = k then tensMat A (optLetter T) else if j = 0 then probeRowBlock A T e k else 0 := by
  rw [probe_slices]
  change tensMat A (fun i => optBlock T e i j k) = _
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true, optBlock_diag]
  · by_cases hj : j = 0
    · subst hj
      simp only [hjk, ite_false, ite_true, probeRowBlock]
    · simp only [hjk, hj, ite_false, optBlock_off T e _ hj hjk, tensMat_zero']

/-- The block upper triangular inverse of (8.18): diagonal blocks `V = A(T)⁻¹`, block `(0, k)`
equal to `-V X_k V` for `k ≠ 0`, and zero elsewhere. -/
def probeInv (V : Matrix (Fin a × Fin n) (Fin a × Fin n) E)
    (X : Fin (m + 2) → Matrix (Fin a × Fin n) (Fin a × Fin n) E) :
    Matrix (Fin (m + 2) × (Fin a × Fin n)) (Fin (m + 2) × (Fin a × Fin n)) E :=
  Matrix.of fun x y => (if x.1 = y.1 then V else if x.1 = 0 then -(V * X y.1 * V) else 0) x.2 y.2

private theorem sum_succ_row (X : Fin (m + 2) → Matrix (Fin a × Fin n) (Fin a × Fin n) E)
    (V : Matrix (Fin a × Fin n) (Fin a × Fin n) E) (k : Fin (m + 2)) :
    (∑ l : Fin (m + 1), X l.succ * (if l.succ = k then V else 0)) =
      if k = 0 then 0 else X k * V := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Fin.succ_ne_zero]
  · simp [Fin.succ_ne_zero, Fin.succ_inj, mul_ite]

/-- `Π^T A(S) Π` times `probeInv` is the identity when `V` is a right inverse of `A(T)`. -/
theorem probe_mul_probeInv (A : Option (Fin m) → Matrix (Fin a) (Fin a) E)
    (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n)
    {V : Matrix (Fin a × Fin n) (Fin a × Fin n) E} (hV : tensMat A (optLetter T) * V = 1) :
    (tensMat A (optLetter (probeTuple T e))).submatrix (probeEquiv a m n) (probeEquiv a m n) *
      probeInv V (probeRowBlock A T e) = 1 := by
  refine eq_of_pairBlock fun j k => ?_
  rw [pairBlock_mul, pairBlock_one, Fin.sum_univ_succ]
  simp only [probe_pairBlock]
  change _ * (if (0 : Fin (m + 2)) = k then V else if (0 : Fin (m + 2)) = 0 then
      -(V * probeRowBlock A T e k * V) else 0) + ∑ l : Fin (m + 1), _ *
      (if l.succ = k then V else if l.succ = 0 then -(V * probeRowBlock A T e k * V) else 0) = _
  simp only [Fin.succ_ne_zero, ite_false, ite_true]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [ite_true, (Fin.succ_ne_zero _).symm, ite_false]
    rw [sum_succ_row]
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [hV]
    · simp only [(Fin.succ_ne_zero k).symm, Fin.succ_ne_zero, ite_false, Matrix.mul_neg,
        ← Matrix.mul_assoc, hV, Matrix.one_mul, neg_add_cancel]
  · simp only [Fin.succ_ne_zero, ite_false, Matrix.zero_mul, zero_add, Fin.succ_inj]
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
    by_cases hjk : j.succ = k
    · simp [hjk, hV]
    · simp [hjk]

/-- **Lemma 8.16**, first part: `A(S)` is invertible exactly when `A(T)` is, for every affine
linear pencil `A` over a division ring containing `K`. -/
theorem probe_isUnit_iff (A : Option (Fin m) → Matrix (Fin a) (Fin a) E)
    (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) :
    IsUnit (tensMat A (optLetter (probeTuple T e))) ↔ IsUnit (tensMat A (optLetter T)) := by
  let σ := probeEquiv a m n
  let M := (tensMat A (optLetter (probeTuple T e))).submatrix σ σ
  have hM : tensMat A (optLetter (probeTuple T e)) = M.submatrix σ.symm σ.symm := by
    simp [M, Matrix.submatrix_submatrix]
  constructor
  · rintro ⟨w, hw⟩
    have h1 : M * (w⁻¹).val.submatrix σ σ = 1 := by
      rw [Matrix.submatrix_mul_equiv, ← hw, w.mul_inv, Matrix.submatrix_one_equiv]
    have h2 := congrArg (fun Z => pairBlock Z (Fin.last (m + 1)) (Fin.last (m + 1))) h1
    simp only [pairBlock_mul, pairBlock_one, ite_true] at h2
    simp only [M, σ, probe_pairBlock, last_ne_zero', ite_false, ite_mul, Matrix.zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h2
    exact ⟨⟨_, _, h2, Counting.mul_eq_one_comm_of_divisionRing h2⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have h1 := probe_mul_probeInv A T e (V := (u⁻¹).val) (by rw [← hu, u.mul_inv])
    have h2 : tensMat A (optLetter (probeTuple T e)) *
        (probeInv (u⁻¹).val (probeRowBlock A T e)).submatrix σ.symm σ.symm = 1 := by
      rw [hM, Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
    exact ⟨⟨_, _, h2, Counting.mul_eq_one_comm_of_divisionRing h2⟩, rfl⟩

/-- The inverse of `A(S)` is `Π probeInv Π^T` when `A(T)` is invertible. -/
theorem probe_inverse (A : Option (Fin m) → Matrix (Fin a) (Fin a) E)
    (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n)
    (hT : IsUnit (tensMat A (optLetter T))) :
    (Ring.inverse (tensMat A (optLetter (probeTuple T e)))).submatrix (probeEquiv a m n)
      (probeEquiv a m n) =
      probeInv (Ring.inverse (tensMat A (optLetter T))) (probeRowBlock A T e) := by
  let σ := probeEquiv a m n
  have hV : tensMat A (optLetter T) * Ring.inverse (tensMat A (optLetter T)) = 1 :=
    Ring.mul_inverse_cancel _ hT
  have h1 := probe_mul_probeInv A T e hV
  set N := probeInv (Ring.inverse (tensMat A (optLetter T))) (probeRowBlock A T e)
  have hM : tensMat A (optLetter (probeTuple T e)) =
      ((tensMat A (optLetter (probeTuple T e))).submatrix σ σ).submatrix σ.symm σ.symm := by
    simp [Matrix.submatrix_submatrix]
  have h2 : tensMat A (optLetter (probeTuple T e)) * N.submatrix σ.symm σ.symm = 1 := by
    rw [hM, Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
  let w : (Matrix (Fin a × Fin ((m + 2) * n)) (Fin a × Fin ((m + 2) * n)) E)ˣ :=
    ⟨_, _, h2, Counting.mul_eq_one_comm_of_divisionRing h2⟩
  have hw : Ring.inverse (tensMat A (optLetter (probeTuple T e))) = N.submatrix σ.symm σ.symm :=
    Ring.inverse_unit w
  rw [hw, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]

end Slices

section Output

variable {S : Type*} [DivisionRing S] {a p : ℕ}

/-- **(8.2)** For `η_r = e_r^T` and `η_c = e_c` the output `f = (Id ⊗ η_r) M⁻¹ (Id ⊗ η_c)` is
the block `M⁻¹_{r,c}`. -/
theorem outMat_single_apply (M : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S))
    (r c : Fin a) (x y : Fin p) :
    outMat M (Pi.single r 1) (Pi.single c 1) x y = Ring.inverse M (r, x) (c, y) := by
  simp [outMat, repeatRow, repeatCol, Matrix.mul_apply, Fintype.sum_prod_type, Pi.single_apply,
    ite_mul, mul_ite]

end Output

end

end Counting.BitStep
