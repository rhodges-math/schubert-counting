module

public import SchubertCounting.Paper.CountingFPSkewRank
public import SchubertCounting.Paper.CountingRankNormAlgo

/-!
# The matrix `M(Y)` of the normalized-rank algorithm as one linear system

Let the entries of `C_f` (`f < e`) be given by linear systems `(Q_f, B_f, C_f)` with `m` states,
so that `C_f = C_f Q_f⁻¹ B_f` over `𝔻_K`. For a substitution `Y_f ∈ Mat_h(K)` the matrix
`M(Y) = ∑_f C_f ⊗ Y_f` is the output of one system: the square `diag(Q_f ⊗ I_h)`, the input map
`(B_f ⊗ Y_f)_f` and the output map `(C_f ⊗ I_h)_f` (sums, matrix products, inverses of square
outputs and Schur complements can all be described by adjoining unknowns). The
entries of `Y` are scalars, so they pass through the inverse of the square.

* `Counting.FPNormRank.tensSys`: the system, states `(f, s, a)` and inputs, outputs `(p, a)`
  numbered
  row-major;
* `Counting.FPNormRank.square_tensSys_mul`, `Counting.FPNormRank.mul_square_tensSys`: its square is
  invertible
  with inverse `diag(Q_f⁻¹ ⊗ I_h)`;
* `Counting.FPNormRank.rank_tensSys`: **the rank of its output is the rank of `M(Y)` over `𝔻_K`**.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix

section Reix

variable {k : Type*} [Field k] {g : ℕ} {m q p m' q' p' : Type*}

/-- A linear system with its states, inputs and outputs renamed along equivalences. -/
def reixSys (sys : LinSystem k (Fin g) m q p) (em : m' ≃ m) (eq : q' ≃ q) (ep : p' ≃ p) :
    LinSystem k (Fin g) m' q' p' :=
  ⟨sys.Q₀.submatrix em em, fun ℓ => (sys.Qℓ ℓ).submatrix em em, sys.B.submatrix em eq,
    sys.C.submatrix ep em⟩

variable (sys : LinSystem k (Fin g) m q p) (em : m' ≃ m) (eq : q' ≃ q) (ep : p' ≃ p)
  (a : Fin g → ℤ)

/-- The square of a renamed system. -/
theorem square_reixSys : (reixSys sys em eq ep).square a = (sys.square a).submatrix em em := by
  ext i j
  simp [reixSys, LinSystem.square, affMat]

/-- The input map of a renamed system. -/
theorem inMat_reixSys : (reixSys sys em eq ep).inMat a = (sys.inMat a).submatrix em eq := by
  ext i j
  simp [reixSys, LinSystem.inMat]

/-- The output map of a renamed system. -/
theorem outMat_reixSys : (reixSys sys em eq ep).outMat a = (sys.outMat a).submatrix ep em := by
  ext i j
  simp [reixSys, LinSystem.outMat]

end Reix

/-- Renaming rows and columns keeps the rank. -/
theorem rightRank_submatrix_equiv {R : Type*} [DivisionRing R] {m n a b : Type*} [Fintype n]
    [Fintype b] (A : Matrix m n R) (e₁ : a ≃ m) (e₂ : b ≃ n) :
    rightRank (A.submatrix e₁ e₂) = rightRank A := by
  refine le_antisymm (rightRank_submatrix_le _ _ _) ?_
  have h := rightRank_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm
  rwa [submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm, submatrix_id_id] at h

section Blk

variable {S : Type*} [Ring S] {e m h : ℕ}

/-- The block matrix `diag(A_f ⊗ I_h)` on the states `(f, s, a)`. -/
def blkDiag (A : Fin e → Matrix (Fin m) (Fin m) S) :
    Matrix (Fin e × Fin m × Fin h) (Fin e × Fin m × Fin h) S :=
  fun x y => if x.1 = y.1 ∧ x.2.2 = y.2.2 then A x.1 x.2.1 y.2.1 else 0

/-- Products of block matrices are taken block by block. -/
theorem blkDiag_mul (A B : Fin e → Matrix (Fin m) (Fin m) S) :
    (blkDiag (h := h) A) * blkDiag B = blkDiag fun f => A f * B f := by
  ext ⟨f, s, c⟩ ⟨f', s', c'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single f, Fintype.sum_prod_type,
    Finset.sum_comm, Finset.sum_eq_single c]
  · by_cases hfc : f = f' ∧ c = c' <;> simp [blkDiag, hfc, Matrix.mul_apply]
  · intro c'' _ hc
    exact Finset.sum_eq_zero fun s'' _ => by simp [blkDiag, Ne.symm hc]
  · simp
  · intro f'' _ hf
    exact Finset.sum_eq_zero fun x _ => by simp [blkDiag, Ne.symm hf]
  · simp

/-- The identity is the block matrix of identities. -/
theorem blkDiag_one : (blkDiag (h := h) fun _ : Fin e => (1 : Matrix (Fin m) (Fin m) S)) = 1 := by
  ext ⟨f, s, c⟩ ⟨f', s', c'⟩
  by_cases h1 : f = f' <;> by_cases h2 : s = s' <;> by_cases h3 : c = c' <;>
    simp [blkDiag, Matrix.one_apply, h1, h2, h3]

end Blk

section Tens

variable {K : Type*} [Field K] [DecidableEq K] {g e m n h : ℕ}

/-- **The system of `M(Y)` on product indices**: square `diag(Q_f ⊗ I_h)`, input map
`(B_f ⊗ Y_f)_f`, output map `(C_f ⊗ I_h)_f`. -/
def tensSysP (sys : Fin e → LinSystem K (Fin g) (Fin m) (Fin n) (Fin n))
    (Y : Fin e → Matrix (Fin h) (Fin h) K) :
    LinSystem K (Fin g) (Fin e × Fin m × Fin h) (Fin n × Fin h) (Fin n × Fin h) where
  Q₀ := fun x y => if x.1 = y.1 ∧ x.2.2 = y.2.2 then (sys x.1).Q₀ x.2.1 y.2.1 else 0
  Qℓ := fun ℓ x y => if x.1 = y.1 ∧ x.2.2 = y.2.2 then (sys x.1).Qℓ ℓ x.2.1 y.2.1 else 0
  B := fun x u => (sys x.1).B x.2.1 u.1 * Y x.1 x.2.2 u.2
  C := fun v y => if v.2 = y.2.2 then (sys y.1).C v.1 y.2.1 else 0

/-- The states `(f, s, a)` numbered row-major. -/
def stIdx (e m h : ℕ) : Fin (e * (m * h)) ≃ Fin e × Fin m × Fin h :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- The inputs and outputs `(p, a)` numbered row-major. -/
def ioIdx (n h : ℕ) : Fin (n * h) ≃ Fin n × Fin h := finProdFinEquiv.symm

/-- **The system of `M(Y)`**, indices numbered row-major. -/
def tensSys (sys : Fin e → LinSystem K (Fin g) (Fin m) (Fin n) (Fin n))
    (Y : Fin e → Matrix (Fin h) (Fin h) K) :
    LinSystem K (Fin g) (Fin (e * (m * h))) (Fin (n * h)) (Fin (n * h)) :=
  reixSys (tensSysP sys Y) (stIdx e m h) (ioIdx n h) (ioIdx n h)

variable (sys : Fin e → LinSystem K (Fin g) (Fin m) (Fin n) (Fin n))
  (Y : Fin e → Matrix (Fin h) (Fin h) K) (a : Fin g → ℤ)

omit [DecidableEq K] in
/-- The square of the product system is block diagonal. -/
theorem square_tensSysP : (tensSysP sys Y).square a = blkDiag fun f => (sys f).square a := by
  ext ⟨f, s, c⟩ ⟨f', s', c'⟩
  simp only [LinSystem.square, affMat, blkDiag, tensSysP]
  split_ifs
  · rfl
  · simp [affSeries]

omit [DecidableEq K] in
/-- Entries of the output map of the product system. -/
theorem outMat_tensSysP_apply (v : Fin n × Fin h) (y : Fin e × Fin m × Fin h) :
    (tensSysP sys Y).outMat a v y =
      if v.2 = y.2.2 then
        algebraMap K (SeriesField K (Fin g) a) ((sys y.1).C v.1 y.2.1) else 0 := by
  change algebraMap K _ (if v.2 = y.2.2 then (sys y.1).C v.1 y.2.1 else 0) = _
  split_ifs <;> simp

omit [DecidableEq K] in
/-- Entries of the input map of the product system. -/
theorem inMat_tensSysP_apply (x : Fin e × Fin m × Fin h) (u : Fin n × Fin h) :
    (tensSysP sys Y).inMat a x u = algebraMap K (SeriesField K (Fin g) a) ((sys x.1).B x.2.1 u.1) *
      algebraMap K (SeriesField K (Fin g) a) (Y x.1 x.2.2 u.2) :=
  map_mul (algebraMap K (SeriesField K (Fin g) a)) _ _

omit [DecidableEq K] in
/-- One factor of the output: `(C_f ⊗ I) diag(Q_f⁻¹ ⊗ I)`. -/
theorem outMat_mul_blkDiag (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a))
    (p : Fin n) (c : Fin h) (f : Fin e) (s' : Fin m) (c' : Fin h) :
    ((tensSysP sys Y).outMat a * blkDiag (h := h) Qi) (p, c) (f, s', c') =
      if c = c' then ((sys f).outMat a * Qi f) p s' else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single f, Fintype.sum_prod_type,
    Finset.sum_comm, Finset.sum_eq_single c']
  · by_cases hc : c = c'
    · simp only [hc, ite_true, outMat_tensSysP_apply, blkDiag, and_self, Matrix.mul_apply]
      rfl
    · simp [blkDiag, hc, outMat_tensSysP_apply]
  · intro c'' _ hc
    exact Finset.sum_eq_zero fun s'' _ => by simp [blkDiag, hc]
  · simp
  · intro f'' _ hf
    exact Finset.sum_eq_zero fun x _ => by simp [blkDiag, hf]
  · simp

omit [DecidableEq K] in
/-- **The output of the product system is `M(Y)`** for the outputs `C_f Q_f⁻¹ B_f`. -/
theorem out_tensSysP (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)) :
    (tensSysP sys Y).outMat a * blkDiag (h := h) Qi * (tensSysP sys Y).inMat a =
      tensMat (fun f => (sys f).outMat a * Qi f * (sys f).inMat a) Y := by
  refine Matrix.ext fun pc qb => ?_
  obtain ⟨p, c⟩ := pc
  obtain ⟨q, b⟩ := qb
  rw [Matrix.mul_apply (M := (tensSysP sys Y).outMat a * blkDiag (h := h) Qi)]
  simp only [outMat_mul_blkDiag, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, tensMat]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [inMat_tensSysP_apply, ← mul_assoc]
  rfl

end Tens

section Rank

variable {K : Type*} [Field K] [DecidableEq K] {g e m n h : ℕ}
  (sys : Fin e → LinSystem K (Fin g) (Fin m) (Fin n) (Fin n))
  (Y : Fin e → Matrix (Fin h) (Fin h) K) {a : Fin g → ℤ}
  (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a))

/-- The inverse `diag(Q_f⁻¹ ⊗ I_h)` of the square of `tensSys`. -/
noncomputable def tensInv :
    Matrix (Fin (e * (m * h))) (Fin (e * (m * h))) (SeriesField K (Fin g) a) :=
  (blkDiag (h := h) Qi).submatrix (stIdx e m h) (stIdx e m h)

omit [DecidableEq K] in
/-- `diag(Q_f⁻¹ ⊗ I_h)` is a right inverse of the square. -/
theorem square_tensSys_mul (hQ : ∀ f, (sys f).square a * Qi f = 1) :
    (tensSys sys Y).square a * tensInv Qi = 1 := by
  rw [tensSys, square_reixSys, tensInv, submatrix_mul_equiv, square_tensSysP, blkDiag_mul]
  simp only [hQ, blkDiag_one, submatrix_one_equiv]

omit [DecidableEq K] in
/-- `diag(Q_f⁻¹ ⊗ I_h)` is a left inverse of the square. -/
theorem mul_square_tensSys (hQ : ∀ f, Qi f * (sys f).square a = 1) :
    tensInv Qi * (tensSys sys Y).square a = 1 := by
  rw [tensSys, square_reixSys, tensInv, submatrix_mul_equiv, square_tensSysP, blkDiag_mul]
  simp only [hQ, blkDiag_one, submatrix_one_equiv]

omit [DecidableEq K] in
/-- The output of `tensSys` is `M(Y)` for the outputs `C_f Q_f⁻¹ B_f`, renumbered. -/
theorem out_tensSys :
    (tensSys sys Y).outMat a * tensInv Qi * (tensSys sys Y).inMat a =
      (tensMat (fun f => (sys f).outMat a * Qi f * (sys f).inMat a) Y).submatrix (ioIdx n h)
        (ioIdx n h) := by
  rw [tensSys, outMat_reixSys, inMat_reixSys, tensInv, submatrix_mul_equiv, submatrix_mul_equiv,
    out_tensSysP]

/-- The inclusion of `𝔻_K` in the series. -/
noncomputable abbrev skewInc (K : Type*) [Field K] (g : ℕ) :
    SkewD K g →+* SeriesField K (Fin g) 0 :=
  (rationalClosure K (Fin g) 0).subtype

omit [DecidableEq K] in
/-- `M(Y)` commutes with the inclusion of `𝔻_K` in the series. -/
theorem tensMat_map_skewInc (C : Fin e → Matrix (Fin n) (Fin n) (SkewD K g)) :
    tensMat (fun f => (C f).map (skewInc K g)) Y = (tensMat C Y).map (skewInc K g) := by
  refine Matrix.ext fun p q => ?_
  simp only [tensMat, Matrix.map_apply, map_sum, map_mul]
  rfl

omit [DecidableEq K] in
/-- **The rank of the output of `tensSys` is the rank of `M(Y)` over `𝔻_K`**, when
`C_f = C_f Q_f⁻¹ B_f`. -/
theorem rank_tensSys (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField K (Fin g) 0))
    (C : Fin e → Matrix (Fin n) (Fin n) (SkewD K g))
    (hC : ∀ f, (C f).map (skewInc K g) = (sys f).outMat 0 * Qi f * (sys f).inMat 0) :
    rightRank ((tensSys sys Y).outMat 0 * tensInv Qi * (tensSys sys Y).inMat 0) =
      rightRank (tensMat C Y) := by
  rw [out_tensSys, rightRank_submatrix_equiv, ← funext hC, tensMat_map_skewInc,
    rightRank_map_ringHom]

end Rank

end FPNormRank

end Counting
