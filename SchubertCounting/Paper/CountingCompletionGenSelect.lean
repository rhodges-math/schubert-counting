module

public import SchubertCounting.Paper.CountingRankDigitBorder
public import SchubertCounting.Paper.CountingRankOrdTrunc

/-!
# Choosing the generating columns

Choose `s` of the generating columns in order, forming a square `G = L°D_0C` with `C` integral
and every leading principal square of `C` invertible on reduction. Indeed, in lattice coordinates
the reductions of the generators span the whole space. Given columns independent on the first
`i - 1` rows, they remain independent on the first `i` rows and one can extend them by a
generator there.

Over `𝒪 = D[[π]]`, let the integral columns `T` span every standard vector over `𝒪`. The
extension step uses the Schur complement: with the leading square `Q` a unit, the functional
`φ(v) = v_i - R Q⁻¹ v_I` (`R` the row `i` of the chosen columns, `schurF`) has `φ(e_i) = 1`, so
some generator `t` has `φ(t)` of order zero (`exists_schurF_unit`), and the leading square of
the extended columns is `[[Q, t_I], [R, t_i]]`, a unit since its Schur complement `φ(t)` is
(`isIntUnit_schur`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix CostChange

variable {D : Type*} [DivisionRing D]

section Blocks

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Lower unipotent block matrices with integral corner are units over `𝒪`. -/
theorem isIntUnit_lowerB {N : Matrix n m (Laur D)} (hN : IsIntMat N) :
    IsIntUnit (fromBlocks (1 : Matrix m m (Laur D)) 0 N 1) := by
  refine ⟨?_, fromBlocks 1 0 (-N) 1, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    exacts [isIntMat_one i j, isIntL_zero, hN i j, isIntMat_one i j]
  · rintro (i | i) (j | j)
    exacts [isIntMat_one i j, isIntL_zero, isIntL_neg (hN i j), isIntMat_one i j]
  · rw [fromBlocks_multiply]
    simp
  · rw [fromBlocks_multiply]
    simp

/-- Upper unipotent block matrices with integral corner are units over `𝒪`. -/
theorem isIntUnit_upperB {N : Matrix m n (Laur D)} (hN : IsIntMat N) :
    IsIntUnit (fromBlocks (1 : Matrix m m (Laur D)) N 0 1) := by
  refine ⟨?_, fromBlocks 1 (-N) 0 1, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    exacts [isIntMat_one i j, hN i j, isIntL_zero, isIntMat_one i j]
  · rintro (i | i) (j | j)
    exacts [isIntMat_one i j, isIntL_neg (hN i j), isIntL_zero, isIntMat_one i j]
  · rw [fromBlocks_multiply]
    simp
  · rw [fromBlocks_multiply]
    simp

/-- **Schur complement**: `[[Q, u], [R, w]]` is a unit over `𝒪` when `Q` and `w - R Q⁻¹ u` are. -/
theorem isIntUnit_schur {Q Qi : Matrix m m (Laur D)} {u : Matrix m n (Laur D)}
    {R : Matrix n m (Laur D)} {w : Matrix n n (Laur D)} (hQ : IsIntMat Q) (hQi : IsIntMat Qi)
    (h1 : Q * Qi = 1) (h2 : Qi * Q = 1) (hu : IsIntMat u) (hR : IsIntMat R)
    (hw : IsIntUnit (w - R * Qi * u)) : IsIntUnit (fromBlocks Q u R w) := by
  have c1 : ∀ Z : Matrix m n (Laur D), Q * (Qi * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have e : fromBlocks Q u R w = fromBlocks 1 0 (R * Qi) 1 * fromBlocks Q 0 0 (w - R * Qi * u) *
      fromBlocks 1 (Qi * u) 0 1 := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add,
      Matrix.mul_one, Matrix.mul_assoc, h2, c1, add_sub_cancel]
  rw [e]
  exact ((isIntUnit_lowerB (isIntMat_mul hR hQi)).mul
    (isIntUnit_fromBlocks ⟨hQ, Qi, hQi, h1, h2⟩ hw)).mul (isIntUnit_upperB (isIntMat_mul hQi hu))

end Blocks

/-- A scalar of order zero is a unit over `𝒪`. -/
theorem isIntUnit_scalar {x : Laur D} (hx : IsIntL x) (hr : redL x ≠ 0) :
    IsIntUnit (Matrix.of fun _ _ : Fin 1 => x) := by
  have hx0 : x ≠ 0 := fun h => hr (by rw [h]; rfl)
  refine ⟨fun _ _ => hx, Matrix.of fun _ _ => x⁻¹, fun _ _ => (isIntL_inv hx hr).1, ?_, ?_⟩ <;>
  · refine Matrix.ext fun p q => ?_
    rw [Fin.fin_one_eq_zero p, Fin.fin_one_eq_zero q]
    simp [Matrix.mul_apply, hx0]

/-- The leading `i × i` square of the matrix with columns `c j`. -/
noncomputable def prefSq {s : ℕ} (c : Fin s → Fin s → Laur D) (i : ℕ) (h : i ≤ s) :
    Matrix (Fin i) (Fin i) (Laur D) :=
  fun p q => c (Fin.castLE h q) (Fin.castLE h p)

variable {s : ℕ}

/-- The functional `φ(v) = v_i - R Q⁻¹ v_I` of the extension step (`R`: row `i` of `c` on `I`). -/
noncomputable def schurF (c : Fin s → Fin s → Laur D) {i : ℕ} (hi : i < s)
    (Qi : Matrix (Fin i) (Fin i) (Laur D)) (v : Fin s → Laur D) : Laur D :=
  v ⟨i, hi⟩ - ∑ q : Fin i, ∑ p : Fin i, c (Fin.castLE hi.le q) ⟨i, hi⟩ * Qi q p *
    v (Fin.castLE hi.le p)

section Schur

variable (c : Fin s → Fin s → Laur D) {i : ℕ} (hi : i < s) (Qi : Matrix (Fin i) (Fin i) (Laur D))

/-- `φ` is additive. -/
theorem schurF_add (v w : Fin s → Laur D) :
    schurF c hi Qi (v + w) = schurF c hi Qi v + schurF c hi Qi w := by
  simp only [schurF, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  abel

/-- `φ` is right `𝒪`-linear. -/
theorem schurF_mul (v : Fin s → Laur D) (o : Laur D) :
    schurF c hi Qi (fun j => v j * o) = schurF c hi Qi v * o := by
  simp only [schurF, sub_mul, Finset.sum_mul, mul_assoc]

/-- `φ(0) = 0`. -/
theorem schurF_zero : schurF c hi Qi 0 = 0 := by
  simp [schurF]

/-- `φ(e_i) = 1`. -/
theorem schurF_single : schurF c hi Qi (Pi.single ⟨i, hi⟩ 1) = 1 := by
  have h : ∀ p : Fin i, (Pi.single ⟨i, hi⟩ (1 : Laur D) : Fin s → Laur D) (Fin.castLE hi.le p)
      = 0 := fun p => Pi.single_eq_of_ne (fun e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castLE] at this
    omega) _
  simp [schurF, h]

/-- `φ` on right `𝒪`-combinations. -/
theorem schurF_listSum (l : List ((Fin s → Laur D) × Laur D)) :
    schurF c hi Qi (l.map fun p => fun j => p.1 j * p.2).sum =
      (l.map fun p => schurF c hi Qi p.1 * p.2).sum := by
  induction l with
  | nil => exact schurF_zero c hi Qi
  | cons x l ih => rw [List.map_cons, List.sum_cons, schurF_add, ih, schurF_mul]; rfl

end Schur

/-- Reductions of combinations with coefficients of positive order vanish. -/
theorem redL_listSum_eq_zero (l : List (Laur D × Laur D))
    (h : ∀ p ∈ l, IsIntL p.1 ∧ IsIntL p.2 ∧ redL p.1 = 0) :
    redL (l.map fun p => p.1 * p.2).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨h1, h2, h3⟩ := h x List.mem_cons_self
    rw [List.map_cons, List.sum_cons, redL_add, redL_mul h1 h2, h3, zero_mul,
      ih fun p hp => h p (List.mem_cons_of_mem _ hp), add_zero]

/-- **Extension step**: if the standard vector `e_i` is in the span of integral columns `T`, some
`t ∈ T` has `φ(t)` of order zero. -/
theorem exists_schurF_unit (c : Fin s → Fin s → Laur D) {i : ℕ} (hi : i < s)
    (Qi : Matrix (Fin i) (Fin i) (Laur D)) {T : Set (Fin s → Laur D)}
    (hint : ∀ t ∈ T, IsIntL (schurF c hi Qi t)) (hsp : Pi.single ⟨i, hi⟩ 1 ∈ rSpan T) :
    ∃ t ∈ T, redL (schurF c hi Qi t) ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_and, ne_eq, not_not] at hne
  obtain ⟨l, hl, he⟩ := hsp
  have h1 := schurF_single c hi Qi
  rw [he, schurF_listSum] at h1
  have h0 := redL_listSum_eq_zero (l.map fun p => (schurF c hi Qi p.1, p.2))
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨hint _ (hl q hq).1, (hl q hq).2, hne _ (hl q hq).1⟩)
  rw [List.map_map] at h0
  have : redL (1 : Laur D) = 0 := by rw [← h1]; exact h0
  rw [redL_one] at this
  exact one_ne_zero this

/-- The leading square at `i + 1` in blocks `[[Q, u], [R, w]]`. -/
theorem prefSq_succ_eq (c : Fin s → Fin s → Laur D) {i : ℕ} (hi : i < s)
    {Q : Matrix (Fin i) (Fin i) (Laur D)} {u : Matrix (Fin i) (Fin 1) (Laur D)}
    {R : Matrix (Fin 1) (Fin i) (Laur D)} {w : Matrix (Fin 1) (Fin 1) (Laur D)}
    (hQ : ∀ p q, Q p q = c (Fin.castLE hi.le q) (Fin.castLE hi.le p))
    (hu : ∀ p, u p 0 = c ⟨i, hi⟩ (Fin.castLE hi.le p))
    (hR : ∀ q, R 0 q = c (Fin.castLE hi.le q) ⟨i, hi⟩) (hw : w 0 0 = c ⟨i, hi⟩ ⟨i, hi⟩) :
    prefSq c (i + 1) hi =
      (fromBlocks Q u R w).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  refine Matrix.ext fun p q => ?_
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p <;>
  refine Fin.addCases (fun q => ?_) (fun q => ?_) q <;>
  simp only [Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Fin.fin_one_eq_zero, hQ, hu, hR, hw] <;> rfl

/-- The empty square is a unit over `𝒪`. -/
theorem isIntUnit_fin_zero (P : Matrix (Fin 0) (Fin 0) (Laur D)) : IsIntUnit P :=
  ⟨fun p => p.elim0, 1, fun p => p.elim0, Matrix.ext fun p => p.elim0,
    Matrix.ext fun p => p.elim0⟩

end Counting
