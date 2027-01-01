module

public import SchubertCounting.Paper.CountingCyclicTextField

/-! # The matrices `D(v)` and `S` and the algebra `𝒟`

The construction of §5.3 sets `D(v) = diag(v, σ(v), …, σ^{h-1}(v))`, lets `S` act on the standard
basis by `S e_i = e_{i+1}` (`i < h`), `S e_h = b e_1`, and considers the `F`-space `𝒟` of the sums
`∑_{j<h} D(v_j) S^j`.

* `diagD`, `shiftS`, `shiftS_pow_apply` (the entries of `S^j`), `shiftS_pow_card` (`S^h = b I_h`),
  `isUnit_shiftS`.
* `cycText`: the `F`-subalgebra of the matrices `X` with `S X = σ^{-1}(X) S`; it contains every
  `D(v)` and `S`, and `mem_cycText_iff` shows that it is exactly the set `𝒟` of the sums
  `∑_{j<h} D(v_j) S^j`.
* `textBasis`: the matrices `D(a₁^i) S^j`; `linearIndependent_textBasis` shows that they are
  linearly independent over `K` (the Vandermonde step of Lemma 5.27).
-/

@[expose] public section

namespace Counting.CyclicText

open Matrix

variable (k : Type) [Field k] (m : ℕ) (T : Type)

local notation "K" => CycField k m T
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m T)
local notation "σ" => cycAut k m T

/-- `σ^{-1}` as a ring endomorphism of `K`. -/
noncomputable abbrev cycInv : K →+* K := (cycAut k m T).symm.toAlgHom.toRingHom

/-- `D(v) = diag(v, σ(v), …, σ^{h-1}(v))`. -/
noncomputable def diagD (v : K) : Mat := diagonal fun p => (σ ^ (p : ℕ)) v

/-- The matrix `S`: `S e_i = e_{i+1}` for `i < h` and `S e_h = b e_1`. -/
noncomputable def shiftS : Mat :=
  Matrix.of fun p q => if p = q + 1 then (if q = Fin.last m then bVar k m T else 1) else 0

/-- The entries of `S`: `1` below the diagonal, `b` in the corner, `0` elsewhere. -/
theorem shiftS_apply (p q : Fin (m + 1)) : shiftS k m T p q =
    if p = q + 1 then (if q = Fin.last m then bVar k m T else 1) else 0 := rfl

/-- The entries `S_{q+1,q}` of `S` are nonzero. -/
theorem shiftS_succ_ne_zero (q : Fin (m + 1)) : shiftS k m T (q + 1) q ≠ 0 := by
  rw [shiftS_apply, ite_eq_left rfl]
  split_ifs
  · exact bVar_ne_zero k m T
  · exact one_ne_zero

/-- The entries of `S^j`: `S^j e_q = b^{⌊(q + j)/h⌋} e_{(q + j) mod h}`. -/
theorem shiftS_pow_apply (j : ℕ) (p q : Fin (m + 1)) : (shiftS k m T ^ j) p q =
    if (p : ℕ) = ((q : ℕ) + j) % (m + 1) then bVar k m T ^ (((q : ℕ) + j) / (m + 1)) else 0 := by
  induction j generalizing q with
  | zero =>
    rw [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt q.isLt, Nat.div_eq_of_lt q.isLt,
      pow_zero]
    simp only [Fin.val_inj]
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (q + 1)]
    · rw [ih, shiftS_apply, ite_eq_left rfl]
      by_cases hq : q = Fin.last m
      · subst hq
        rw [ite_eq_left rfl, Fin.last_add_one, Fin.val_zero, Fin.val_last, zero_add]
        have h1 : (m + (j + 1)) % (m + 1) = j % (m + 1) := by
          rw [show m + (j + 1) = j + (m + 1) by omega, Nat.add_mod_right]
        have h2 : (m + (j + 1)) / (m + 1) = j / (m + 1) + 1 := by
          rw [show m + (j + 1) = j + (m + 1) by omega, Nat.add_div_right _ (Nat.succ_pos m)]
        rw [h1, h2, pow_succ]
        split_ifs <;> simp
      · rw [ite_eq_right hq, mul_one, Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last q) hq),
          show (q : ℕ) + 1 + j = q + (j + 1) by omega]
    · intro r _ hr
      rw [shiftS_apply, ite_eq_right hr, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- `S^h = b I_h`. -/
theorem shiftS_pow_card : shiftS k m T ^ (m + 1) = bVar k m T • (1 : Mat) := by
  ext p q
  rw [shiftS_pow_apply, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt,
    Nat.add_div_right _ (Nat.succ_pos m), Nat.div_eq_of_lt q.isLt, Matrix.smul_apply,
    Matrix.one_apply]
  simp only [Fin.val_inj]
  split_ifs <;> simp

/-- `S` is invertible, with inverse `b^{-1} S^{h-1}`. -/
theorem shiftS_mul_inv : shiftS k m T * (bVar k m T)⁻¹ • shiftS k m T ^ m = 1 := by
  rw [Matrix.mul_smul, ← pow_succ', shiftS_pow_card, smul_smul,
    inv_mul_cancel₀ (bVar_ne_zero k m T), one_smul]

/-- `S` is invertible. -/
theorem isUnit_shiftS : IsUnit (shiftS k m T) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse (shiftS_mul_inv k m T))

/-- Twisted commutation of `S` with a diagonal matrix. -/
theorem shiftS_mul_diagonal_iff (d d' : Fin (m + 1) → K) :
    shiftS k m T * diagonal d = diagonal d' * shiftS k m T ↔ ∀ q, d' (q + 1) = d q := by
  constructor
  · intro h q
    have h1 := congrFun (congrFun h (q + 1)) q
    rw [mul_diagonal, diagonal_mul, mul_comm] at h1
    exact (mul_right_cancel₀ (shiftS_succ_ne_zero k m T q) h1).symm
  · intro h
    ext p q
    rw [mul_diagonal, diagonal_mul]
    by_cases hp : p = q + 1
    · rw [hp, h, mul_comm]
    · rw [shiftS_apply, ite_eq_right hp, zero_mul, mul_zero]

/-- `σ^h` is the identity. -/
theorem cycAut_pow_card (v : K) : (σ ^ (m + 1)) v = v := by
  rw [← orderOf_cycAut k m T, pow_orderOf_eq_one, AlgEquiv.one_apply]

/-- `σ⁻¹ σ^{q+1} = σ^q`, indices mod `h`. -/
theorem cycInv_pow_succ (q : Fin (m + 1)) (v : K) :
    cycInv k m T ((σ ^ ((q + 1 : Fin (m + 1)) : ℕ)) v) = (σ ^ (q : ℕ)) v := by
  by_cases hq : q = Fin.last m
  · subst hq
    rw [Fin.last_add_one, Fin.val_zero, pow_zero, AlgEquiv.one_apply, Fin.val_last]
    apply (cycAut k m T).injective
    change σ ((σ).symm v) = _
    rw [AlgEquiv.apply_symm_apply, ← AlgEquiv.mul_apply, ← pow_succ', cycAut_pow_card]
  · rw [Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last q) hq), pow_succ',
      AlgEquiv.mul_apply]
    exact (cycAut k m T).symm_apply_apply _

/-- `σ⁻¹(x) = x` if and only if `σ(x) = x`. -/
theorem cycInv_eq_self (x : K) : cycInv k m T x = x ↔ σ x = x := by
  constructor
  · intro h
    conv_lhs => rw [← h]
    exact (cycAut k m T).apply_symm_apply x
  · intro h
    conv_lhs => rw [← h]
    exact (cycAut k m T).symm_apply_apply x

/-- **The algebra `𝒟`**, as the matrices `X` with `S X = σ^{-1}(X) S`; `mem_cycText_iff`
identifies it with the set of sums `∑_{j<h} D(v_j) S^j` of §5.3. -/
noncomputable def cycText : Subalgebra (CycFixed k m T) Mat where
  carrier := {X | shiftS k m T * X = X.map (cycInv k m T) * shiftS k m T}
  mul_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [Matrix.map_mul, ← mul_assoc, hX, mul_assoc, hY, mul_assoc]
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [Matrix.map_add _ (map_add _), mul_add, add_mul, hX, hY]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq]
    rw [algebraMap_eq_diagonal, diagonal_map (map_zero _), shiftS_mul_diagonal_iff]
    intro q
    exact (cycInv_eq_self k m T _).mpr (cycAut_fixed k m T c)

/-- `X ∈ 𝒟` if and only if `S X = σ⁻¹(X) S`. -/
theorem mem_cycText {X : Mat} :
    X ∈ cycText k m T ↔ shiftS k m T * X = X.map (cycInv k m T) * shiftS k m T := Iff.rfl

/-- A diagonal matrix `diag(d)` lies in `𝒟` if and only if `σ⁻¹(d_{q+1}) = d_q` for all `q`. -/
theorem diagonal_mem_cycText_iff (d : Fin (m + 1) → K) :
    diagonal d ∈ cycText k m T ↔ ∀ q, cycInv k m T (d (q + 1)) = d q := by
  rw [mem_cycText, diagonal_map (map_zero _), shiftS_mul_diagonal_iff]

/-- `D(v) ∈ 𝒟`. -/
theorem diagD_mem (v : K) : diagD k m T v ∈ cycText k m T :=
  (diagonal_mem_cycText_iff k m T _).mpr fun q => cycInv_pow_succ k m T q v

/-- `σ⁻¹` fixes the entries of `S`. -/
theorem cycInv_shiftS_apply (p q : Fin (m + 1)) :
    cycInv k m T (shiftS k m T p q) = shiftS k m T p q := by
  have hb : (σ).symm (bVar k m T) = bVar k m T := by
    rw [AlgEquiv.symm_apply_eq, cycAut_bVar]
  rw [shiftS_apply]
  split_ifs <;> simp [hb]

/-- `S ∈ 𝒟`. -/
theorem shiftS_mem : shiftS k m T ∈ cycText k m T := by
  rw [mem_cycText]
  congr 1
  ext p q
  exact (cycInv_shiftS_apply k m T p q).symm

/-- The basis matrices `D(a₁^i) S^j`, `0 ≤ i, j < h`. -/
noncomputable def textBasis (ij : Fin (m + 1) × Fin (m + 1)) : Mat :=
  diagD k m T (aVar k m T 0 ^ (ij.1 : ℕ)) * shiftS k m T ^ (ij.2 : ℕ)

/-- The matrices `D(a₁^i) S^j` lie in `𝒟`. -/
theorem textBasis_mem (ij : Fin (m + 1) × Fin (m + 1)) : textBasis k m T ij ∈ cycText k m T :=
  mul_mem (diagD_mem k m T _) (pow_mem (shiftS_mem k m T) _)

/-- The `(p, q)` entry of `D(a₁^i) S^j` is `σ^p(a₁)^i (S^j)_{pq}`. -/
theorem textBasis_apply (ij : Fin (m + 1) × Fin (m + 1)) (p q : Fin (m + 1)) :
    textBasis k m T ij p q = aVar k m T p ^ (ij.1 : ℕ) * (shiftS k m T ^ (ij.2 : ℕ)) p q := by
  rw [textBasis, diagD, diagonal_mul, map_pow, pow_val_apply_aVar]

private theorem exists_col (p j : Fin (m + 1)) :
    ∃ q : Fin (m + 1), (p : ℕ) = ((q : ℕ) + j) % (m + 1) := by
  refine ⟨⟨((p : ℕ) + (m + 1) - j) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, ?_⟩
  simp only
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
    Nat.mod_eq_of_lt p.isLt]

private theorem eq_of_mod_eq {q j j' : Fin (m + 1)}
    (h : ((q : ℕ) + j) % (m + 1) = ((q : ℕ) + j') % (m + 1)) : j = j' := by
  have h1 : (j : ℕ) ≡ j' [MOD m + 1] := Nat.ModEq.add_left_cancel' (q : ℕ) h
  exact Fin.ext (by rw [Nat.ModEq, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt] at h1
                    exact h1)

/-- (Lemma 5.27, Vandermonde step.) The matrices `D(a₁^i) S^j` are linearly independent over
`K`: on the positions of `S^j` a combination is `∑_i c_{ij} a_p^i` up to a power of `b`. -/
theorem linearIndependent_textBasis : LinearIndependent K (textBasis k m T) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hrow (j : Fin (m + 1)) (p : Fin (m + 1)) :
      ∑ i : Fin (m + 1), g (i, j) * aVar k m T p ^ (i : ℕ) = 0 := by
    obtain ⟨q, hq⟩ := exists_col m p j
    have h := congrFun (congrFun hg p) q
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, textBasis_apply,
      shiftS_pow_apply, Fintype.sum_prod_type, Matrix.zero_apply] at h
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_eq_single j (fun j' _ hj' => by
      rw [ite_eq_right fun h' => hj' (eq_of_mod_eq m (h'.symm.trans hq)), mul_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at h
    simp only [ite_eq_left hq, ← mul_assoc, ← Finset.sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (bVar_ne_zero k m T))
  have hdet := Matrix.det_vandermonde_ne_zero_iff.mpr (aVar_injective k m T)
  rintro ⟨i, j⟩
  have hV : vandermonde (aVar k m T) *ᵥ (fun i => g (i, j)) = 0 := by
    funext p
    rw [Pi.zero_apply, ← hrow j p]
    simp only [mulVec, dotProduct, vandermonde_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact congrFun (eq_zero_of_mulVec_eq_zero hdet hV) i

end Counting.CyclicText
