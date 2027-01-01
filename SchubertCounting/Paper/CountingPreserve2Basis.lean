module

public import SchubertCounting.Paper.CountingPreserve2Pivot

/-! # The output basis (7.49)

For a pencil `A` of size `b + 1` over `𝔅((π))` with `A(T)` invertible and nonzero `η_r`, `η_c`,
the basis changes `P`, `Q` of Lemma 7.45 can be chosen with `η_r Q = π^{d_r} e_{b+1}^T` and
`P η_c = π^{d_c} e_1` (`exists_outBasis`): the row `π^{-d_r} η_r Q` and the column
`π^{-d_c} P η_c` are integral with an entry of order zero, and the pivot operations of
`exists_intUnit_row`, `exists_intUnit_col` are integral with integral inverses, so they keep
`P A Q` integral and `\overline{P A Q}(T)` invertible.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields FixedJoin

noncomputable section

variable {K R R₀ : Type*} [Field K] [DivisionRing R] [Algebra K R] [DivisionRing R₀]
  {m n b s : ℕ}

/-- **The basis changes of (7.49)** for a pencil `A` of size `b + 1`: `P`, `Q` are invertible,
`N = P A Q` is integral with `N̄(T)` invertible, `η_r Q = π^{d_r} e_{b+1}^T` and
`P η_c = π^{d_c} e_1`. -/
def IsOutBasis (T : Fin m → Matrix (Fin n) (Fin n) K)
    (A : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur R))
    (ηr ηc : Fin (b + 1) → Laur R) (P Q : Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur R))
    (dr dc : ℤ) : Prop :=
  IsUnit P ∧ IsUnit Q ∧ (∀ i, IsIntMat (P * A i * Q)) ∧
    IsUnit (tensMat (fun i => redMat (P * A i * Q)) (optLetter T)) ∧
    Matrix.vecMul ηr Q = Pi.single (Fin.last b) (piPow dr) ∧
    P *ᵥ ηc = Pi.single (0 : Fin (b + 1)) (piPow dc)

/-- Basis changes of the coefficients of a pencil over `𝔅` act on its evaluation at a tuple over
`K` by `P ⊗ Id` and `Q ⊗ Id`. -/
theorem tensMat_change_base {c p : ℕ} (C : Option (Fin m) → Matrix (Fin c) (Fin c) R)
    (P Q : Matrix (Fin c) (Fin c) R) (Y : Fin m → Matrix (Fin p) (Fin p) K) :
    tensMat (fun i => P * C i * Q) (optLetter Y) =
      kronId P * tensMat C (optLetter Y) * kronId Q := by
  rw [tensMat_eq_tensor, tensMat_eq_tensor]
  exact divisionPencilTensor_change (RingHom.id R) C _ (algebraMap_commute Y) P Q

/-- `P ⊗ Id` is invertible with `P`. -/
theorem isUnit_kronId {X : Type*} [Ring X] {c p : ℕ} {P : Matrix (Fin c) (Fin c) X}
    (hP : IsUnit P) : IsUnit (kronId P : Matrix (Fin c × Fin p) (Fin c × Fin p) X) := by
  obtain ⟨u, rfl⟩ := hP
  exact ⟨⟨kronId u.val, kronId (u⁻¹).val, by rw [← kronId_mul, u.mul_inv, kronId_one],
    by rw [← kronId_mul, u.inv_mul, kronId_one]⟩, rfl⟩

private theorem vecMul_piPow {c : ℕ} (t : ℤ) (u : Fin c → Laur R)
    (M : Matrix (Fin c) (Fin c) (Laur R)) :
    Matrix.vecMul (fun k => piPow t * u k) M = fun l => piPow t * Matrix.vecMul u M l := by
  funext l
  simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

private theorem mulVec_piPow {c : ℕ} (t : ℤ) (u : Fin c → Laur R)
    (M : Matrix (Fin c) (Fin c) (Laur R)) :
    M *ᵥ (fun k => piPow t * u k) = fun l => piPow t * (M *ᵥ u) l := by
  funext l
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← piPow_comm, mul_assoc]

private theorem single_piPow {c : ℕ} (k : Fin c) (t : ℤ) :
    (fun l => piPow t * (Pi.single k (1 : Laur R) : Fin c → Laur R) l) =
      Pi.single k (piPow t) := by
  funext l
  by_cases h : l = k
  · subst h
    simp
  · simp [h]

private theorem isIntUnit_inv {c : ℕ} {G : Matrix (Fin c) (Fin c) (Laur R)} (hG : IsIntUnit G) :
    ∃ G' : Matrix (Fin c) (Fin c) (Laur R), IsIntUnit G' ∧ G * G' = 1 ∧ G' * G = 1 := by
  obtain ⟨hGi, G', hG', h1, h2⟩ := hG
  exact ⟨G', ⟨hG', G, hGi, h2, h1⟩, h1, h2⟩

private theorem isUnit_of_isIntUnit {c : ℕ} {G : Matrix (Fin c) (Fin c) (Laur R)}
    (hG : IsIntUnit G) : IsUnit G := by
  obtain ⟨-, G', -, h1, h2⟩ := hG
  exact ⟨⟨G, G', h1, h2⟩, rfl⟩

/-- **(7.49)** Let `A` be a pencil of size `b + 1 ≤ s` with `A(T)` invertible, and let
`η_r`, `η_c` be nonzero. Then there are basis changes `P`, `Q` and integers `d_r`, `d_c` with
`P A Q` integral, `\overline{P A Q}(T)` invertible, `η_r Q = π^{d_r} e_{b+1}^T` and
`P η_c = π^{d_c} e_1`. -/
theorem exists_outBasis {e₀ : R →+* R₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : TupleTest e₀ T s)
    (A : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur R)) (ha : b + 1 ≤ s)
    (hA : IsUnit (tensMat A (optLetter T))) {ηr ηc : Fin (b + 1) → Laur R} (hr : ηr ≠ 0)
    (hc : ηc ≠ 0) : ∃ P Q dr dc, IsOutBasis T A ηr ηc P Q dr dc := by
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hN, hNr⟩ := integral_normalization_at he hT A ha hA
  -- the row
  set w := Matrix.vecMul ηr Q₀
  have hw : w ≠ 0 := by
    intro h0
    apply hr
    obtain ⟨u, hu⟩ := hQ₀
    have : ηr = Matrix.vecMul w (u⁻¹).val := by
      rw [Matrix.vecMul_vecMul, ← hu, Units.mul_inv, Matrix.vecMul_one]
    rw [this, h0, Matrix.zero_vecMul]
  obtain ⟨j, hj, k₀, hk₀⟩ := exists_normalize hw
  obtain ⟨G, hG, hGrow⟩ := exists_intUnit_row (fun k => piPow j * w k) hj hk₀ (Fin.last b)
  obtain ⟨G', hG', hGG', -⟩ := isIntUnit_inv hG
  have hrowG : Matrix.vecMul (Pi.single (Fin.last b) 1) G = fun k => piPow j * w k := by
    funext l
    simp [Matrix.vecMul, dotProduct, Pi.single_apply, hGrow]
  have hrow : Matrix.vecMul ηr (Q₀ * G') = Pi.single (Fin.last b) (piPow (-j)) := by
    have hw' : w = fun k => piPow (-j) * (piPow j * w k) := by
      funext k
      rw [← mul_assoc, piPow_mul, neg_add_cancel, piPow_zero, one_mul]
    rw [← Matrix.vecMul_vecMul]
    change Matrix.vecMul w G' = _
    rw [hw', vecMul_piPow, ← hrowG, Matrix.vecMul_vecMul, hGG',
      Matrix.vecMul_one, single_piPow]
  -- the column
  set v := P₀ *ᵥ ηc
  have hv : v ≠ 0 := by
    intro h0
    apply hc
    obtain ⟨u, hu⟩ := hP₀
    have : ηc = (u⁻¹).val *ᵥ v := by
      rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec]
    rw [this, h0, Matrix.mulVec_zero]
  obtain ⟨j', hj', k₁, hk₁⟩ := exists_normalize hv
  obtain ⟨Gc, hGc, hGcol⟩ := exists_intUnit_col (fun k => piPow j' * v k) hj' hk₁
    (0 : Fin (b + 1))
  obtain ⟨Gc', hGc', -, hGcG⟩ := isIntUnit_inv hGc
  have hcolG : Gc *ᵥ Pi.single (0 : Fin (b + 1)) 1 = fun k => piPow j' * v k := by
    funext l
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hGcol]
  have hcol : (Gc' * P₀) *ᵥ ηc = Pi.single (0 : Fin (b + 1)) (piPow (-j')) := by
    have hv' : v = fun k => piPow (-j') * (piPow j' * v k) := by
      funext k
      rw [← mul_assoc, piPow_mul, neg_add_cancel, piPow_zero, one_mul]
    rw [← Matrix.mulVec_mulVec]
    change Gc' *ᵥ v = _
    rw [hv', mulVec_piPow, ← hcolG, Matrix.mulVec_mulVec, hGcG,
      Matrix.one_mulVec, single_piPow]
  -- the new basis changes
  refine ⟨Gc' * P₀, Q₀ * G', -j, -j', (isUnit_of_isIntUnit hGc').mul hP₀,
    hQ₀.mul (isUnit_of_isIntUnit hG'), fun i => ?_, ?_, hrow, hcol⟩
  · have e : Gc' * P₀ * A i * (Q₀ * G') = Gc' * (P₀ * A i * Q₀) * G' := by
      simp only [Matrix.mul_assoc]
    rw [e]
    exact isIntMat_mul (isIntMat_mul hGc'.1 (hN i)) hG'.1
  · have e : ∀ i, redMat (Gc' * P₀ * A i * (Q₀ * G')) =
        redMat Gc' * redMat (P₀ * A i * Q₀) * redMat G' := by
      intro i
      have e1 : Gc' * P₀ * A i * (Q₀ * G') = Gc' * (P₀ * A i * Q₀) * G' := by
        simp only [Matrix.mul_assoc]
      rw [e1, redMat_mul (isIntMat_mul hGc'.1 (hN i)) hG'.1, redMat_mul hGc'.1 (hN i)]
    simp only [e]
    rw [tensMat_change_base]
    exact ((isUnit_kronId hGc'.isUnit_redMat).mul hNr).mul (isUnit_kronId hG'.isUnit_redMat)

end

end Counting.Preserve
