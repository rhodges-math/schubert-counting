module

public import SchubertCounting.Paper.CountingUniSquareData
public import SchubertCounting.Paper.CountingCyclicKernel

/-! # The universal tuple preserves invertibility ((iii) ⇒ (ii) of Proposition 7.40)

For the choices `D` of Construction 7.36:

* `UniSquareData.homog_zero_isUnit`: `Q_0(β)` is invertible, by Lemma 7.27 with coefficient
  ring `F`, size `a = 1`, `A_0 = 1` and all other coefficients zero;
* `UniSquareData.affine_full`: right multiplication by `Id_a ⊗ Q_0(β)⁻¹` turns
  `A_sq(β) = ∑_i A_i ⊗ Q_i(β)` into `A(T̃)`;
* `UniSquareData.tuple_of_rect`: if `A_rect(H)` is injective over `𝔅_F`, then `A(T)` is
  invertible over `𝔅`, by Lemma 7.27, the normalization and Lemma 7.35.
-/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

noncomputable section

namespace UniSquareData

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] {s l : ℕ} (D : UniSquareData K F L M s l)

omit [Finite L] in
/-- The `d_z` Frobenius conjugates of `β` are pairwise distinct. -/
theorem β_distinct : Function.Injective fun j : Fin (foldedOrbitCount s (l + 1)) =>
    (frob F M ^ j.val) D.β := by
  intro i j hij
  have h := frobenius_conjugates_injective (F := F) D.β_gen (a₁ := Fin.cast D.degM.symm i)
    (a₂ := Fin.cast D.degM.symm j) (by simpa only [Fin.val_cast] using hij)
  exact Fin.ext (by simpa using congrArg Fin.val h)

omit [Finite L] in
private theorem frob_iterate (n : ℕ) (x : M) :
    ((frob F M).toRingHom : M → M)^[n] x = (frob F M ^ n) x := by
  rw [AlgEquiv.coe_pow]
  rfl

omit [Finite L] in
/-- The first `a k + 1` iterates of the Frobenius at `β` are distinct for `a ≤ s`. -/
theorem β_iterate {a : ℕ} (ha : a ≤ s) : Function.Injective fun j : Fin (a * (D.m + 1) + 1) =>
    ((frob F M).toRingHom : M → M)^[j] D.β := by
  have hlt : a * (D.m + 1) + 1 ≤ foldedOrbitCount s (l + 1) := by
    have h1 := foldedOrbit_large s (l + 1)
    rw [← D.m_succ] at h1
    have h2 := Nat.mul_le_mul_right (D.m + 1) ha
    omega
  intro i j hij
  simp only [frob_iterate] at hij
  have h := D.β_distinct (a₁ := Fin.castLE hlt i) (a₂ := Fin.castLE hlt j) hij
  exact Fin.ext (by simpa using congrArg Fin.val h)

omit [Finite L] in
include D in
/-- The Frobenius of `F^{(d_z)}` has order dividing `d_z`. -/
theorem frob_iterate_orbit :
    ((frob F M).toRingHom : M → M)^[foldedOrbitCount s (l + 1)] = id := by
  have h : frob F M ^ foldedOrbitCount s (l + 1) = 1 := by
    rw [← D.degM]
    exact frobenius_pow_finrank F M
  funext x
  rw [frob_iterate, h]
  rfl

omit [Fintype F] [Finite L] [Finite M] in
/-- `b_c ≤ k`. -/
theorem input_le : foldedInputCount s (l + 1) ≤ D.m + 1 := by
  rw [D.m_succ]
  exact Nat.sub_le _ _

omit [Fintype F] [Finite L] [Finite M] in
/-- `s (k - b_c) = s e < k`. -/
theorem gap_small (hs : 0 < s) : s * (D.m + 1 - foldedInputCount s (l + 1)) < D.m + 1 := by
  have h := foldedCycle_gap (l := l + 1) hs
  have h2 := foldedCycle_large s (l + 1)
  rw [D.m_succ, h, Nat.add_sub_cancel_left, ← h]
  exact h2

/-- The coefficients `A_0 = 1`, `A_i = 0` for `i > 0`, of size `1` over `F`. -/
def unitCoeffs : Fin (l + 1) → Matrix (Fin 1) (Fin 1) F :=
  fun i => Matrix.of fun _ _ => if i = 0 then 1 else 0

omit [Fintype F] [Finite L] [Finite M] in
private theorem rect_unit_injective :
    Function.Injective (mulVecRight (foldedTensor (unitCoeffs (l := l) (F := F)) D.rect)) := by
  have h := rectDivSubst_injective (E := F) D.layout D.γ D.layout_distinct D.input_le 0
  intro v w hvw
  have hc : (fun q => v (0, q)) = (fun q => w (0, q)) := by
    apply h
    funext r
    have hr := congrFun hvw (0, r)
    change ((rectDivSubst D.layout D.γ 0).map (algebraMap F F) *ᵥ fun q => v (0, q)) r =
      ((rectDivSubst D.layout D.γ 0).map (algebraMap F F) *ᵥ fun q => w (0, q)) r
    simp only [mulVecRight_apply, Matrix.mulVec, dotProduct, foldedTensor, unitCoeffs,
      Fintype.sum_prod_type, rect, Matrix.of_apply, Matrix.map_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at hr ⊢
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_ne_zero, ite_true, ite_false,
      one_mul, zero_mul, add_zero, Finset.sum_const_zero] at hr
    exact hr
  funext ⟨p, q⟩
  obtain rfl : p = 0 := Subsingleton.elim _ _
  exact congrFun hc q

variable [IsScalarTower F L M]

/-- `Q_0(β)` is invertible: Lemma 7.27 with coefficient ring `F`, `a = 1`, `A_0 = 1` and
`A_i = 0` for `i > 0`. -/
theorem homog_zero_isUnit (hs : 0 < s) : IsUnit (D.homog 0) := by
  obtain ⟨t, ht⟩ := D.cycle_dvd_orbit hs
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at ht
      exact absurd ht (by unfold foldedOrbitCount; positivity)
    · exact h
  let τ : M →+* M := (frob F M).toRingHom
  have hu := cyclic_kernel (E₀ := F) (E := M) (s := s) (t := t) (frob F L) D.frob_pow D.α
    D.α_distinct τ (fun x => by
      change (algebraMap L M x) ^ Fintype.card F = algebraMap L M (x ^ Fintype.card F)
      rw [map_pow]) D.β (D.β_iterate (a := 1) hs) τ (fun _ => rfl) htpos
    (by rw [← ht]; exact D.frob_iterate_orbit) (algebraMap F M) (fun _ => rfl) unitCoeffs
    (fun _ _ _ => (frob F M).commutes _) hs D.input_le (D.gap_small hs) D.rect
    D.rect_unit_injective
  let e : (Fin 1 × Fin (D.m + 1)) ≃ Fin (D.m + 1) :=
    ⟨Prod.snd, fun i => (0, i), fun p => Prod.ext (Subsingleton.elim _ _) rfl, fun _ => rfl⟩
  have hh := hu.map (Matrix.reindexRingEquiv M e).toRingHom
  have he : (Matrix.reindexRingEquiv M e) (tensMat (fun i => (unitCoeffs i).map
      (algebraMap F M)) fun i => (cycDeform (frob F L) D.α (foldedPadded (D.rect i))).map
        (Polynomial.eval₂RingHom (algebraMap L M) D.β)) = D.homog 0 := by
    refine Matrix.ext fun i j => ?_
    change (∑ k : Fin (l + 1), algebraMap F M (unitCoeffs k 0 0) *
      algebraMap M M (D.homog k i j)) = D.homog 0 i j
    rw [Fin.sum_univ_succ]
    simp [unitCoeffs]
  exact he ▸ hh

variable {E : Type*} [DivisionRing E] [Algebra M E]

/-- Fullness of `A_sq(β) = ∑_i A_i ⊗ Q_i(β)` gives fullness of `A(T̃)`, where
`A(S) = A_0 ⊗ Id + ∑_i A_i ⊗ S_i`. -/
theorem affine_full (hs : 0 < s) {a : ℕ} (A : Option (Fin l) → Matrix (Fin a) (Fin a) E)
    (hA : IsUnit (tensMat (foldedHomCoeffs A) D.homog)) :
    IsUnit (tensMat A (optLetter D.affine)) := by
  let Q := Ring.inverse (D.homog 0)
  have hQ : IsUnit Q := isUnit_ringInverse.mpr (D.homog_zero_isUnit hs)
  have hQ₀ : D.homog 0 * Q = 1 := Ring.mul_inverse_cancel _ (D.homog_zero_isUnit hs)
  have he : tensMat A (optLetter D.affine) =
      tensMat (foldedHomCoeffs A) (fun i => D.homog i * Q) := by
    refine Matrix.ext fun p q => ?_
    unfold tensMat
    rw [Fintype.sum_option, Fin.sum_univ_succ]
    simp [optLetter, affine, foldedHomCoeffs, Q, hQ₀]
  have he' : tensMat (foldedHomCoeffs A) (fun i => D.homog i * Q) =
      tensMat (foldedHomCoeffs A) D.homog * foldedRepeatHom (Q.map (algebraMap M E)) := by
    rw [← foldedBlocks_eq_tensMat, ← foldedBlocks_eq_tensMat _ D.homog,
      foldedBlocks_mul_right]
    simp only [Matrix.map_mul]
  rw [he, he']
  exact hA.mul ((hQ.map (algebraMap M E).mapMatrix).map foldedRepeatHom)

variable {E E₀ E₂ : Type*} [DivisionRing E] [DivisionRing E₀] [DivisionRing E₂]
  [Algebra K E] [Algebra F E₀] [Algebra F E₂] [Algebra L E₂] [Algebra M E₂]
  [IsScalarTower F L E₂] [IsScalarTower L M E₂]

/-- **(iii) ⇒ (ii) of Proposition 7.40**, from the injectivity of `A_rect(H)` over
`E₀ = 𝔅_F`. Here `g : E₀ → E₂ = 𝔅_{F^{(d_z)}}` is the extension of scalars, `e₀ : E → E₀`
the inclusion, the basis condition `hb` identifies `E₂` with `⊕_j u_j E`, and `ρ = id ⊗ Frob`
acts on `E₂` as the Frobenius on `F^{(d_z)}`, fixing `𝔅_F`. -/
theorem tuple_of_rect (hs : 0 < s) (e₀ : E →+* E₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin D.d → E =>
      ∑ j, algebraMap M E₂ (D.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂) (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {a : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (ha : a ≤ s)
    (hrect : Function.Injective
      (mulVecRight (foldedTensor (foldedHomCoeffs fun i => (A i).map e₀) D.rect))) :
    IsUnit (tensMat A (optLetter D.tuple)) := by
  obtain ⟨t, ht⟩ := D.cycle_dvd_orbit hs
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at ht
      exact absurd ht (by unfold foldedOrbitCount; positivity)
    · exact h
  let τ : M →+* M := (frob F M).toRingHom
  have hu := cyclic_kernel (s := s) (t := t) (frob F L) D.frob_pow D.α D.α_distinct τ
    (fun x => by
      change (algebraMap L M x) ^ Fintype.card F = algebraMap L M (x ^ Fintype.card F)
      rw [map_pow]) D.β (D.β_iterate ha) ρ hρM htpos (by rw [← ht]; exact hρ) g hg
    (foldedHomCoeffs fun i => (A i).map e₀) (fun _ _ _ => hρg _) ha D.input_le (D.gap_small hs)
    D.rect hrect
  let e₂ : E →+* E₂ := g.comp e₀
  have hCoeff : (fun i => (foldedHomCoeffs (fun i => (A i).map e₀) i).map g) =
      foldedHomCoeffs (fun i => (A i).map e₂) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [foldedHomCoeffs, e₂, Matrix.map_map]
  rw [hCoeff] at hu
  have hAff := D.affine_full hs (fun i => (A i).map e₂) hu
  exact (restriction_scalars D.basis e₂ he hb A D.affine).mp hAff

end UniSquareData

end

end Counting
