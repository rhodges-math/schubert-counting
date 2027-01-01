module

public import SchubertCounting.Paper.CountingSpecCoefficientLimit
public import SchubertCounting.Paper.CountingSpecAnchorGauss
public import SchubertCounting.Paper.CountingIncidenceOperator

/-! # The anchor determinant under specialization

The first step of the proof of Lemma 5.15. `P` is an `N × M` array of `r × r` blocks over
`𝕀[q]` with `P̄ = Inc(q) ⊗ Id_r`, `P_K` its image over `K_gen(q)`, `P_𝒜` the block rows at the
anchors and `I` the support of the stabilizer Lie algebra (the allowed positions).

* `incidence_blockRows`: **(5.14)**, `(Inc(q) ⊗ Id_r)_I = Inc_I(q) ⊗ Id_r`.
* `le_val_det`: entrywise lower bounds bound the determinant.
* `anchor_determinant_valuation`: **(5.17)**.
* `anchor_determinant_upper_bound`: **(5.18)**.
* `anchor_invertible_of_eventual`: condition (i) of Lemma 5.15 forces `Inc_𝒜(q)` to be invertible
  over `K_sp(q)`.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Matrix Finset Filter GaussSeries BruhatIntervals.TypeA
open scoped Kronecker

noncomputable section

/-- **(5.14).** The block rows of `A ⊗ Id_r` indexed by `I` are `A_I ⊗ Id_r`. -/
theorem incidence_blockRows {R α ρ κ : Type*} [CommRing R] {r : ℕ} (A : Matrix ρ κ R)
    (I : α → ρ) :
    blockRows (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) I = A.submatrix I id ⊗ₖ 1 := by
  ext x y
  rfl

private theorem val_prod {F : Type*} [Field F] {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ]
    (ν : AddValuation F Γ) {α : Type*} (s : Finset α) (f : α → F) :
    ν (∏ i ∈ s, f i) = ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ν.map_mul, ih]

/-- If every entry of a square matrix has value at least `β`, the determinant has value at least
`(size) · β`. -/
theorem le_val_det {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (ν : AddValuation F (WithTop ℝ)) (B : Matrix ι ι F) (β : ℝ)
    (h : ∀ i j, (β : WithTop ℝ) ≤ ν (B i j)) :
    ((Fintype.card ι * β : ℝ) : WithTop ℝ) ≤ ν B.det := by
  rw [Matrix.det_apply]
  refine AddValuation.map_le_sum _ fun σ _ => ?_
  have hs : ν (Equiv.Perm.sign σ • ∏ i, B (σ i) i) = ν (∏ i, B (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  rw [hs, val_prod]
  calc ((Fintype.card ι * β : ℝ) : WithTop ℝ) = ∑ _i : ι, (β : WithTop ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, ← WithTop.coe_nsmul, nsmul_eq_mul]
    _ ≤ ∑ i, ν (B (σ i) i) := Finset.sum_le_sum fun i _ => h _ _

variable {𝕀 : Type*} [CommRing 𝕀] {K : Type*} [Field K] [Algebra 𝕀 K] [IsFractionRing 𝕀 K]
  {Ksp : Type*} [Field Ksp] {φ : 𝕀 →+* Ksp}
variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {r : ℕ}

local notation "σ" => Fin (numParams a a' z)

/-- `det Inc_I(q) = 1` for the support `I` of the stabilizer Lie algebra (Lemma 2.16). -/
theorem det_formalMatZ_allowed (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a') :
    ((formalMatZ a a' z).submatrix (fun e : AllowedPos z => e.val) id).det = 1 := by
  let q : σ → MvPolynomial σ ℤ := X
  let x := xPart (paramCount a z) q
  let y := yPart (paramCount a z) q
  change ((paramMatrix a a' z q).submatrix (fun e : AllowedPos z => e.val) id).det = 1
  rw [← Incidence.operator_eq_paramMatrix]
  exact Incidence.det_supportSquare (isLowerUni_shearX ha x)
    (Incidence.columnCoeffs_lowerUni ha' y)

/-- The polynomial incidence matrix over `K_sp[q]`. -/
abbrev incPoly (Ksp : Type*) [Field Ksp] (a a' z : Equiv.Perm (Fin n)) :
    Matrix (LowerPos n) (AllowedPos z) (MvPolynomial (Fin (numParams a a' z)) Ksp) :=
  (formalMatZ a a' z).map (MvPolynomial.map (Int.castRingHom Ksp))

/-- The determinant of the block rows `P_I` specializes to `det(Inc_I(q) ⊗ Id_r)`. -/
theorem map_det_blockRows (P : Matrix (LowerPos n × Fin r) (AllowedPos z × Fin r)
    (MvPolynomial σ 𝕀)) (hP : P.map (MvPolynomial.map φ) = incPoly Ksp a a' z ⊗ₖ 1)
    (I : AllowedPos z → LowerPos n) :
    MvPolynomial.map φ (blockRows P I).det = ((incPoly Ksp a a' z).submatrix I id).det ^ r := by
  have h := (MvPolynomial.map φ).map_det (blockRows P I)
  rw [h, RingHom.mapMatrix_apply]
  change ((blockRows (P.map (MvPolynomial.map φ)) I)).det = _
  rw [hP, incidence_blockRows, det_kronecker, det_one, one_pow, mul_one, Fintype.card_fin]

/-- **(5.17).** For all large `τ`, `ν_τ(det(P_I P_𝒜⁻¹)) = -ν_τ(det P_𝒜)`. -/
theorem anchor_determinant_valuation (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a') (ord : AddValuation K (WithTop ℝ))
    (hord : OrdSeparates φ ord) (γ : σ → ℝ) (A : AllowedPos z → LowerPos n)
    (P : Matrix (LowerPos n × Fin r) (AllowedPos z × Fin r) (MvPolynomial σ 𝕀))
    (hP : P.map (MvPolynomial.map φ) = incPoly Ksp a a' z ⊗ₖ 1) :
    ∃ τ₁ : ℝ, ∀ τ ≥ τ₁, specGauss ord γ τ
      (blockRows (P.map (genFrac K σ)) (fun e : AllowedPos z => e.val) *
        (blockRows (P.map (genFrac K σ)) A)⁻¹).det =
      -specGauss ord γ τ (blockRows (P.map (genFrac K σ)) A).det := by
  let f := (blockRows P (fun e : AllowedPos z => e.val)).det
  have hI : ((incPoly Ksp a a' z).submatrix (fun e : AllowedPos z => e.val) id).det = 1 := by
    have h := (MvPolynomial.map (Int.castRingHom Ksp)).map_det
      ((formalMatZ a a' z).submatrix (fun e : AllowedPos z => e.val) id)
    rw [det_formalMatZ_allowed ha ha', map_one] at h
    exact h.symm
  have hf : MvPolynomial.map φ f = 1 := by
    rw [map_det_blockRows P hP, hI, one_pow]
  obtain ⟨τ₁, hτ₁⟩ := eventually_specGauss_poly (K := K) hord γ f (by rw [hf]; exact one_ne_zero)
  refine ⟨τ₁, fun τ hτ => ?_⟩
  have hgen : genFrac K σ f = (blockRows (P.map (genFrac K σ)) fun e : AllowedPos z => e.val).det :=
    (genFrac K σ).map_det _
  have h0 : specGauss ord γ τ (genFrac K σ f) = 0 := by
    rw [hτ₁ τ hτ, spFrac, RingHom.comp_apply, hf, map_one, AddValuation.map_one]
  rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', AddValuation.map_mul, AddValuation.map_inv,
    ← hgen, h0, zero_add]


/-- **(5.18).** For all large `τ`, if every entry of `P P_𝒜⁻¹` has `ν_τ`-value at least `β`, then
`ν_τ(det P_𝒜) ≤ -Mr β`. -/
theorem anchor_determinant_upper_bound (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a') (ord : AddValuation K (WithTop ℝ))
    (hord : OrdSeparates φ ord) (γ : σ → ℝ) (A : AllowedPos z → LowerPos n)
    (P : Matrix (LowerPos n × Fin r) (AllowedPos z × Fin r) (MvPolynomial σ 𝕀))
    (hP : P.map (MvPolynomial.map φ) = incPoly Ksp a a' z ⊗ₖ 1)
    (hPA : (blockRows (P.map (genFrac K σ)) A).det ≠ 0) :
    ∃ τ₁ : ℝ, ∀ τ ≥ τ₁, ∀ β : ℝ, (∀ x y, (β : WithTop ℝ) ≤ specGauss ord γ τ
      ((P.map (genFrac K σ) * (blockRows (P.map (genFrac K σ)) A)⁻¹) x y)) →
      specGauss ord γ τ (blockRows (P.map (genFrac K σ)) A).det ≤
        ↑(-(Fintype.card (AllowedPos z × Fin r) * β)) := by
  obtain ⟨τ₁, hτ₁⟩ := anchor_determinant_valuation ha ha' ord hord γ A P hP
  refine ⟨τ₁, fun τ hτ β hβ => ?_⟩
  let ν := specGauss ord γ τ
  let PK := P.map (genFrac K σ)
  have hle := le_val_det ν (blockRows (PK * (blockRows PK A)⁻¹) fun e : AllowedPos z => e.val) β
    fun x y => hβ _ _
  change _ ≤ ν (blockRows PK (fun e : AllowedPos z => e.val) * (blockRows PK A)⁻¹).det at hle
  rw [hτ₁ τ hτ, ← coe_val0 ν hPA, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
    WithTop.coe_le_coe] at hle
  rw [← coe_val0 ν hPA, WithTop.coe_le_coe]
  linarith

private theorem entry_lower {x c t : WithTop ℝ} {c' t' : ℝ} (hc : c = ↑c') (ht : t = ↑t')
    (h : t ≤ x + c) : ((t' - c' : ℝ) : WithTop ℝ) ≤ x := by
  subst hc ht
  cases x using WithTop.recTopCoe
  · exact le_top
  · rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
    rw [WithTop.coe_le_coe]
    linarith

/-- Condition (i) of Lemma 5.15 forces `det Inc_𝒜(q) ≠ 0` over `K_sp`: otherwise
`ν_τ(det P_𝒜) → +∞`, against (5.18). -/
theorem anchor_invertible_of_eventual (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a') (ord : AddValuation K (WithTop ℝ))
    (hord : OrdSeparates φ ord) (γ : σ → ℝ) (A : AllowedPos z → LowerPos n) (hr : 0 < r)
    (P : Matrix (LowerPos n × Fin r) (AllowedPos z × Fin r) (MvPolynomial σ 𝕀))
    (hP : P.map (MvPolynomial.map φ) = incPoly Ksp a a' z ⊗ₖ 1)
    (hPA : (blockRows (P.map (genFrac K σ)) A).det ≠ 0) (c : AllowedPos z → ℝ)
    (t : LowerPos n → ℝ)
    (h : ∃ τ₀ : ℝ, ∀ τ ≥ τ₀, ∀ p, anchorSpecMin K ord γ P A c τ p = ↑(t p)) :
    ((incPoly Ksp a a' z).submatrix A id).det ≠ 0 := by
  classical
  obtain ⟨τ₀, hτ₀⟩ := h
  obtain ⟨τ₁, hτ₁⟩ := anchor_determinant_upper_bound ha ha' ord hord γ A P hP hPA
  let PK := P.map (genFrac K σ)
  let Q := PK * (blockRows PK A)⁻¹
  let bmin : ℝ := -∑ x : LowerPos n × AllowedPos z, |t x.1 - c x.2|
  have hb (p : LowerPos n) (j : AllowedPos z) : bmin ≤ t p - c j := by
    have hs := Finset.single_le_sum (f := fun x : LowerPos n × AllowedPos z => |t x.1 - c x.2|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (p, j))
    have := neg_abs_le (t p - c j)
    change -(∑ x : LowerPos n × AllowedPos z, |t x.1 - c x.2|) ≤ _
    linarith
  have hentry (τ : ℝ) (hτ : τ ≥ τ₀) (x : LowerPos n × Fin r) (y : AllowedPos z × Fin r) :
      (bmin : WithTop ℝ) ≤ specGauss ord γ τ (Q x y) := by
    have hm := hτ₀ τ hτ x.1
    unfold anchorSpecMin blockAnchorMin at hm
    have h1 := hm.symm.trans_le (Finset.inf_le (f := fun j : AllowedPos z =>
      (Finset.univ.inf fun ij : Fin r × Fin r => specGauss ord γ τ (Q (x.1, ij.1) (j, ij.2))) +
        ↑(c j)) (Finset.mem_univ y.1))
    have h2 := Finset.inf_le (f := fun ij : Fin r × Fin r =>
      specGauss ord γ τ (Q (x.1, ij.1) (y.1, ij.2))) (Finset.mem_univ (x.2, y.2))
    have h3 := entry_lower rfl rfl (h1.trans (add_le_add_left h2 _))
    exact (WithTop.coe_le_coe.mpr (hb x.1 y.1)).trans h3
  intro h0
  have hz : MvPolynomial.map φ (blockRows P A).det = 0 := by
    rw [map_det_blockRows P hP, h0, zero_pow hr.ne']
  let C : ℝ := -(Fintype.card (AllowedPos z × Fin r) * bmin)
  obtain ⟨τ, hτ1, hτ2⟩ := ((eventually_le_specGauss_poly (K := K) hord γ _ hz (C + 1)).and
    (eventually_ge_atTop (max τ₀ τ₁))).exists
  have hup := hτ₁ τ (le_of_max_le_right hτ2) bmin
    (hentry τ (le_of_max_le_left hτ2))
  have hgen : genFrac K σ (blockRows P A).det = (blockRows PK A).det :=
    (genFrac K σ).map_det _
  rw [hgen] at hτ1
  have := WithTop.coe_le_coe.mp (hτ1.trans hup)
  linarith

end

end Counting.Spec
