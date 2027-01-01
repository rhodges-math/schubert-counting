module

public import SchubertCounting.Paper.CountingPerturbTraceCompare
public import SchubertCounting.Paper.CountingPerturbThirdFlagCenter

/-! # The prefix determinants of `𝓗` on the rows `a([ℓ])` are constant

For this choice of `I` we have `f_{ℓ,I} = 1` identically. Write `X P_{w₀w}` as an upper
triangular matrix times `P_{w₀u}` times an upper triangular matrix, using `F• ∈ B⁺P_{w₀u}E•`. On
the rows in `I` the first factor contributes, up to ordering, the determinant of its principal
submatrix on those rows. Multiplication on the left by the upper unitriangular `U⁻¹` preserves all
its diagonal blocks and hence this determinant. The right factor contributes the fixed
determinant of its first `ℓ` rows and columns.

* `det_flatBlk_tri_inj`: a matrix of blocks, triangular for an injective key into `Fin n`, has
  determinant the product of the determinants of its diagonal blocks.
* `submatrix_mul_perm_upper`: on the columns `[ℓ]`, `P_a B₂` is supported on the rows `a([ℓ])`.
* `prefixDet_fixed`: for `W` upper unitriangular and `B₁, B₂` upper triangular,
  `det (W B₁ P_a B₂)_{a([ℓ]),[ℓ]} = ∏ det (B₁)_{a(s),a(s)} · ∏ det (B₂)_{s,s}`.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

section Ring

variable {R : Type*} [CommRing R] {n h : ℕ}

/-- The determinant of a flattened `1 × 1` matrix of blocks. -/
theorem det_flatBlk_unique {ι : Type*} [Unique ι] [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι (Matrix (Fin h) (Fin h) R)) : (flatBlk X).det = (X default default).det := by
  let e : Fin h ≃ Fin h × ι :=
    { toFun := fun x => (x, default), invFun := fun p => p.1, left_inv := fun _ => rfl,
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _) }
  rw [← det_submatrix_equiv_self e]
  rfl

/-- **Triangular matrices of blocks for an injective key**: if `X x y = 0` whenever
`e y < e x` for an injective `e`, then `det X` is the product of the determinants of the diagonal
blocks. -/
theorem det_flatBlk_tri_inj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι (Matrix (Fin h) (Fin h) R)) (e : ι → Fin n) (he : Function.Injective e)
    (hX : ∀ x y, e y < e x → X x y = 0) : (flatBlk X).det = ∏ x, (X x x).det := by
  classical
  rw [det_flatBlk_triangular X e hX]
  have hout : ∀ α ∉ Finset.univ.image e, (flatBlk (X.toSquareBlock e α)).det = 1 := by
    intro α hα
    have : IsEmpty (Fin h × {x // e x = α}) := by
      refine ⟨fun p => hα (Finset.mem_image.2 ⟨p.2.1, Finset.mem_univ _, p.2.2⟩)⟩
    exact Matrix.det_isEmpty
  rw [← Finset.prod_subset (Finset.subset_univ _) fun α _ hα => hout α hα,
    Finset.prod_image fun x _ y _ hxy => he hxy]
  refine Finset.prod_congr rfl fun x _ => ?_
  have : Unique {y // e y = e x} :=
    { default := ⟨x, rfl⟩, uniq := fun y => Subtype.ext (he y.2) }
  have hd : ((default : {y // e y = e x}) : ι) = x := he (default : {y // e y = e x}).2
  rw [det_flatBlk_unique, Matrix.toSquareBlock_def, Matrix.toBlock_apply, hd]

/-- **On the columns `[ℓ]`, `P_a B₂` lives on the rows `a([ℓ])`**: for `B₂` upper triangular,
`(Y P_a B₂)_{a([ℓ]),[ℓ]} = Y_{a([ℓ]),a([ℓ])} (B₂)_{[ℓ],[ℓ]}`. -/
theorem submatrix_mul_perm_upper (Y B₂ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (hB₂ : IsUpper B₂) (a : Equiv.Perm (Fin n)) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    (Y * (permBlock a * B₂)).submatrix (a ∘ Fin.castLE hℓ) (Fin.castLE hℓ) =
      Y.submatrix (a ∘ Fin.castLE hℓ) (a ∘ Fin.castLE hℓ) *
        B₂.submatrix (Fin.castLE hℓ) (Fin.castLE hℓ) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, Function.comp_apply]
  simp_rw [permBlock_mul_apply]
  rw [← Equiv.sum_comp a]
  simp_rw [Equiv.symm_apply_apply]
  let emb : Fin ℓ ↪ Fin n := ⟨Fin.castLE hℓ, Fin.castLE_injective hℓ⟩
  symm
  rw [show (∑ k : Fin ℓ, Y (a (Fin.castLE hℓ i)) (a (Fin.castLE hℓ k)) *
      B₂ (Fin.castLE hℓ k) (Fin.castLE hℓ j)) =
      ∑ k ∈ Finset.univ.map emb, Y (a (Fin.castLE hℓ i)) (a k) * B₂ k (Fin.castLE hℓ j) from
        (Finset.sum_map Finset.univ emb fun k =>
          Y (a (Fin.castLE hℓ i)) (a k) * B₂ k (Fin.castLE hℓ j)).symm]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  have hkl : ℓ ≤ k.val := by
    by_contra hlt
    exact hk (Finset.mem_map.2 ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [hB₂ k (Fin.castLE hℓ j) (by simp only [Fin.lt_def, Fin.val_castLE]; omega), mul_zero]

/-- The diagonal blocks of `W B₁` are those of `B₁` for `W` upper unitriangular. -/
theorem upperUni_mul_diag {W B₁ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hW : IsUpperUni W) (hB₁ : IsUpper B₁) (α : Fin n) : (W * B₁) α α = B₁ α α := by
  rw [Matrix.mul_apply, Finset.sum_eq_single α]
  · rw [hW.2 α, one_mul]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h1 | h1
    · rw [hW.1 α k h1, zero_mul]
    · rw [hB₁ k α h1, mul_zero]
  · simp

/-- **The prefix determinant on the rows `a([ℓ])`** of `W B₁ P_a B₂` (`W` upper unitriangular,
`B₁, B₂` upper triangular) is the product of the diagonal determinants of `B₁` on `a([ℓ])` and of
`B₂` on `[ℓ]`; in particular it does not depend on `W`. -/
theorem prefixDet_fixed {W B₁ B₂ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hW : IsUpperUni W) (hB₁ : IsUpper B₁) (hB₂ : IsUpper B₂) (a : Equiv.Perm (Fin n)) {ℓ : ℕ}
    (hℓ : ℓ ≤ n) :
    prefixDet (W * (B₁ * (permBlock a * B₂))) hℓ (a ∘ Fin.castLE hℓ) =
      (∏ s : Fin ℓ, (B₁ (a (Fin.castLE hℓ s)) (a (Fin.castLE hℓ s))).det) *
        ∏ s : Fin ℓ, (B₂ (Fin.castLE hℓ s) (Fin.castLE hℓ s)).det := by
  have hinj : Function.Injective (a ∘ Fin.castLE hℓ) := a.injective.comp (Fin.castLE_injective hℓ)
  have hWB : IsUpper (W * B₁) := IsUpper.mul hW.1 hB₁
  rw [prefixDet, ← Matrix.mul_assoc, submatrix_mul_perm_upper _ _ hB₂, flatBlk_mul,
    Matrix.det_mul]
  congr 1
  · rw [det_flatBlk_tri_inj ((W * B₁).submatrix (a ∘ Fin.castLE hℓ) (a ∘ Fin.castLE hℓ))
      (a ∘ Fin.castLE hℓ) hinj fun x y hxy => hWB _ _ hxy]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Matrix.submatrix_apply, upperUni_mul_diag hW hB₁]
    rfl
  · rw [det_flatBlk_tri_inj (B₂.submatrix (Fin.castLE hℓ) (Fin.castLE hℓ)) (Fin.castLE hℓ)
      (Fin.castLE_injective hℓ) fun x y hxy => hB₂ _ _ hxy]
    rfl

end Ring

section Series

variable {K σ : Type*} [Field K] {n h : ℕ}

/-- `scalarBlk` as a ring homomorphism. -/
noncomputable def scalarBlkHom (K σ : Type*) [Field K] (h : ℕ) :
    K →+* Matrix (Fin h) (Fin h) (MvPowerSeries σ K) :=
  (Matrix.scalar (Fin h)).comp (C (σ := σ) (R := K))

/-- `scalarBlkHom` sends `x` to the scalar block `x I_h`. -/
theorem scalarBlkHom_apply (x : K) :
    scalarBlkHom K σ h x = (scalarBlk x : Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) := by
  ext i j
  simp [scalarBlkHom, scalarBlk, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

/-- The determinant of a scalar block `x I_h` is `x^h`. -/
theorem det_scalarBlk (x : K) :
    (scalarBlk x : Matrix (Fin h) (Fin h) (MvPowerSeries σ K)).det = C (x ^ h) := by
  rw [← scalarBlkHom_apply, scalarBlkHom, RingHom.comp_apply, Matrix.scalar_apply,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]

end Series

end Counting
