module

public import SchubertCounting.Paper.CountingBitStepSetup
public import SchubertCounting.Paper.CountingFixedJoinScalarTensorTransfer
public import SchubertCounting.Paper.CountingFixedJoinIntrinsicBound
public import SchubertCounting.Paper.CountingPreserveOutput

/-! # Splitting `𝔅` at the generic tuple: the determinants in the proof of Lemma 8.3

The proof of Lemma 8.3 splits `𝔅` by a representation `ρ : 𝔅 → Mat_J(F)` and takes ordinary
determinants of `A(𝖦)` and of the bordered matrix `[[A(𝖦), Id ⊗ η_c], [Id ⊗ η_r, 0]]` over
`F(𝖦)((π))`.

* `split_genEval`: after splitting and grouping the coordinates, `A(𝖦)` becomes the evaluation of
  the split coefficients at the tuple of generic matrices over `F(𝖦)`.
* `split_genOut`: the Schur complement of the split `A(𝖦)` in the split border is the split
  output `f(𝖦)`.
* `split_border_detOrder`: the determinant order of the split border is that of the split
  `A(𝖦)` plus that of the Schur complement.
* `isOrdDet_flat_of_init`: a matrix with invertible initial matrix and minimum entry order `δ`
  splits to a matrix of determinant order `δ` times its size.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar GaussSeries

noncomputable section

section Flat

variable {E S : Type*} [DivisionRing E] [DivisionRing S] {J : Type*} [Fintype J] [DecidableEq J]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem isUnit_flatMap (φ : E →+* Matrix J J S) {A : Matrix ι ι E} (hA : IsUnit A) :
    IsUnit (flatMat (A.map φ)) := by
  obtain ⟨A, rfl⟩ := hA
  refine ⟨⟨flatMat (A.val.map φ), flatMat ((A⁻¹).val.map φ), ?_, ?_⟩, rfl⟩
  · rw [← flatMatBlk_mul, ← Matrix.map_mul, A.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), flatMatBlk_one]
  · rw [← flatMatBlk_mul, ← Matrix.map_mul, A.inv_mul,
      Matrix.map_one _ (map_zero _) (map_one _), flatMatBlk_one]

/-- A matrix over `E((π))` with minimum entry order `δ` and invertible initial matrix becomes,
after representing the coefficients by `J × J` matrices, a matrix of determinant order `δ` times
its size. -/
theorem isOrdDet_flat_of_init (φ : E →+* Matrix J J S) {M : Matrix ι ι (Laur E)} {d : ℤ}
    (hd : minOrd M = d) (hI : IsUnit (initMat M)) :
    IsOrdDet (laurRegularFlat φ M) (Fintype.card (ι × J) * d) := by
  obtain ⟨hInt, -⟩ := scaled_of_minOrd hd
  set M₀ := (piPow (-d) : Laur E) • M with hM₀
  have hred : redMat (laurRegularFlat φ M₀) = flatMat ((redMat M₀).map φ) :=
    Matrix.ext fun p q => coeff_laurRegularFlat φ M₀ p q 0
  have hU : IsUnit (redMat (laurRegularFlat φ M₀)) := by
    rw [hred]
    exact isUnit_flatMap φ (initMat_eq hd ▸ hI)
  have h0 : IsOrdDet (laurRegularFlat φ M₀) 0 :=
    (isIntUnit_of_isUnit_redMat (laurRegularFlat_isIntMat φ hInt) hU).isOrdDet
  have hM : laurRegularFlat φ M =
      diagonal (fun _ => (piPow d : Laur S)) * laurRegularFlat φ M₀ := by
    refine Matrix.ext fun p q => ?_
    rw [Matrix.diagonal_mul]
    change splitSeriesHom φ (M p.1 q.1) p.2 q.2 =
      piPow d * splitSeriesHom φ ((piPow (-d) : Laur E) * M p.1 q.1) p.2 q.2
    rw [map_mul, splitSeriesHom_piPow, Matrix.diagonal_mul, ← mul_assoc, piPow_mul,
      add_neg_cancel, piPow_zero, one_mul]
  rw [hM]
  simpa using h0.scale d

/-- Representing the coefficients reflects invertibility. -/
theorem isUnit_of_flat [Nonempty J] (φ : E →+* Matrix J J S) {M : Matrix ι ι (Laur E)}
    (h : IsUnit (laurRegularFlat φ M)) : IsUnit M := by
  change IsUnit (flatMat (M.map (splitSeriesHom φ))) at h
  have hRank := rightRank_add_rightNullity (flatMat (M.map (splitSeriesHom φ)))
  rw [(isUnit_iff_rightNullity_eq_zero _).mp h, add_zero, rightRank_flatMat_map_eq,
    Fintype.card_prod] at hRank
  have hA := Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := J)) hRank
  have hNull := rightRank_add_rightNullity M
  rw [hA] at hNull
  exact (isUnit_iff_rightNullity_eq_zero _).mpr (by omega)

/-- Representing the coefficients preserves invertibility. -/
theorem isUnit_flat (φ : E →+* Matrix J J S) {M : Matrix ι ι (Laur E)} (h : IsUnit M) :
    IsUnit (laurRegularFlat φ M) := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨⟨laurRegularFlat φ u.val, laurRegularFlat φ (u⁻¹).val, ?_, ?_⟩, rfl⟩
  · rw [← laurRegularFlat_mul, u.mul_inv, laurRegularFlat_one]
  · rw [← laurRegularFlat_mul, u.inv_mul, laurRegularFlat_one]

end Flat

section Generic

attribute [local instance] scalarCoordinateOrder scalarCoordinateWF

variable {D F J : Type} [DivisionRing D] [Field F] [Fintype J] [DecidableEq J] {m a H : ℕ}

/-- Splitting a Laurent matrix and then enlarging the scalars to `F(𝖦)`. -/
theorem flat_splitGenericExtend (ρ : D →+* Matrix J J F) {r c : Type*}
    (X : Matrix r c (Laur D)) :
    laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ) X =
      (laurRegularFlat ρ X).map
        (mapL (algebraMap F (RationalVarField F (FoldedPassiveVar m H)))) := by
  refine Matrix.ext fun p q => laur_ext fun t => ?_
  rw [coeff_laurRegularFlat, Matrix.map_apply, coeffL_mapL, coeff_laurRegularFlat]
  rfl

private theorem split_mapL_const (ρ : D →+* Matrix J J F) (x : Laur D) :
    splitSeriesHom (splitCentralFraction (ι := FoldedPassiveVar m H) ρ)
        (mapL foldedFractionConst x) =
      splitSeriesHom (splitGenericExtend (h := H) (ι := Fin m) ρ) x := by
  refine Matrix.ext fun i j => laur_ext fun t => ?_
  change splitCentralFraction (ι := FoldedPassiveVar m H) ρ
      (coeffL (mapL foldedFractionConst x) t) i j =
    splitGenericExtend (h := H) (ι := Fin m) ρ (coeffL x t) i j
  rw [coeffL_mapL, foldedFraction_split_const]
  rfl

/-- Splitting the generic evaluation: grouping the coordinates turns the split `A(𝖦)` into the
evaluation of the split coefficients at the generic matrices over `F(𝖦)`. -/
theorem split_genEval (ρ : D →+* Matrix J J F)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) :
    (laurRegularFlat (splitCentralFraction (ι := FoldedPassiveVar m H) ρ)
        (genEval A H)).submatrix (scalarSplitIndex (Fin a) J H) (scalarSplitIndex (Fin a) J H) =
      splitLaurentPencil (splitGenericExtend (h := H) (ι := Fin m) ρ) splitGenericTuple A := by
  rw [genEval, scalarCentralTensor_split]
  unfold splitLaurentPencil
  exact congrArg (fun C => letterTensorLaur (RingHom.id _) C splitGenericTuple)
    (funext fun l => (flat_splitGenericExtend ρ (A l)).symm)

private theorem flat_map_const (ρ : D →+* Matrix J J F) {r c : Type*}
    (X : Matrix r c (Laur D)) :
    laurRegularFlat (splitCentralFraction (ι := FoldedPassiveVar m H) ρ)
        (X.map (mapL foldedFractionConst)) =
      laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ) X :=
  Matrix.ext fun p q => by
    change splitSeriesHom _ (mapL foldedFractionConst (X p.1 q.1)) p.2 q.2 = _
    rw [split_mapL_const]
    rfl

/-- The coordinates of the split output: `(((), x), p) ↦ (p, x)`. -/
def outSplitIndex (J : Type) (H : ℕ) : ((Unit × J) × Fin H) ≃ (Fin H × J) :=
  (scalarSplitIndex Unit J H).trans ((Equiv.uniqueProd (Fin H) Unit).prodCongr (Equiv.refl J))

private theorem genOut_submatrix (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (ηr ηc : Fin a → Laur D) :
    genOut A H ηr ηc =
      (rankKronR (h := H) ((replicateRow Unit ηr).map (mapL foldedFractionConst)) *
        Ring.inverse (genEval A H) *
        rankKronR (h := H) ((replicateCol Unit ηc).map (mapL foldedFractionConst))).submatrix
          (fun i => ((), i)) (fun j => ((), j)) := by
  rw [genOut, outMat, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  congr 2

private theorem flat_inverse_split (ρ : D →+* Matrix J J F)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (hA : IsUnit (genEval A H)) :
    (laurRegularFlat (splitCentralFraction (ι := FoldedPassiveVar m H) ρ)
        (Ring.inverse (genEval A H))).submatrix (scalarSplitIndex (Fin a) J H)
        (scalarSplitIndex (Fin a) J H) =
      Ring.inverse
        (splitLaurentPencil (splitGenericExtend (h := H) (ι := Fin m) ρ) splitGenericTuple A) := by
  rw [← split_genEval ρ A]
  obtain ⟨u, hu⟩ := hA
  let e := scalarSplitIndex (Fin a) J H
  let φ := splitCentralFraction (ι := FoldedPassiveVar m H) ρ
  have h1 : (laurRegularFlat φ u.val).submatrix e e * (laurRegularFlat φ (u⁻¹).val).submatrix e e
      = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective, ← laurRegularFlat_mul, u.mul_inv,
      laurRegularFlat_one, Matrix.submatrix_one_equiv]
  have h2 : (laurRegularFlat φ (u⁻¹).val).submatrix e e * (laurRegularFlat φ u.val).submatrix e e
      = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective, ← laurRegularFlat_mul, u.inv_mul,
      laurRegularFlat_one, Matrix.submatrix_one_equiv]
  rw [← hu, Ring.inverse_unit]
  exact (Ring.inverse_unit ⟨_, _, h1, h2⟩).symm

/-- The split output `f(𝖦)`: in grouped coordinates it is the Schur complement of the split
`A(𝖦)` in the split bordered matrix. -/
theorem split_genOut (ρ : D →+* Matrix J J F)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (hA : IsUnit (genEval A H))
    (ηr ηc : Fin a → Laur D) :
    rankKronR (h := H) (laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ)
        (replicateRow Unit ηr)) *
      Ring.inverse
        (splitLaurentPencil (splitGenericExtend (h := H) (ι := Fin m) ρ) splitGenericTuple A) *
      rankKronR (h := H) (laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ)
        (replicateCol Unit ηc)) =
      (laurRegularFlat (splitCentralFraction (ι := FoldedPassiveVar m H) ρ)
        (genOut A H ηr ηc)).submatrix (outSplitIndex J H) (outSplitIndex J H) := by
  let φ := splitCentralFraction (ι := FoldedPassiveVar m H) ρ
  let eA := scalarSplitIndex (Fin a) J H
  let eU := scalarSplitIndex Unit J H
  have hsub : (laurRegularFlat φ (genOut A H ηr ηc)).submatrix (outSplitIndex J H)
      (outSplitIndex J H) =
      (laurRegularFlat φ (rankKronR (h := H) ((replicateRow Unit ηr).map
        (mapL foldedFractionConst)) * Ring.inverse (genEval A H) *
        rankKronR (h := H) ((replicateCol Unit ηc).map (mapL foldedFractionConst)))).submatrix
          eU eU := by
    rw [genOut_submatrix]
    rfl
  rw [hsub, laurRegularFlat_mul, laurRegularFlat_mul,
    Matrix.submatrix_mul _ _ _ eA _ eA.bijective, Matrix.submatrix_mul _ _ _ eA _ eA.bijective,
    scalarRegularFlat_kron, scalarRegularFlat_kron, flat_map_const, flat_map_const,
    flat_inverse_split ρ A hA]

private theorem flat_border (ρ : D →+* Matrix J J F)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (B : Matrix (Fin a) Unit (Laur D))
    (U : Matrix Unit (Fin a) (Laur D)) (l : Option (Fin m)) :
    (laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ)
        (borderPencil A B U 0 l)).submatrix (Equiv.sumProdDistrib (Fin a) Unit J).symm
        (Equiv.sumProdDistrib (Fin a) Unit J).symm =
      borderPencil (fun l => laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ) (A l))
        (laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ) B)
        (laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ) U) 0 l := by
  refine Matrix.ext fun p q => ?_
  rcases p with ⟨i, x⟩ | ⟨i, x⟩ <;> rcases q with ⟨j, y⟩ | ⟨j, y⟩ <;> cases l <;>
    simp [borderPencil, laurRegularFlat, flatMat]

private theorem split_border_blocks (ρ : D →+* Matrix J J F)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (B : Matrix (Fin a) Unit (Laur D))
    (U : Matrix Unit (Fin a) (Laur D)) :
    ∃ E : ((Fin a × J) × Fin H) ⊕ ((Unit × J) × Fin H) ≃ ((Fin a ⊕ Unit) × J) × Fin H,
      (splitLaurentPencil (splitGenericExtend (h := H) (ι := Fin m) ρ) splitGenericTuple
        (borderPencil A B U 0)).submatrix E E =
      fromBlocks (splitLaurentPencil (splitGenericExtend (h := H) (ι := Fin m) ρ)
          splitGenericTuple A)
        (rankKronR (h := H) (laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ) B))
        (rankKronR (h := H) (laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ) U))
        0 := by
  let ρ' := splitGenericExtend (h := H) (ι := Fin m) ρ
  let δ := (Equiv.sumProdDistrib (Fin a) Unit J).symm
  let σ := (Equiv.sumProdDistrib (Fin a × J) (Unit × J) (Fin H)).symm
  refine ⟨σ.trans (Equiv.prodCongr δ (Equiv.refl (Fin H))), ?_⟩
  have hc : borderPencil (fun l => laurRegularFlat ρ' (A l)) (laurRegularFlat ρ' B)
      (laurRegularFlat ρ' U) 0 = fun l => (laurRegularFlat ρ' (borderPencil A B U 0 l)).submatrix
        δ δ := (funext (flat_border ρ A B U)).symm
  have hb := letterTensorLaur_border (RingHom.id _) (splitGenericTuple (k := F) (h := H)
    (ι := Fin m)) rfl (fun l => laurRegularFlat ρ' (A l)) (laurRegularFlat ρ' B)
    (laurRegularFlat ρ' U) 0
  have hid {r c : Type} (X : Matrix r c (Laur (FractionRing (MvPolynomial (Fin m × Fin H × Fin H)
      F)))) : X.map (mapL (RingHom.id _)) = X := Matrix.ext fun _ _ => laur_ext fun _ => rfl
  have hz : rankKronR (h := H) (0 : Matrix (Unit × J) (Unit × J)
      (Laur (FractionRing (MvPolynomial (Fin m × Fin H × Fin H) F)))) = 0 :=
    Matrix.ext fun _ _ => by simp [rankKronR]
  rw [hc, hid, hid, hid, hz] at hb
  unfold splitLaurentPencil
  rw [← hb]
  exact Matrix.ext fun _ _ => rfl

/-- **The split border.** The determinant order of the split bordered matrix is the determinant
order of the split `A(𝖦)` plus that of its Schur complement. -/
theorem split_border_detOrder (ρ : D →+* Matrix J J F)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (B : Matrix (Fin a) Unit (Laur D))
    (U : Matrix Unit (Fin a) (Laur D)) {d : ℤ}
    (hd : IsOrdDet
      (splitLaurentPencil (splitGenericExtend (h := H) (ι := Fin m) ρ) splitGenericTuple A) d) :
    detOrder (splitLaurentPencil (splitGenericExtend (h := H) (ι := Fin m) ρ) splitGenericTuple
        (borderPencil A B U 0)) =
      (d : WithTop ℤ) + detOrder
        (rankKronR (h := H) (laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ) U) *
          Ring.inverse (splitLaurentPencil (splitGenericExtend (h := H) (ι := Fin m) ρ)
            splitGenericTuple A) *
          rankKronR (h := H) (laurRegularFlat (splitGenericExtend (h := H) (ι := Fin m) ρ) B)) := by
  obtain ⟨E, hE⟩ := split_border_blocks ρ A B U
  rw [← detOrder_submatrix_equiv _ E, hE]
  obtain ⟨u, hu⟩ := hd.isUnit
  rw [← hu] at hd ⊢
  rw [detOrder_inverse_border u hd, Ring.inverse_unit]

end Generic

end

end Counting.BitStep
