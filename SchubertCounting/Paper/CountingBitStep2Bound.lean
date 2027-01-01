module

public import SchubertCounting.Paper.CountingBitStep2Split

/-! # Lemma 8.3: the change of the generic output order under one bit, for `a ≤ s`

The proof: split `𝔅` by `ρ : 𝔅 → Mat_J(F)` and take ordinary determinants of `A(𝖦)` and of the
bordered matrix `[[A(𝖦), Id ⊗ η_c], [Id ⊗ η_r, 0]]` over `F(𝖦)((π))`. By Proposition 7.48 the
initial matrix of `f(𝖦)` is invertible when `f(𝖦) ≠ 0`, so by the Schur complement the two
determinant orders differ by `h |J| δ`, where `δ` is the minimum entry order of `f(𝖦)`
(`split_border_detOrder`, `isOrdDet_flat_of_init`). Comparing coefficients of monomials in the
entries of the generic matrices, the bit change (8.2) raises both determinant orders by amounts in
`[0, a h |J|]` (`FixedJoin.ordinaryAffine_det_bit`, `FixedJoin.ordinaryAffine_border_bit`), and the
same monomial supports show that `A'(𝖦)` is invertible and that `f(𝖦)`, `f'(𝖦)` vanish together.

The only input from §7.3 is the invertibility of the initial matrices at `𝖦`
(`GenericInitial`), which Proposition 7.48 gives for all pencils of size `1 ≤ a ≤ s`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar GaussSeries HahnSeries

noncomputable section

attribute [local instance] scalarCoordinateOrder scalarCoordinateWF

variable {D F J : Type} [DivisionRing D] [Field F] [Fintype J] [DecidableEq J] {m a H : ℕ}

variable (D m) in
/-- **The initial matrices at `𝖦` (Proposition 7.48)** for pencils of size `a` at generic size
`H`: whenever `A(𝖦)` is invertible and `f(𝖦) ≠ 0`, the initial matrix `in_π(f(𝖦))` is
invertible. -/
def GenericInitial (H a : ℕ) : Prop :=
  ∀ A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D), IsUnit (genEval A H) →
    ∀ ηr ηc : Fin a → Laur D, genOut A H ηr ηc ≠ 0 → IsUnit (initMat (genOut A H ηr ηc))

private theorem isUnit_submatrix_iff {R : Type*} [Ring R] {n o : Type*} [Fintype n]
    [DecidableEq n] [Fintype o] [DecidableEq o] (M : Matrix n n R) (e : o ≃ n) :
    IsUnit (M.submatrix e e) ↔ IsUnit M :=
  MulEquiv.isUnit_map (Matrix.reindexRingEquiv R e.symm)

private theorem split_isUnit_iff (ρ : D →+* Matrix J J F) [Nonempty J]
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) :
    IsUnit (splitLaurentPencil (splitGenericExtend (h := H) (ι := Fin m) ρ) splitGenericTuple A)
      ↔ IsUnit (genEval A H) := by
  rw [← split_genEval ρ A, isUnit_submatrix_iff]
  exact ⟨isUnit_of_flat _, isUnit_flat _⟩

private theorem flat_zero {E S ι : Type*} [DivisionRing E] [DivisionRing S]
    (φ : E →+* Matrix J J S) :
    laurRegularFlat φ (0 : Matrix ι ι (Laur E)) = 0 :=
  Matrix.ext fun p q => by simp [laurRegularFlat, flatMat]

/-- The determinant order of the split output: `+∞` exactly when `f(𝖦) = 0`, and `H |J| δ` when
`f(𝖦)` has minimum entry order `δ`. -/
theorem detOrder_split_genOut (ρ : D →+* Matrix J J F) [Nonempty J]
    (hI : GenericInitial D m H a) (hH : 0 < H)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (hA : IsUnit (genEval A H))
    (ηr ηc : Fin a → Laur D) :
    (detOrder (laurRegularFlat (splitCentralFraction (ι := FoldedPassiveVar m H) ρ)
        (genOut A H ηr ηc)) = ⊤ ↔ genOut A H ηr ηc = 0) ∧
      ∀ δ : ℤ, minOrd (genOut A H ηr ηc) = δ →
        detOrder (laurRegularFlat (splitCentralFraction (ι := FoldedPassiveVar m H) ρ)
          (genOut A H ηr ηc)) = ((Fintype.card (Fin H × J) * δ : ℤ) : WithTop ℤ) := by
  have hfin : ∀ δ : ℤ, minOrd (genOut A H ηr ηc) = δ →
      detOrder (laurRegularFlat (splitCentralFraction (ι := FoldedPassiveVar m H) ρ)
        (genOut A H ηr ηc)) = ((Fintype.card (Fin H × J) * δ : ℤ) : WithTop ℤ) := by
    intro δ hδ
    have hne : genOut A H ηr ηc ≠ 0 := fun h0 => by
      rw [h0, minOrd_zero] at hδ
      exact WithTop.top_ne_coe hδ
    exact detOrder_eq_finite (isOrdDet_flat_of_init _ hδ (hI A hA ηr ηc hne))
  refine ⟨⟨fun htop => ?_, fun h0 => ?_⟩, hfin⟩
  · by_contra hne
    obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (minOrd_ne_top hne)
    rw [hfin δ hδ.symm] at htop
    exact WithTop.coe_ne_top htop
  · rw [h0, flat_zero, detOrder_eq_top_iff]
    have : Nonempty (Fin H × J) := ⟨(⟨0, hH⟩, Classical.arbitrary J)⟩
    exact not_isUnit_zero

/-- The determinant order of the split bordered matrix `[[A(𝖦), Id ⊗ η_c], [Id ⊗ η_r, 0]]` is that
of the split `A(𝖦)` plus that of the split output. -/
theorem split_border_eq (ρ : D →+* Matrix J J F) [Nonempty J]
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (hA : IsUnit (genEval A H))
    (ηr ηc : Fin a → Laur D) :
    ∃ d : ℤ, detOrder (splitLaurentPencil (splitGenericExtend (h := H) (ι := Fin m) ρ)
        splitGenericTuple A) = d ∧
      detOrder (splitLaurentPencil (splitGenericExtend (h := H) (ι := Fin m) ρ) splitGenericTuple
        (borderPencil A (replicateCol Unit ηc) (replicateRow Unit ηr) 0)) =
        (d : WithTop ℤ) + detOrder (laurRegularFlat
          (splitCentralFraction (ι := FoldedPassiveVar m H) ρ) (genOut A H ηr ηc)) := by
  obtain ⟨d, hd⟩ := exists_isOrdDet ((split_isUnit_iff ρ A).mpr hA)
  refine ⟨d, detOrder_eq_finite hd, ?_⟩
  rw [split_border_detOrder ρ A _ _ hd, split_genOut ρ A hA, detOrder_submatrix_equiv]

private theorem card_split (a : ℕ) (J : Type) [Fintype J] (H : ℕ) :
    (Fintype.card ((Fin a × J) × Fin H) : ℤ) = a * Fintype.card (Fin H × J) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- **Lemma 8.3.** Let `A(𝖦)` be invertible at generic size `H > 0` and let `A'` be obtained by
the bit change (8.2). Assume the initial matrices of the outputs at `𝖦` are invertible for
pencils of size `a` (Proposition 7.48, `GenericInitial`), and let `ρ` split `𝔅`. Then `A'(𝖦)` is
invertible, and for every row `η_r` and column `η_c` the outputs `f(𝖦)` and `f'(𝖦)` are both zero
or have minimum entry orders differing by at most `a`. -/
theorem bitBound_of_initial (ρ : D →+* Matrix J J F) [Nonempty J] (hI : GenericInitial D m H a)
    (hH : 0 < H) (ha : 0 < a) : BitBound D m H a := by
  intro A ε hA
  let C₀ := splitGenericCoeffs (h := H) (ι := Fin m) ρ A
  let slot := splitGenericSlot (h := H) (ι := Fin m) (J := J) (m := Fin a)
  have hC₁ : splitGenericCoeffs (h := H) (ι := Fin m) ρ (bitPencil ε A) =
      ordinaryBitCoeffs ε C₀ := splitGenericCoeffs_bit ρ ε A
  have hSQ := ordinaryAffine_det_bit C₀ slot Prod.fst (fun _ _ _ => rfl) ε
  have hM₀ := gaussOrder_ordinarySplit (h := H) (ι := Fin m) ρ A
  have hM₁ := gaussOrder_ordinarySplit (h := H) (ι := Fin m) ρ (bitPencil ε A)
  rw [hC₁] at hM₁
  obtain ⟨d₀, hd₀⟩ := exists_isOrdDet ((split_isUnit_iff ρ A).mpr hA)
  have hA' : IsUnit (genEval (bitPencil ε A) H) := by
    rw [← split_isUnit_iff ρ, ← not_not (a := IsUnit _), ← detOrder_eq_top_iff, ← hM₁,
      gaussFun_eq_top_iff, ← MvPolynomial.support_eq_empty, hSQ.1, MvPolynomial.support_eq_empty,
      ← gaussFun_eq_top_iff (v := HahnSeries.addVal ℤ F), hM₀, detOrder_eq_finite hd₀]
    exact WithTop.coe_ne_top
  refine ⟨hA', fun ηr ηc => ?_⟩
  let Bc := replicateCol Unit ηc
  let Ur := replicateRow Unit ηr
  have hle : Fintype.card ((Unit × J) × Fin H) ≤ Fintype.card ((Fin a × J) × Fin H) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, one_mul]
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ ha
  have hR := ordinaryAffine_border_bit C₀ slot Prod.fst (fun _ _ _ => rfl) ε
    (splitBorderEnd (h := H) ρ Bc) (splitBorderEnd (h := H) ρ Ur) hle
  have hB₀ := gaussOrder_ordinarySplitBorder (h := H) (ι := Fin m) ρ A Bc Ur
  have hB₁ := gaussOrder_ordinarySplitBorder (h := H) (ι := Fin m) ρ (bitPencil ε A) Bc Ur
  rw [hC₁] at hB₁
  obtain ⟨e₀, he₀, hE₀⟩ := split_border_eq ρ A hA ηr ηc
  obtain ⟨e₁, he₁, hE₁⟩ := split_border_eq ρ (bitPencil ε A) hA' ηr ηc
  have hZ₀ := detOrder_split_genOut ρ hI hH A hA ηr ηc
  have hZ₁ := detOrder_split_genOut ρ hI hH (bitPencil ε A) hA' ηr ηc
  change gaussFun (addVal ℤ F) (Matrix.fromBlocks (ordinaryAffine C₀ slot)
    ((splitBorderEnd (h := H) ρ Bc).map MvPolynomial.C)
    ((splitBorderEnd (h := H) ρ Ur).map MvPolynomial.C) 0).det = _ at hB₀
  change gaussFun (addVal ℤ F) (Matrix.fromBlocks (ordinaryAffine (ordinaryBitCoeffs ε C₀) slot)
    ((splitBorderEnd (h := H) ρ Bc).map MvPolynomial.C)
    ((splitBorderEnd (h := H) ρ Ur).map MvPolynomial.C) 0).det = _ at hB₁
  have htop (e : ℤ) (x : WithTop ℤ) : (e : WithTop ℤ) + x = ⊤ ↔ x = ⊤ := by
    cases x using WithTop.recTopCoe <;> simp [← WithTop.coe_add]
  have k₀ := hZ₀.1
  rw [← htop e₀, ← hE₀, ← hB₀, gaussFun_eq_top_iff] at k₀
  have k₁ := hZ₁.1
  rw [← htop e₁, ← hE₁, ← hB₁, gaussFun_eq_top_iff] at k₁
  have hzero : genOut (bitPencil ε A) H ηr ηc = 0 ↔ genOut A H ηr ηc = 0 := by
    rw [← k₁, ← k₀, ← MvPolynomial.support_eq_empty, ← MvPolynomial.support_eq_empty, hR.1]
  refine ⟨hzero, fun hne => ?_⟩
  have hne' : genOut (bitPencil ε A) H ηr ηc ≠ 0 := fun h0 => hne (hzero.mp h0)
  obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (minOrd_ne_top hne)
  obtain ⟨δ', hδ'⟩ := WithTop.ne_top_iff_exists.mp (minOrd_ne_top hne')
  refine ⟨δ, δ', hδ.symm, hδ'.symm, ?_⟩
  rw [hZ₀.2 δ hδ.symm, ← WithTop.coe_add] at hE₀
  rw [hZ₁.2 δ' hδ'.symm, ← WithTop.coe_add] at hE₁
  have hsq := hSQ.2
  have hbr := hR.2
  rw [hM₀, hM₁, he₀, he₁, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe] at hsq
  rw [hB₀, hB₁, hE₀, hE₁, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe] at hbr
  have hc : (0 : ℤ) < Fintype.card (Fin H × J) := by
    have : Nonempty (Fin H × J) := ⟨(⟨0, hH⟩, Classical.arbitrary J)⟩
    exact_mod_cast Fintype.card_pos
  have hcard := card_split a J H
  have hsub : ((Fintype.card ((Fin a × J) × Fin H) - Fintype.card ((Unit × J) × Fin H) : ℕ) : ℤ)
      ≤ Fintype.card ((Fin a × J) × Fin H) := by exact_mod_cast Nat.sub_le _ _
  set c : ℤ := (Fintype.card (Fin H × J) : ℤ)
  have h₁ : c * (δ' - δ) ≤ c * a := by nlinarith [hsq.1, hbr.2, hsub, hcard]
  have h₂ : c * (-(a : ℤ)) ≤ c * (δ' - δ) := by nlinarith [hsq.2, hbr.1, hcard]
  exact abs_le.mpr ⟨le_of_mul_le_mul_left h₂ hc, le_of_mul_le_mul_left h₁ hc⟩

end

end Counting.BitStep
