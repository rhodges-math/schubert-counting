module

public import SchubertCounting.Paper.CountingProbePairBlocksSplit
public import SchubertCounting.Paper.CountingProbePairBlocksSecond
public import SchubertCounting.Paper.CountingBitStep2Split

/-! # Lemma 8.29, first comparison: `A_α(𝖷, 𝖸)` against `A_α(S_X, 𝖸)`

Take `𝔅 = E`, the division algebra of Proposition 5.31 containing `𝖸`, and `𝖦 = 𝖷`. The
pencil `M` of (8.30) has `M(𝖷)` and `M(S_X)` split to `A_α(𝖷, 𝖸)` and `A_α(S_X, 𝖸)`
(`split_generic`, `split_probe`). A square matrix is invertible iff its split image is
(`isUnit_flat`, `isUnit_of_flat`). Proposition 7.40 shows that `M(𝖷)` is invertible iff `M(T_X)`
is, and Lemma 8.16 that this is equivalent to the invertibility of `M(S_X)`. In the invertible
case, Proposition 7.48 with `η_r = e_r^T`, `η_c = e_c` and (8.1) give equal minimum entry orders
for `M(𝖷)⁻¹_{r,c}` and `M(S_X)⁻¹_{r,c}`, and by Proposition 5.29(i) (`ordL_split_inf`) these are
the minimum entry orders of the split blocks (`blockMinOrder_flat`, `blockMinOrder_flat_swap`).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve CentralMultivar BitStep GaussSeries

noncomputable section

attribute [local instance] scalarCoordinateOrder scalarCoordinateWF

section Flat

variable {D E : Type*} [DivisionRing D] [DivisionRing E] {t p a b : ℕ}

/-- Changing the coefficients by a ring homomorphism keeps the block minimum entry orders. -/
theorem blockMinOrder_map {S S' : Type*} [DivisionRing S] [DivisionRing S'] (f : S →+* S')
    (P : Matrix ((Fin t × Fin b) × Fin a) ((Fin t × Fin b) × Fin a) (Laur S)) (r c : Fin t) :
    ScalarBlocks.blockMinOrder (P.map (mapL f)) r c = ScalarBlocks.blockMinOrder P r c := by
  unfold ScalarBlocks.blockMinOrder ScalarBlocks.invBlock
  simp only [Matrix.map_apply, VectorValuation.ordL_mapL]

/-- **Proposition 5.29(i) for blocks.** For an injective `φ : 𝔅 → Mat_b(E)`, the `(r, c)` block
of the split matrix has the minimum entry order of the block `Z_{r,c}` of size `p`. -/
theorem blockMinOrder_flat (φ : D →+* Matrix (Fin b) (Fin b) E) (hφ : Function.Injective φ)
    (Z : Matrix (Fin t × Fin p) (Fin t × Fin p) (Laur D)) (r c : Fin t) :
    ScalarBlocks.blockMinOrder (laurRegularFlat φ Z) r c =
      Finset.univ.inf fun ij : Fin p × Fin p => ordL (Z (r, ij.1) (c, ij.2)) := by
  rw [show (Finset.univ.inf fun ij : Fin p × Fin p => ordL (Z (r, ij.1) (c, ij.2))) =
      Finset.univ.inf fun ij : Fin p × Fin p => Finset.univ.inf fun yy : Fin b × Fin b =>
        ordL (splitSeriesHom φ (Z (r, ij.1) (c, ij.2)) yy.1 yy.2) from
    Finset.inf_congr rfl fun ij _ => (ordL_split_inf φ hφ _).symm]
  unfold ScalarBlocks.blockMinOrder ScalarBlocks.invBlock
  apply le_antisymm
  · refine Finset.le_inf fun ij _ => Finset.le_inf fun yy _ => ?_
    exact (Finset.inf_le (Finset.mem_univ ((((), ij.1), yy.1), (((), ij.2), yy.2)))).trans_eq rfl
  · refine Finset.le_inf fun u _ => ?_
    refine (Finset.inf_le (Finset.mem_univ (u.1.1.2, u.2.1.2))).trans ?_
    exact (Finset.inf_le (Finset.mem_univ (u.1.2, u.2.2))).trans_eq rfl

/-- **Proposition 5.29(i) for blocks, regrouped.** For an injective `φ : 𝔅 → Mat_b(E)`, after
regrouping the coordinates `((r, x), y) ↦ ((r, y), x)`, the `(r, c)` block of the split matrix
has the minimum entry order of the block `Z_{r,c}` of size `a`. -/
theorem blockMinOrder_flat_swap (φ : D →+* Matrix (Fin b) (Fin b) E)
    (hφ : Function.Injective φ) (Z : Matrix (Fin t × Fin a) (Fin t × Fin a) (Laur D))
    (r c : Fin t) :
    ScalarBlocks.blockMinOrder ((laurRegularFlat φ Z).submatrix (scalarSplitIndex (Fin t) (Fin b) a)
        (scalarSplitIndex (Fin t) (Fin b) a)) r c =
      Finset.univ.inf fun xx : Fin a × Fin a => ordL (Z (r, xx.1) (c, xx.2)) := by
  rw [show (Finset.univ.inf fun xx : Fin a × Fin a => ordL (Z (r, xx.1) (c, xx.2))) =
      Finset.univ.inf fun xx : Fin a × Fin a => Finset.univ.inf fun yy : Fin b × Fin b =>
        ordL (splitSeriesHom φ (Z (r, xx.1) (c, xx.2)) yy.1 yy.2) from
    Finset.inf_congr rfl fun xx _ => (ordL_split_inf φ hφ _).symm]
  unfold ScalarBlocks.blockMinOrder ScalarBlocks.invBlock
  apply le_antisymm
  · refine Finset.le_inf fun xx _ => Finset.le_inf fun yy _ => ?_
    exact (Finset.inf_le (Finset.mem_univ ((((), yy.1), xx.1), (((), yy.2), xx.2)))).trans_eq rfl
  · refine Finset.le_inf fun u _ => ?_
    refine (Finset.inf_le (Finset.mem_univ (u.1.2, u.2.2))).trans ?_
    exact (Finset.inf_le (Finset.mem_univ (u.1.1.2, u.2.1.2))).trans_eq rfl

end Flat

variable {K : Type} [Field K] {mF mG h : ℕ}

private theorem inverse_mapL {S S' : Type*} [DivisionRing S] [DivisionRing S'] {n : Type*}
    [Fintype n] [DecidableEq n] (f : S →+* S') {X : Matrix n n (Laur S)} (hX : IsUnit X) :
    (Ring.inverse X).map (mapL f) = Ring.inverse (X.map (mapL f)) :=
  inverse_map_of_mul (fun Z : Matrix n n (Laur S) => Z.map (mapL f))
    (Matrix.map_one _ (map_zero _) (map_one _)) (fun _ _ => Matrix.map_mul) hX

private theorem inverse_flat {S S' : Type*} [DivisionRing S] [DivisionRing S'] {n : Type*}
    [Fintype n] [DecidableEq n] (φ : S →+* Matrix (Fin h) (Fin h) S')
    {X : Matrix n n (Laur S)} (hX : IsUnit X) :
    laurRegularFlat φ (Ring.inverse X) = Ring.inverse (laurRegularFlat φ X) :=
  inverse_map_of_mul (fun Z : Matrix n n (Laur S) => laurRegularFlat φ Z)
    (laurRegularFlat_one (n := n) φ) (fun Z W => laurRegularFlat_mul φ Z W) hX

private theorem isUnit_mapL_iff {S S' : Type*} [DivisionRing S] [DivisionRing S'] {n : Type*}
    [Fintype n] [DecidableEq n] (f : S →+* S') (X : Matrix n n (Laur S)) :
    IsUnit (X.map (mapL f)) ↔ IsUnit X :=
  OrderPrice.isUnit_matrix_map_divisionRing (mapL f) X

/-- **Lemma 8.29, first comparison.** Let `E ∋ Y_j` be the division algebra of Proposition 5.31
(`R : YAlgebra K m_F m_G h`, `h > 0`), let `T_X` satisfy the hypotheses of §7.3 for `𝔅 = E` with
size bound `s` at the generic size `h`, and let `S_X` be its probe tuple. For a pencil of size
`1 ≤ t ≤ s`, `A_α(𝖷, 𝖸)` is invertible iff `A_α(S_X, 𝖸)` is, and in that case, for every
`r, c ≤ t`, the blocks `A_α(𝖷, 𝖸)⁻¹_{r,c}` and `A_α(S_X, 𝖸)⁻¹_{r,c}` have the same minimum entry
order, possibly `+∞`. -/
theorem first_blocks (R : YAlgebra K mF mG h) (hh : 0 < h) {nX s t : ℕ}
    (TX : Fin mF → Matrix (Fin nX) (Fin nX) K) (eX : Fin nX) (hF : SquareFit R.E TX s h)
    (ht : 1 ≤ t) (hts : t ≤ s) (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) :
    (IsUnit (scalarOrdinarySquare C α h h) ↔ IsUnit (midPencil C α (probeTuple TX eX) h)) ∧
      (IsUnit (scalarOrdinarySquare C α h h) → ∀ r c : Fin t,
        ScalarBlocks.blockMinOrder (Ring.inverse (scalarOrdinarySquare C α h h)) r c =
          ScalarBlocks.blockMinOrder (Ring.inverse (midPencil C α (probeTuple TX eX) h)) r c) := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  set SX := probeTuple TX eX
  set M := firstListPencil C α R.Y
  set Φ := splitCentralFraction (ι := FoldedPassiveVar mF h) R.split
  set O := scalarOrdinarySquare C α h h
  set N := midPencil C α SX h
  set G := genEval M h
  set X := tensMat M (optLetter SX)
  set Ω' := RationalVarField R.Ω (FoldedPassiveVar mF h)
  have hO : O.map (mapL R.toGen) = (laurRegularFlat Φ G).submatrix
      (scalarSplitIndex (Fin t) (Fin h) h) (scalarSplitIndex (Fin t) (Fin h) h) :=
    split_generic R C α
  have hP : (laurRegularFlat R.split X).map (mapL (algebraMap R.Ω Ω')) =
      N.map (mapL (midEmbed R)) := split_probe R C α SX
  have uO : IsUnit O ↔ IsUnit G := by
    rw [← isUnit_mapL_iff R.toGen O, hO, isUnit_submatrix_iff]
    exact ⟨isUnit_of_flat Φ, isUnit_flat Φ⟩
  have uN : IsUnit N ↔ IsUnit X := by
    rw [← isUnit_mapL_iff (midEmbed R) N, ← hP, isUnit_mapL_iff]
    exact ⟨isUnit_of_flat R.split, isUnit_flat R.split⟩
  have uG : IsUnit G ↔ IsUnit (tensMat M (optLetter TX)) := hF.isUnit_generic_iff hh M hts
  have uX : IsUnit X ↔ IsUnit (tensMat M (optLetter TX)) := probe_isUnit_iff M TX eX
  refine ⟨uO.trans (uG.trans (uX.symm.trans uN.symm)), fun hOu r c => ?_⟩
  have hG : IsUnit G := uO.mp hOu
  have hX : IsUnit X := uX.mpr (uG.mp hG)
  have hN : IsUnit N := uN.mpr hX
  have hPres := hF.outputPreservation (ht.trans hts) hh
  have key := ((probe_orders (e := eX) hPres ht hts hG).2.2 (Pi.single r 1) (Pi.single c 1)).2.1
  rw [genOut_single] at key
  change minOrd (outMat G _ _) = minOrd (outMat X _ _) at key
  rw [minOrd_outMat_single, minOrd_outMat_single] at key
  have hΦ : Function.Injective Φ := Φ.injective
  have hS : Function.Injective R.split := R.split.injective
  rw [← blockMinOrder_map R.toGen, inverse_mapL R.toGen hOu, hO, inverse_submatrix_equiv,
    ← inverse_flat Φ hG, blockMinOrder_flat_swap Φ hΦ, key,
    ← blockMinOrder_map (midEmbed R), inverse_mapL (midEmbed R) hN, ← hP,
    ← inverse_mapL _ (isUnit_flat R.split hX), blockMinOrder_map, ← inverse_flat R.split hX,
    blockMinOrder_flat R.split hS]

end

end Counting.ProbePair
