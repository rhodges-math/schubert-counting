module

public import SchubertCounting.Paper.CountingProbePairUpdateXWitRow
public import SchubertCounting.Paper.CountingProbePairUpdateYOrd
public import SchubertCounting.Paper.CountingProbePairBlocksLemma

/-! # Orders in the update of the first list (proof of Proposition 8.35)

For the exponents of `𝖷` the text works over the division algebra `E ∋ 𝖸` with the pencil `M`
of (8.30). By Lemma 8.29, `A_α(𝖷, 𝖸)` is invertible; splitting carries `M(𝖷)` to it
(`split_generic`), so `M(𝖷)` is invertible and `A_α(𝖷, 𝖸)⁻¹_{r,c}` has the minimum entry order
`d` of `M(𝖷)⁻¹_{r,c}` (Proposition 5.29(i)). By Lemma 8.3 for `T_X` over `E`, `π^d M_ε(𝖷)` is
invertible and, with `η_r = e_r^T`, `η_c = e_c`, the `(r, c)` block of its inverse is nonzero
with minimum entry order between `-t` and `t`. By (8.3), `π^d M_ε = π^{d+ε_0} M_{α'}`; splitting
and Lemma 8.29 with `α'` give the invertibility of `A_{α'}(S_X, S_Y)`, the nonvanishing of its
`(r, c)` block and `|d' - d - ε_0| ≤ t` (`x_orders`).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve CentralMultivar BitStep GaussSeries

noncomputable section

attribute [local instance] scalarCoordinateOrder scalarCoordinateWF

variable {K : Type} [Field K] {mF mG h t : ℕ}

private theorem inverse_mapL' {S S' : Type*} [DivisionRing S] [DivisionRing S'] {n : Type*}
    [Fintype n] [DecidableEq n] (f : S →+* S') {X : Matrix n n (Laur S)} (hX : IsUnit X) :
    (Ring.inverse X).map (mapL f) = Ring.inverse (X.map (mapL f)) :=
  inverse_map_of_mul (fun Z : Matrix n n (Laur S) => Z.map (mapL f))
    (Matrix.map_one _ (map_zero _) (map_one _)) (fun _ _ => Matrix.map_mul) hX

private theorem inverse_flat' {S S' : Type*} [DivisionRing S] [DivisionRing S'] {n : Type*}
    [Fintype n] [DecidableEq n] (φ : S →+* Matrix (Fin h) (Fin h) S')
    {X : Matrix n n (Laur S)} (hX : IsUnit X) :
    laurRegularFlat φ (Ring.inverse X) = Ring.inverse (laurRegularFlat φ X) :=
  inverse_map_of_mul (fun Z : Matrix n n (Laur S) => laurRegularFlat φ Z)
    (laurRegularFlat_one (n := n) φ) (fun Z W => laurRegularFlat_mul φ Z W) hX

private theorem isUnit_mapL_iff' {S S' : Type*} [DivisionRing S] [DivisionRing S'] {n : Type*}
    [Fintype n] [DecidableEq n] (f : S →+* S') (X : Matrix n n (Laur S)) :
    IsUnit (X.map (mapL f)) ↔ IsUnit X :=
  OrderPrice.isUnit_matrix_map_divisionRing (mapL f) X

/-- **`A_α(𝖷, 𝖸)` is invertible iff `M(𝖷)` is** (splitting, `split_generic`). -/
theorem isUnit_scalar_iff (R : YAlgebra K mF mG h) (hh : 0 < h)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α : Fin mF ⊕ Fin mG → ℤ) :
    IsUnit (scalarOrdinarySquare C α h h) ↔ IsUnit (genEval (firstListPencil C α R.Y) h) := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  rw [← isUnit_mapL_iff' R.toGen, split_generic R C α,
    isUnit_submatrix_iff]
  exact ⟨isUnit_of_flat _, isUnit_flat _⟩

/-- **The block orders of `A_α(𝖷, 𝖸)⁻¹` are those of `M(𝖷)⁻¹`** (splitting and
Proposition 5.29(i)), with (8.1) for `η_r = e_r^T`, `η_c = e_c`. -/
theorem blockMinOrder_scalar (R : YAlgebra K mF mG h) (hh : 0 < h)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α : Fin mF ⊕ Fin mG → ℤ)
    (hO : IsUnit (scalarOrdinarySquare C α h h)) (r c : Fin t) :
    ScalarBlocks.blockMinOrder (Ring.inverse (scalarOrdinarySquare C α h h)) r c =
      minOrd (outMat (genEval (firstListPencil C α R.Y) h) (Pi.single r 1) (Pi.single c 1)) := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  set Φ := splitCentralFraction (ι := FoldedPassiveVar mF h) R.split
  have hG := (isUnit_scalar_iff R hh C α).mp hO
  rw [minOrd_outMat_single, ← blockMinOrder_map R.toGen, inverse_mapL' R.toGen hO,
    split_generic R C α, inverse_submatrix_equiv, ← inverse_flat' Φ hG,
    blockMinOrder_flat_swap Φ Φ.injective]

/-- `(π^j X)⁻¹` gives the outputs of `X⁻¹` times `π^{-j}`. -/
theorem outMat_diag_mul {D : Type} [DivisionRing D] {a n : ℕ}
    (X : Matrix (Fin a × Fin n) (Fin a × Fin n) (Laur D)) (j : ℤ) (ηr ηc : Fin a → Laur D) :
    outMat (diagonal (fun _ => piPow j) * X) ηr ηc = piScale (-j) (outMat X ηr ηc) := by
  rw [outMat, outMat, inverse_diag_mul]
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.mul_apply, piScale, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, piPow_comm (-j) (repeatRow ηr x w)]

private theorem minOrd_genOut_piScale (R : YAlgebra K mF mG h)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α : Fin mF ⊕ Fin mG → ℤ)
    (j : ℤ) (r c : Fin t) :
    minOrd (genOut (fun l => piScale j (firstListPencil C α R.Y l)) h (Pi.single r 1)
      (Pi.single c 1)) = minOrd (outMat (genEval (firstListPencil C α R.Y) h) (Pi.single r 1)
        (Pi.single c 1)) + ((-j : ℤ) : WithTop ℤ) := by
  rw [genOut_single, genEval_piScale, outMat_diag_mul, minOrd_piScale]

variable {nX nY s : ℕ}

/-- **The orders in the update of the first list** (proof of Proposition 8.35). Let `E ∋ 𝖸` be
the division algebra of Lemma 8.29 (`R`), let `T_X` satisfy the hypotheses of §7.3 over `E`
with size bound `s ≥ t ≥ 1`, and `T_Y` those over `K` with size bound `2ps`, at the generic size
`h > 0`. If `A_α(S_X, S_Y)` is invertible and its `(r, c)` inverse block has minimum entry order
`d`, then `π^d M(𝖷)` is invertible, `A_{α'}(S_X, S_Y)` is invertible for the exponents
`α'_i = α_i + ε_i - ε_0` of the first list, and its `(r, c)` inverse block has a minimum entry
order `d'` with `|d' - d - ε_0| ≤ t`. -/
theorem x_orders (R : YAlgebra K mF mG h) (hh : 0 < h)
    {TX : Fin mF → Matrix (Fin nX) (Fin nX) K} (eX : Fin nX)
    {TY : Fin mG → Matrix (Fin nY) (Fin nY) K} (eY : Fin nY) (hFX : SquareFit R.E TX s h)
    (hFY : SquareFit K TY (2 * (probeSize mF nX * s)) h) (ht : 1 ≤ t) (hts : t ≤ s)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α α' : Fin mF ⊕ Fin mG → ℤ)
    (ε : Option (Fin mF) → Bool) (hYa : ∀ j, α' (.inr j) = α (.inr j))
    (hXa : ∀ i, α' (.inl i) + (ε none).toNat = α (.inl i) + (ε (some i)).toNat) (r c : Fin t)
    (hU : IsUnit (pairPencil C α (probeTuple TX eX) (probeTuple TY eY))) {d : ℤ}
    (hd : minOrd (pqBlock (Ring.inverse (pairPencil C α (probeTuple TX eX) (probeTuple TY eY)))
      r c) = d) :
    IsUnit (genEval (fun l => piScale d (firstListPencil C α R.Y l)) h) ∧
      IsUnit (pairPencil C α' (probeTuple TX eX) (probeTuple TY eY)) ∧
      ∃ d' : ℤ, minOrd (pqBlock (Ring.inverse (pairPencil C α' (probeTuple TX eX)
        (probeTuple TY eY))) r c) = d' ∧ |d' - d - (ε none).toNat| ≤ t := by
  obtain ⟨u1, o1⟩ := scalar_blocks_pair R hh TX eX TY eY hFX hFY ht hts C α
  obtain ⟨u1', o1'⟩ := scalar_blocks_pair R hh TX eX TY eY hFX hFY ht hts C α'
  have hO := u1.mpr hU
  have hG := (isUnit_scalar_iff R hh C α).mp hO
  have hA : IsUnit (genEval (fun l => piScale d (firstListPencil C α R.Y l)) h) :=
    (isUnit_genEval_piScale d _).mpr hG
  obtain ⟨hAε, hb⟩ := hFX.bitBound hh ht hts _ ε hA
  rw [bitPencil_firstList C α α' R.Y d ε hYa hXa] at hAε hb
  have hG' := (isUnit_genEval_piScale _ _).mp hAε
  have hO' := (isUnit_scalar_iff R hh C α').mpr hG'
  refine ⟨hA, u1'.mp hO', ?_⟩
  have e1 : minOrd (outMat (genEval (firstListPencil C α R.Y) h) (Pi.single r 1)
      (Pi.single c 1)) = d := by
    rw [← blockMinOrder_scalar R hh C α hO, o1 hO r c, ← minOrd_pqBlock, hd]
  have e2 : minOrd (outMat (genEval (firstListPencil C α' R.Y) h) (Pi.single r 1)
      (Pi.single c 1)) = minOrd (pqBlock (Ring.inverse (pairPencil C α' (probeTuple TX eX)
        (probeTuple TY eY))) r c) := by
    rw [← blockMinOrder_scalar R hh C α' hO', o1' hO' r c, ← minOrd_pqBlock]
  have hne : genOut (fun l => piScale d (firstListPencil C α R.Y l)) h (Pi.single r 1)
      (Pi.single c 1) ≠ 0 := fun h0 => by
    have := minOrd_genOut_piScale R C α d r c
    rw [h0, minOrd_eq_top.mpr rfl, e1, ← WithTop.coe_add] at this
    exact WithTop.top_ne_coe this
  obtain ⟨u, v, hu, hv, huv⟩ := (hb (Pi.single r 1) (Pi.single c 1)).2 hne
  rw [minOrd_genOut_piScale, e1, ← WithTop.coe_add, WithTop.coe_inj] at hu
  rw [minOrd_genOut_piScale, e2] at hv
  obtain ⟨d', hd'⟩ : ∃ d' : ℤ, minOrd (pqBlock (Ring.inverse (pairPencil C α'
      (probeTuple TX eX) (probeTuple TY eY))) r c) = d' := by
    have hne' : minOrd (pqBlock (Ring.inverse (pairPencil C α' (probeTuple TX eX)
        (probeTuple TY eY))) r c) ≠ ⊤ := fun h0 => by
      rw [h0, WithTop.top_add] at hv
      exact WithTop.top_ne_coe hv
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hne'
    exact ⟨z, hz.symm⟩
  rw [hd', ← WithTop.coe_add, WithTop.coe_inj] at hv
  refine ⟨d', hd', ?_⟩
  have := abs_le.mp huv
  exact abs_le.mpr ⟨by omega, by omega⟩

end

end Counting.ProbePair
