module

public import SchubertCounting.Paper.CountingProbePairBlocksSetup
public import SchubertCounting.Paper.CountingBitStep3BoundDet
public import SchubertCounting.Paper.CountingPreserve2Uni

/-! # Tools for Lemma 8.29: the fit of `𝔅`, inverses under maps, block minima

* `SquareFit.outputPreservation`, `SquareFit.isUnit_generic_iff`: the hypotheses of §7.3 give
  Propositions 7.40 and 7.48 (`OutputPreservation`); `squareFit_uni` derives them at the tuple
  of Construction 7.36 from the hypotheses of `UniSquareData.full_square_test`.
* `inverse_map_of_mul`: a multiplicative map sends the inverse of a unit to the inverse.
* `ordL_split_inf`: the order of an element of `𝔅((π))` is the least order of the entries of
  its split matrix (the Laurent form of Proposition 5.29(i)).
* `minOrd_outMat_single`: by (8.1), the output for `η_r = e_a^T`, `η_c = e_b` has the minimum
  entry order of the block `A⁻¹_{a,b}`.
* `blockMinOrder_pairIndex`: the minimum entry order of a block of size `pk` is the least
  minimum entry order of its `p²` sub-blocks of size `k`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve CentralMultivar BitStep GaussSeries

noncomputable section

section Fit

variable {K : Type*} [Field K] {D : Type} [DivisionRing D] [Algebra K D] {m n s H : ℕ}
  {T : Fin m → Matrix (Fin n) (Fin n) K}

/-- **Propositions 7.40 and 7.48 from the hypotheses of §7.3**: `T` satisfies the conclusion
of Proposition 7.48 (`OutputPreservation`) for pencils of size at most `s ≥ 1` over `𝔅(π)` at
the generic size `H > 0`. -/
theorem SquareFit.outputPreservation (hF : SquareFit D T s H) (hs : 1 ≤ s) (hH : 0 < H) :
    OutputPreservation D T s H := by
  obtain ⟨D₀, _, e₀, hc, hT⟩ := hF
  exact outputPreservation_of_squareTest hc hT hs hH

/-- **Proposition 7.40 over `𝔅(π)`**: for a pencil `A` of size `a ≤ s` over `𝔅(π)`, `A(𝖦)` is
invertible at size `H > 0` if and only if `A(T)` is. -/
theorem SquareFit.isUnit_generic_iff (hF : SquareFit D T s H) (hH : 0 < H) {a : ℕ}
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (ha : a ≤ s) :
    IsUnit (genEval A H) ↔ IsUnit (tensMat A (optLetter T)) := by
  obtain ⟨D₀, _, e₀, hc, hT⟩ := hF
  exact ⟨isUnit_tuple_of_generic hc hT hH A ha, isUnit_generic_of_tuple hc hT A ha⟩

variable {F L M : Type} [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] {l : ℕ}

/-- **The hypotheses of §7.3 at the tuple of Construction 7.36.** Under the hypotheses of
`UniSquareData.full_square_test` for `𝔅 = E` (with `𝔅_F = E₀`, `𝔅_{F^{(d_z)}} = E₂` and the
Frobenius `ρ`), with `𝔅_F` free over `𝔅` on elements commuting with `𝔅`, the tuple `T` of
Construction 7.36 satisfies `SquareFit` at every positive size `h` divisible by `h_*`. -/
theorem squareFit_uni {K : Type} [Field K] [Fintype K] [Algebra K F] [Algebra K M]
    {E E₀ E₂ : Type} [DivisionRing E] [DivisionRing E₀] [DivisionRing E₂]
    [Algebra K E] [Algebra F E₀] [Algebra F E₂] [Algebra L E₂] [Algebra M E₂]
    [IsScalarTower F L E₂] [IsScalarTower L M E₂] (U : UniSquareData K F L M s l)
    [FiniteDimensional (Subring.center E) E] [FiniteDimensional (Subring.center E₀) E₀]
    (hs : 0 < s) (e₀ : E →+* E₀) (hc : HasCentralBasis e₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin U.d → E =>
      ∑ j, algebraMap M E₂ (U.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂)
    (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (UniSquareData.frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {h : ℕ}
    (hh : 0 < h) (hdiv : U.size ∣ h) : SquareFit E U.tuple s h :=
  ⟨E₀, inferInstance, e₀, hc, squareTest_uni_at U hs e₀ g hg he hb ρ hρM hρ hρg hh hdiv⟩

end Fit

/-- A multiplicative map preserving `1` sends the inverse of a unit to the inverse of its
image. -/
theorem inverse_map_of_mul {A B : Type*} [MonoidWithZero A] [MonoidWithZero B] (f : A → B)
    (h1 : f 1 = 1) (hm : ∀ x y, f (x * y) = f x * f y) {x : A} (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  obtain ⟨u, rfl⟩ := hx
  have h₁ : f u * f ↑u⁻¹ = 1 := by rw [← hm, u.mul_inv, h1]
  have h₂ : f ↑u⁻¹ * f u = 1 := by rw [← hm, u.inv_mul, h1]
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit ⟨f u, f ↑u⁻¹, h₁, h₂⟩).symm

/-- The reindexing `Z ↦ Z.submatrix e e` of square matrices by an equivalence, as a
multiplicative map. -/
def submatrixMonoidHom {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Ring R] (e : α ≃ β) : Matrix β β R →* Matrix α α R where
  toFun Z := Z.submatrix e e
  map_one' := Matrix.submatrix_one_equiv e
  map_mul' Z W := (Matrix.submatrix_mul_equiv Z W e e e).symm

/-- Reindexing a square matrix by an equivalence preserves and reflects invertibility, over any
ring. -/
theorem isUnit_submatrix_iff {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Ring R] (e : α ≃ β) (X : Matrix β β R) :
    IsUnit (X.submatrix e e) ↔ IsUnit X := by
  refine ⟨fun h => ?_, fun h => h.map (submatrixMonoidHom e)⟩
  have := h.map (submatrixMonoidHom (R := R) e.symm)
  simpa [submatrixMonoidHom, Matrix.submatrix_submatrix] using this

/-- Reindexing a square matrix by an equivalence commutes with `Ring.inverse`. -/
theorem inverse_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Ring R] (e : α ≃ β) (X : Matrix β β R) :
    Ring.inverse (X.submatrix e e) = (Ring.inverse X).submatrix e e := by
  by_cases hX : IsUnit X
  · exact (inverse_map_of_mul (submatrixMonoidHom (R := R) e) (map_one _) (map_mul _) hX).symm
  · have hX' : ¬ IsUnit (X.submatrix e e) := fun h => hX ((isUnit_submatrix_iff e X).mp h)
    rw [Ring.inverse_non_unit _ hX, Ring.inverse_non_unit _ hX']
    rfl

section Orders

variable {D E : Type*} [DivisionRing D] [DivisionRing E] {J : Type*} [Fintype J] [DecidableEq J]

/-- **Proposition 5.29(i) in Laurent form.** For an injective representation
`φ : 𝔅 → Mat_J(E)`, the order of `z ∈ 𝔅((π))` is the least order of the entries of the matrix
obtained by applying `φ` to its coefficients. -/
theorem ordL_split_inf (φ : D →+* Matrix J J E) (hφ : Function.Injective φ) (z : Laur D) :
    (Finset.univ.inf fun yy : J × J => ordL (splitSeriesHom φ z yy.1 yy.2)) = ordL z := by
  have hcoeff (yy : J × J) (j : ℤ) :
      coeffL (splitSeriesHom φ z yy.1 yy.2) j = φ (coeffL z j) yy.1 yy.2 :=
    coeff_splitSeriesHom φ z yy.1 yy.2 _
  by_cases hz : z = 0
  · subst hz
    have h0 : ordL (0 : Laur D) = ⊤ := ordL_eq_top.mpr rfl
    have h0' : ordL (0 : Laur E) = ⊤ := ordL_eq_top.mpr rfl
    simp only [map_zero, Matrix.zero_apply, h0, h0', Finset.inf_top]
  apply le_antisymm
  · rw [ordL_of_ne hz]
    have hc : coeffL z (ordZ z) ≠ 0 := coeffL_ordZ hz
    have hφc : φ (coeffL z (ordZ z)) ≠ 0 := fun h0 => hc (hφ (h0.trans (map_zero φ).symm))
    obtain ⟨y, y', hy⟩ : ∃ y y', φ (coeffL z (ordZ z)) y y' ≠ 0 := by
      by_contra hn
      exact hφc (Matrix.ext fun y y' => by
        by_contra hne
        exact hn ⟨y, y', hne⟩)
    refine (Finset.inf_le (Finset.mem_univ (y, y'))).trans ?_
    have hne : splitSeriesHom φ z y y' ≠ 0 := fun h0 => hy (by
      rw [← hcoeff (y, y') (ordZ z), h0]
      rfl)
    rw [ordL_of_ne hne, WithTop.coe_le_coe]
    exact ordZ_le (by rw [hcoeff (y, y')]; exact hy)
  · refine Finset.le_inf fun yy _ => ?_
    rw [ordL_of_ne hz]
    refine le_ordL_of_coeff fun j hj => ?_
    rw [hcoeff, coeffL_lt_ordZ hj, map_zero, Matrix.zero_apply]

end Orders

section Blocks

variable {S : Type*} [DivisionRing S]

/-- **(8.1)**: the output for `η_r = e_a^T` and `η_c = e_b` has the minimum entry order of the
block `A⁻¹_{a,b}`. -/
theorem minOrd_outMat_single {a k : ℕ} (A : Matrix (Fin a × Fin k) (Fin a × Fin k) (Laur S))
    (r c : Fin a) :
    minOrd (outMat A (Pi.single r 1) (Pi.single c 1)) =
      Finset.univ.inf fun xy : Fin k × Fin k => ordL (Ring.inverse A (r, xy.1) (c, xy.2)) := by
  unfold minOrd
  exact Finset.inf_congr rfl fun xy _ => by rw [outMat_single_apply]

/-- The minimum entry order of the `(r, c)` block of size `pk` of a matrix with rows
`(⟨r, i⟩, x)` is the least minimum entry order of its `p²` sub-blocks of size `k`. -/
theorem blockMinOrder_pairIndex {t p k : ℕ}
    (X : Matrix (Fin (t * p) × Fin k) (Fin (t * p) × Fin k) (Laur S)) (r c : Fin t) :
    ScalarBlocks.blockMinOrder (X.submatrix (pairIndex t p k) (pairIndex t p k)) r c =
      Finset.univ.inf fun ij : Fin p × Fin p => Finset.univ.inf fun xy : Fin k × Fin k =>
        ordL (X (finProdFinEquiv (r, ij.1), xy.1) (finProdFinEquiv (c, ij.2), xy.2)) := by
  unfold ScalarBlocks.blockMinOrder ScalarBlocks.invBlock
  apply le_antisymm
  · refine Finset.le_inf fun ij _ => Finset.le_inf fun xy _ => ?_
    exact Finset.inf_le (f := fun u : ((Unit × Fin p) × Fin k) × ((Unit × Fin p) × Fin k) =>
      ordL (X.submatrix (pairIndex t p k) (pairIndex t p k) ((r, u.1.1.2), u.1.2)
        ((c, u.2.1.2), u.2.2))) (Finset.mem_univ ((((), ij.1), xy.1), (((), ij.2), xy.2)))
  · refine Finset.le_inf fun u _ => ?_
    refine (Finset.inf_le (Finset.mem_univ (u.1.1.2, u.2.1.2))).trans ?_
    exact Finset.inf_le (f := fun xy : Fin k × Fin k =>
      ordL (X (finProdFinEquiv (r, u.1.1.2), xy.1) (finProdFinEquiv (c, u.2.1.2), xy.2)))
      (Finset.mem_univ (u.1.2, u.2.2))

end Blocks

end

end Counting.ProbePair
