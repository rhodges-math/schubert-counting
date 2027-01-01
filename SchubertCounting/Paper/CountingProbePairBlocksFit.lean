module

public import SchubertCounting.Paper.CountingProbePairBlocksOrders
public import SchubertCounting.Paper.CountingProbePairBlocksRealGen

/-! # The hypotheses of §7.3 for the algebra `E` of Proposition 5.31

Let `T` be the tuple of Construction 7.36 with fields `K ⊆ F ⊆ L ⊆ M = F^{(d_z)}`.

* `frobMap`: a field automorphism `σ` of `M` applied to the coefficients of `realAlg M m T'`;
  `frobMap_iterate`, `frobMap_realMap`.
* `squareFit_real`: `𝔅 = realAlg K m T'`, the division algebra of
  Proposition 5.31, with `𝔅_F = realAlg F m T'`, `𝔅_{F^{(d_z)}} = realAlg M m T'` and `ρ` the
  Frobenius applied to the coefficients. By Proposition 5.31(iii) (`realMap_basis_bijective`)
  these are `F ⊗_K 𝔅` and `M ⊗_K 𝔅`, division algebras since the construction can be made
  over every finite extension of `K`.
* `squareFit_realY`: the statement for the algebra `E` of `realYAlgebra`.

For `𝔅 = K` the corresponding statement is `squareFit_field`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix CyclicText GenReal Preserve BitStep

noncomputable section

section Frobenius

variable {M : Type} [Field M] (σ : M →+* M) (m : ℕ) (T : Type)

/-- The coefficient map `σ` of `CycField M m T`, for a field automorphism `σ` of `M`. -/
def frobExt : CycField M m T →+* CycField M m T := @constExt M M _ _ σ.toAlgebra m T

/-- `σ` applied to the coefficients of the entries of `realAlg M m T`. -/
def frobMap : realAlg M m T →+* realAlg M m T := @realMap M M _ _ σ.toAlgebra m T

/-- `frobExt σ` applies `σ` to the coefficients of polynomials. -/
theorem frobExt_algebraMap (p : MvPolynomial (CycVar m T) M) :
    frobExt σ m T (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.map σ p) :=
  @constExt_algebraMap M M _ _ σ.toAlgebra m T p

/-- `frobMap σ` acts entrywise by `frobExt σ`. -/
theorem realIota_frobMap (x : realAlg M m T) :
    realIota M m T (frobMap σ m T x) = (realIota M m T x).map (frobExt σ m T) :=
  rfl

/-- `frobMap σ` sends the constant `c` to `σ c`. -/
theorem frobMap_realConst (c : M) :
    frobMap σ m T (realConst M m T c) = realConst M m T (σ c) :=
  @realMap_realConst M M _ _ σ.toAlgebra m T c

private theorem frobExt_pow_algebraMap (n : ℕ) (p : MvPolynomial (CycVar m T) M) :
    (frobExt σ m T ^ n) (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.map (σ ^ n) p) := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero, pow_zero, RingHom.one_def, RingHom.id_apply, RingHom.one_def,
      MvPolynomial.map_id]
  | succ n ih =>
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, frobExt_algebraMap, ih,
      MvPolynomial.map_map, pow_succ, RingHom.mul_def]

/-- If `σ^n = 1`, the coefficient map `σ` has `n`-th iterate the identity on `realAlg M m T`. -/
theorem frobMap_iterate {n : ℕ} (hσ : σ ^ n = RingHom.id M) : (frobMap σ m T)^[n] = id := by
  have hE : frobExt σ m T ^ n = RingHom.id _ :=
    IsFractionRing.ringHom_ext (A := MvPolynomial (CycVar m T) M) fun p => by
      rw [frobExt_pow_algebraMap, hσ, MvPolynomial.map_id, RingHom.id_apply]
  have key : ∀ k (x : realAlg M m T), realIota M m T ((frobMap σ m T)^[k] x) =
      (realIota M m T x).map (frobExt σ m T ^ k) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, RingHom.one_def, RingHom.coe_id, Matrix.map_id]; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', realIota_frobMap, ih, Matrix.map_map, pow_succ',
        RingHom.coe_mul]
  funext x
  apply realIota_injective
  rw [key, hE, RingHom.coe_id, Matrix.map_id]
  rfl

/-- If `σ` fixes `F`, the coefficient map `σ` fixes the image of `realAlg F m T`. -/
theorem frobMap_realMap {F : Type} [Field F] [Algebra F M]
    (hσ : ∀ c : F, σ (algebraMap F M c) = algebraMap F M c) (x : realAlg F m T) :
    frobMap σ m T (realMap F M m T x) = realMap F M m T x := by
  have hE : (frobExt σ m T).comp (constExt F M m T) = constExt F M m T :=
    IsFractionRing.ringHom_ext (A := MvPolynomial (CycVar m T) F) fun p => by
      rw [RingHom.comp_apply, constExt_algebraMap, frobExt_algebraMap, MvPolynomial.map_map,
        show σ.comp (algebraMap F M) = algebraMap F M from RingHom.ext hσ]
  apply realIota_injective
  rw [realIota_frobMap, realIota_realMap, Matrix.map_map, ← RingHom.coe_comp, hE]

end Frobenius

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] [IsScalarTower K F M] {s l : ℕ}

/-- The Frobenius of `M/F` as a ring endomorphism. -/
private abbrev frobHom (F M : Type) [Field F] [Fintype F] [Field M] [Finite M] [Algebra F M] :
    M →+* M :=
  (UniSquareData.frob F M).toRingEquiv.toRingHom

private theorem frobHom_pow : frobHom F M ^ Module.finrank F M = RingHom.id M := by
  ext x
  rw [RingHom.coe_pow, RingHom.id_apply]
  change (⇑(UniSquareData.frob F M))^[Module.finrank F M] x = x
  rw [← AlgEquiv.coe_pow, frobenius_pow_finrank]
  rfl

/-- **The hypotheses of §7.3 for the algebra of Proposition 5.31.** For `𝔅 = realAlg K m T'`
(over `K` through its constants), with `𝔅_F = realAlg F m T'`, `𝔅_{F^{(d_z)}} = realAlg M m T'`
and `ρ` the Frobenius of `M/F` on the coefficients, the tuple of Construction 7.36 satisfies
`SquareFit` at every positive multiple `h` of `h_*` (Proposition 5.31(iii)). -/
theorem squareFit_real (U : UniSquareData K F L M s l) (hs : 0 < s) (m : ℕ) (T' : Type)
    {h : ℕ} (hh : 0 < h) (hdiv : U.size ∣ h) :
    @SquareFit K _ (realAlg K m T') _ (realConstAlgebra K m T') _ _ U.tuple s h := by
  classical
  let _ : Algebra K (realAlg K m T') := realConstAlgebra K m T'
  let _ : Algebra F (realAlg F m T') := realConstAlgebra F m T'
  let _ : Algebra M (realAlg M m T') := realConstAlgebra M m T'
  let _ : Algebra F (realAlg M m T') := ((realConst M m T').comp (algebraMap F M)).toAlgebra'
    fun c x => realConst_commute M m T' _ x
  let _ : Algebra L (realAlg M m T') := ((realConst M m T').comp (algebraMap L M)).toAlgebra'
    fun c x => realConst_commute M m T' _ x
  have : IsScalarTower F L (realAlg M m T') := IsScalarTower.of_algebraMap_eq fun x => by
    change realConst M m T' (algebraMap F M x) = realConst M m T' (algebraMap L M _)
    rw [← IsScalarTower.algebraMap_apply]
  have : IsScalarTower L M (realAlg M m T') := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := realAlg_center_finite K m T'
  have := realAlg_center_finite F m T'
  let b := Module.finBasis K F
  have hc : HasCentralBasis (realMap K F m T') :=
    ⟨Module.finrank K F, fun j => realConst F m T' (b j),
      fun j x => realConst_commute F m T' _ _, realMap_basis_bijective K F m T' b⟩
  refine squareFit_uni (E := realAlg K m T') (E₀ := realAlg F m T') (E₂ := realAlg M m T') U hs
    (realMap K F m T') hc (realMap F M m T') (fun x => realMap_realConst F M m T' x)
    (fun x => ?_) ?_ (frobMap (frobHom F M) m T')
    (fun x => frobMap_realConst (frobHom F M) m T' x) ?_
    (fun x => frobMap_realMap (frobHom F M) m T' (fun c => (UniSquareData.frob F M).commutes c) x)
    hh hdiv
  · change realMap F M m T' (realMap K F m T' (realConst K m T' x)) =
      realConst M m T' (algebraMap K M x)
    rw [realMap_realConst, realMap_realConst, ← IsScalarTower.algebraMap_apply]
  · have he : (fun v : Fin U.d → realAlg K m T' =>
        ∑ j, algebraMap M (realAlg M m T') (U.basis j) *
          realMap F M m T' (realMap K F m T' (v j))) =
        fun v => ∑ j, realMap K M m T' (v j) * realConst M m T' (U.basis j) := by
      funext v
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [realMap_comp]
      exact realConst_commute M m T' _ _
    rw [he]
    exact realMap_basis_bijective K M m T' U.basis
  · rw [← U.degM]
    exact frobMap_iterate (frobHom F M) m T' frobHom_pow

/-- **The hypotheses of §7.3 for the algebra `E` of Lemma 8.29** (`realYAlgebra`). -/
theorem squareFit_realY (U : UniSquareData K F L M s l) (hs : 0 < s) (mF mG m : ℕ)
    (hdiv : U.size ∣ m + 1) : SquareFit (realYAlgebra K mF mG m).E U.tuple s (m + 1) :=
  squareFit_real U hs m (GVar m Empty (Fin mG)) (Nat.succ_pos m) hdiv

end

end Counting.ProbePair
