module

public import SchubertCounting.Paper.CountingPerturbFactorMap
public import SchubertCounting.Paper.CountingPerturbEquivariantConj

/-! # Observations of the third flag are equivariant

The block is equivariant under simultaneous conjugation, since all scalar coefficients act by
scalar matrices and the solves respect conjugation. Over the field
`K(b)` of rational functions in the entries of `b`, conjugating the arguments `b_j ↦ u b_j u⁻¹`
(`conjFrac u`, entrywise on blocks) and conjugating each block by the constant matrix `u`
(`conjBlk u`) are two ring homomorphisms of the ring of `h × h` blocks. When they agree on the
target `g` and on the scalar matrix `X`, they agree on every observation of `𝓗 = U⁻¹ X`, by
uniqueness of (4.3) (`obsH_eq_of_map`); this is the equivariance needed for equivariant rational
matrices (`isConjEquivariant_obsH`). They agree on scalar blocks (`map_scalarBlkF`) and on targets
whose relative blocks `B` are conjugated by `u` when their arguments are (`map_ratTarget`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {K J ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {n : ℕ}

local notation "Fr" => FractionRing (MvPolynomial (J × ι × ι) K)

/-- The constant matrix `u` as a matrix of rational functions. -/
noncomputable abbrev uF (u : Matrix ι ι K) : Matrix ι ι Fr := u.map (algebraMap K Fr)

/-- `u` times `u⁻¹` is the identity, entrywise over rational functions. -/
theorem uF_mul_inv (u : (Matrix ι ι K)ˣ) :
    uF (J := J) (u : Matrix ι ι K) * uF (↑u⁻¹ : Matrix ι ι K) = 1 := by
  rw [uF, uF, ← Matrix.map_mul, u.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]

/-- `u⁻¹` times `u` is the identity, entrywise over rational functions. -/
theorem uF_inv_mul (u : (Matrix ι ι K)ˣ) :
    uF (J := J) (↑u⁻¹ : Matrix ι ι K) * uF (u : Matrix ι ι K) = 1 := by
  rw [uF, uF, ← Matrix.map_mul, u.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Conjugation of a block by the constant matrix `u`.** -/
noncomputable def conjBlk (u : (Matrix ι ι K)ˣ) : Matrix ι ι Fr →+* Matrix ι ι Fr where
  toFun B := uF (u : Matrix ι ι K) * B * uF (↑u⁻¹ : Matrix ι ι K)
  map_one' := by rw [Matrix.mul_one, uF_mul_inv]
  map_mul' B C := by
    calc uF (u : Matrix ι ι K) * (B * C) * uF (↑u⁻¹ : Matrix ι ι K)
        = uF (u : Matrix ι ι K) * B * (uF (↑u⁻¹ : Matrix ι ι K) * uF (u : Matrix ι ι K)) * C *
            uF (↑u⁻¹ : Matrix ι ι K) := by
          rw [uF_inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = uF (u : Matrix ι ι K) * B * uF (↑u⁻¹ : Matrix ι ι K) *
            (uF (u : Matrix ι ι K) * C * uF (↑u⁻¹ : Matrix ι ι K)) := by
          simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' B C := by simp [Matrix.mul_add, Matrix.add_mul]

/-- Conjugation of a block by the constant matrix `u`. -/
theorem conjBlk_apply (u : (Matrix ι ι K)ˣ) (B : Matrix ι ι Fr) :
    conjBlk u B = uF (u : Matrix ι ι K) * B * uF (↑u⁻¹ : Matrix ι ι K) := rfl

/-- **Observations of the third flag are equivariant** when the target and `X` are. -/
theorem isConjEquivariant_obsH (u : (Matrix ι ι K)ˣ) (O : ObsData n)
    {g U τ V X : Matrix (Fin n) (Fin n) (Matrix ι ι Fr)} (hf : IsFactor g U τ V)
    (hA : IsUnit (prefixSquare (reprH g X) O.l O.hl O.R))
    (hg : g.map (conjFrac u).mapMatrix = g.map (conjBlk u))
    (hX : X.map (conjFrac u).mapMatrix = X.map (conjBlk u)) :
    IsConjEquivariant u (obsH O g X) :=
  obsH_eq_of_map _ _ O hf hA hg hX

/-- Equivariance is preserved by constant scalar factors. -/
theorem IsConjEquivariant.const_smul {u : (Matrix ι ι K)ˣ} {M : Matrix ι ι Fr}
    (hM : IsConjEquivariant u M) (c : K) : IsConjEquivariant u (algebraMap K Fr c • M) := by
  unfold IsConjEquivariant at hM ⊢
  have e : (algebraMap K Fr c • M).map (conjFrac u) = algebraMap K Fr c • M.map (conjFrac u) := by
    ext i l
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, conjFrac_C]
  rw [e, hM, Matrix.mul_smul, Matrix.smul_mul]

/-- The scalar block `x I_h` over the rational functions. -/
noncomputable def scalarBlkF (x : K) : Matrix ι ι Fr := algebraMap K Fr x • 1

/-- Both conjugations fix scalar blocks. -/
theorem map_scalarBlkF (u : (Matrix ι ι K)ˣ) (Xs : Matrix (Fin n) (Fin n) K) :
    (Xs.map (scalarBlkF (J := J))).map (conjFrac u).mapMatrix =
      (Xs.map (scalarBlkF (J := J))).map (conjBlk u) := by
  have e : ∀ x : K, conjBlk u (scalarBlkF (J := J) x) = scalarBlkF x := fun x => by
    rw [conjBlk_apply, scalarBlkF, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, uF_mul_inv]
  refine Matrix.ext fun r c => ?_
  simp only [Matrix.map_apply]
  rw [e]
  ext i l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, scalarBlkF, Matrix.smul_apply,
    smul_eq_mul, map_mul, conjFrac_C, Matrix.one_apply]
  split_ifs <;> simp

/-- The target `g_{rc} B_{rc}(b)` over the rational functions, for polynomial blocks `B`. -/
noncomputable def ratTarget (T : Matrix (Fin n) (Fin n) K)
    (Bp : Fin n → Fin n → Matrix ι ι (MvPolynomial (J × ι × ι) K)) :
    Matrix (Fin n) (Fin n) (Matrix ι ι Fr) :=
  fun r c => algebraMap K Fr (T r c) • (Bp r c).map (algebraMap _ Fr)

/-- **The two conjugations agree on the target** when the relative blocks are conjugated by `u`
when their arguments are. -/
theorem map_ratTarget (u : (Matrix ι ι K)ˣ) (T : Matrix (Fin n) (Fin n) K)
    {Bp : Fin n → Fin n → Matrix ι ι (MvPolynomial (J × ι × ι) K)}
    (hB : ∀ r c, (Bp r c).map (conjPoly u) = (u : Matrix ι ι K).map MvPolynomial.C *
      Bp r c * (↑u⁻¹ : Matrix ι ι K).map MvPolynomial.C) :
    (ratTarget T Bp).map (conjFrac u).mapMatrix = (ratTarget T Bp).map (conjBlk u) := by
  have e : ∀ r c, ((Bp r c).map (algebraMap _ Fr)).map (conjFrac u) =
      uF (u : Matrix ι ι K) * (Bp r c).map (algebraMap _ Fr) * uF (↑u⁻¹ : Matrix ι ι K) := by
    intro r c
    have h1 : ((Bp r c).map (algebraMap _ Fr)).map (conjFrac u) =
        ((Bp r c).map (conjPoly u)).map (algebraMap _ Fr) := by
      ext i l
      simp only [Matrix.map_apply, conjFrac_algebraMap]
    have h2 : ∀ w : Matrix ι ι K, (w.map MvPolynomial.C).map
        (algebraMap (MvPolynomial (J × ι × ι) K) Fr) = uF w := by
      intro w
      ext i l
      simp only [Matrix.map_apply, uF]
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (J × ι × ι) K) Fr,
        MvPolynomial.algebraMap_eq]
    rw [h1, hB, Matrix.map_mul, Matrix.map_mul, h2, h2]
  refine Matrix.ext fun r c => ?_
  simp only [Matrix.map_apply]
  rw [conjBlk_apply, ratTarget, Matrix.mul_smul, Matrix.smul_mul, ← e r c]
  ext i l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    conjFrac_C]

end Counting
