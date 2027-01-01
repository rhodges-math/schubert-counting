module

public import SchubertCounting.Paper.CountingTwoListMiddle

/-!
# Inverse blocks of the middle matrix `A_α(S_X, Y)` (Lemma 8.29 (i))

Let `M` be the pencil (8.30) over the division algebra containing the second list, and let `S_X`
be a constant tuple whose evaluations preserve fullness for pencils of size `t + 1`
(Proposition 7.48 in the first list, with bound `s + 1`). The block `f(S_X)` of `M(S_X)⁻¹`
selected by a row and a column has the minimum entry order of the generic block `f(X)`, no
terms below it and an invertible initial matrix. Splitting acts on the Laurent coefficients, so
the same holds for the corresponding block `f_α(S_X, Y)` of `A_α(S_X, Y)⁻¹`.

* `middle_split_profile`: the split block of `M(S_X)⁻¹` has the generic order and profile.
* `middleSquare_profile`: the block `f_α(S_X, Y)` of `A_α(S_X, Y)⁻¹` has the same profile.
-/

@[expose] public section

namespace Counting.OrderMin

open CentralMultivar GaussSeries Matrix SkewFields FixedJoin

noncomputable section

variable {k D F : Type} [Field k] [DivisionRing D] [Field F] [Algebra k D]
  {g r t p b bound : ℕ}

local notation "ActLaur" => Laur (MNSeries (CostGroup (Fin g) 0) D)

/-- **Lemma 8.29 (i), split block of `M(S_X)⁻¹`.** If the constant tuple `S_X` preserves
fullness for pencils of size `t + 1`, the block of `M(S_X)⁻¹` selected by `u` and `v`, after
splitting, has the order of the generic block of `M(X)⁻¹`, no lower terms and an invertible
initial matrix. -/
theorem middle_split_profile (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x))
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) (Laur k)) (Y : Fin r → D)
    (X : Fin g → Matrix (Fin p) (Fin p) k)
    (hFull : PreservesFullness (RingHom.id D) (fun l => (optLetter X l).map (algebraMap k D))
      bound) (hs : t + 1 ≤ bound)
    (J : (Matrix (Fin t) (Fin t) ActLaur)ˣ) (hJ : J.val = letterPencilLaur (activeXCoeffs C Y))
    (A : (Matrix (Fin t × Fin p) (Fin t × Fin p) (Laur D))ˣ)
    (hA : A.val = letterTensorLaur (RingHom.id D) (activeXCoeffs C Y)
      (fun l => (optLetter X l).map (algebraMap k D)))
    (u v : Fin t → k) :
    ExactScalarProfile (scalarTensorOutput (ψ ∘ u) (ψ ∘ v)
      ((laurRegularFlat ρ (A⁻¹).val).submatrix (scalarSplitIndex (Fin t) (Fin b) p)
        (scalarSplitIndex (Fin t) (Fin b) p)))
      (ordL (genericScalarOutput J (mapL (algebraMap k D) ∘ MNSeries.C ∘ u)
        (mapL (algebraMap k D) ∘ MNSeries.C ∘ v))) := by
  have hid (x : Laur D) : mapL (RingHom.id D) x = x := laur_ext fun _ => rfl
  let U₀ : Matrix Unit (Fin t) (Laur k) := replicateRow Unit (MNSeries.C ∘ u)
  let V₀ : Matrix (Fin t) Unit (Laur k) := replicateCol Unit (MNSeries.C ∘ v)
  let U := U₀.map (mapL (algebraMap k D))
  let V' := V₀.map (mapL (algebraMap k D))
  let Z := fun l => (optLetter X l).map (algebraMap k D)
  have hZ0 : Z none = 1 := (algebraMap k D).mapMatrix.map_one
  let P := rankKronR (h := p) (U.map (mapL (RingHom.id D))) * (A⁻¹).val *
    rankKronR (h := p) (V'.map (mapL (RingHom.id D)))
  let f := genericScalarOutput J (mapL (algebraMap k D) ∘ MNSeries.C ∘ u)
    (mapL (algebraMap k D) ∘ MNSeries.C ∘ v)
  have hp : ScalarOutputProfile f P := by
    have H := fixedTuple_output_profile (RingHom.id D) Z hZ0
      (fun l a c x => Algebra.commutes (optLetter X l a c) x) hFull hs (activeXCoeffs C Y)
      U V' J hJ A hA
    dsimp only at H
    let inc : Laur D →+* ActLaur :=
      mapL (MNSeries.C : D →+* MNSeries (CostGroup (Fin g) 0) D)
    have hf : f = (U.map inc * (J⁻¹).val * V'.map inc) () () := rfl
    rw [hf]
    rcases H with ⟨hz, hP⟩ | ⟨hn, hLead, hLo⟩
    · exact Or.inl ⟨by rw [hz, Matrix.zero_apply], hP⟩
    · exact Or.inr ⟨fun h => hn (Matrix.ext fun ⟨⟩ ⟨⟩ => h), hLead, hLo⟩
  let eS := scalarSplitIndex (Fin t) (Fin b) p
  let eO := scalarSplitIndex Unit (Fin b) p
  have hρU : laurRegularFlat ρ (U.map (mapL (RingHom.id D))) =
      rankKronR (replicateRow Unit (MNSeries.C ∘ (ψ ∘ u))) := by
    have hU : U.map (mapL (RingHom.id D)) = U₀.map (mapL (algebraMap k D)) :=
      Matrix.ext fun i j => hid _
    rw [hU, laurRegularFlat_mapL_scalar ρ (algebraMap k D) ψ hφ]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp [U₀, replicateRow, mapL_C]
  have hρV : laurRegularFlat ρ (V'.map (mapL (RingHom.id D))) =
      rankKronR (replicateCol Unit (MNSeries.C ∘ (ψ ∘ v))) := by
    have hV : V'.map (mapL (RingHom.id D)) = V₀.map (mapL (algebraMap k D)) :=
      Matrix.ext fun i j => hid _
    rw [hV, laurRegularFlat_mapL_scalar ρ (algebraMap k D) ψ hφ]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp [V₀, replicateCol, mapL_C]
  have hP : (laurRegularFlat ρ P).submatrix eO eO =
      scalarTensorOutput (ψ ∘ u) (ψ ∘ v)
        ((laurRegularFlat ρ (A⁻¹).val).submatrix eS eS) := by
    dsimp only [P]
    rw [laurRegularFlat_mul, laurRegularFlat_mul, ← Matrix.submatrix_mul_equiv _ _ eO eS eO,
      ← Matrix.submatrix_mul_equiv _ _ eO eS eS]
    simp only [eO, eS, scalarRegularFlat_kron, hρU, hρV, scalarTensorOutput]
  exact hP ▸ (ExactScalarProfile.submatrix_iff eO _ _).mpr (hp.toExact.regularFlat ρ)

variable {K : Type} [Field K] {a : ℕ}

local notation "𝕋" => TensorGenField k (Fin g) (Fin r) a b

/-- **Lemma 8.29 (i) for `A_α(S_X, Y)`.** Let `S_X` preserve fullness for pencils of size
`t + 1`. If `A_α(S_X, Y)` is invertible, the block of its inverse selected by `u` and `v` has
the order of the generic block of `M(X)⁻¹`, no lower terms and an invertible initial matrix. -/
theorem middleSquare_profile (hb : 0 < b) (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x))
    (χ : 𝕋 →+* K) (κ : F →+* K) (hχ : ∀ x, χ (algebraMap k 𝕋 x) = κ (ψ x))
    (Y : Fin r → D) (hY : ∀ j, (tensorGenericSecond k g r a b j).map χ = (ρ (Y j)).map κ)
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) k) (cost : Fin g ⊕ Fin r → ℤ)
    (X : Fin g → Matrix (Fin p) (Fin p) k)
    (hFull : PreservesFullness (RingHom.id D) (fun l => (optLetter X l).map (algebraMap k D))
      bound) (hs : t + 1 ≤ bound)
    (J : (Matrix (Fin t) (Fin t) ActLaur)ˣ)
    (hJ : J.val = letterPencilLaur (activeXCoeffs (OrderPrice.valuedCoefficients C cost) Y))
    (A : (Matrix ((Fin t × Fin b) × Fin p) ((Fin t × Fin b) × Fin p) (Laur 𝕋))ˣ)
    (hA : A.val = middleSquare a b C cost X) (u v : Fin t → k) :
    ExactScalarProfile
      (scalarTensorOutput (algebraMap k 𝕋 ∘ u) (algebraMap k 𝕋 ∘ v) (A⁻¹).val)
      (ordL (genericScalarOutput J (mapL (algebraMap k D) ∘ MNSeries.C ∘ u)
        (mapL (algebraMap k D) ∘ MNSeries.C ∘ v))) := by
  let W := OrderPrice.valuedCoefficients C cost
  let Zt := fun l => (optLetter X l).map (algebraMap k D)
  let e := scalarSplitIndex (Fin t) (Fin b) p
  have hOrd := detOrder_middleSquare hb ρ ψ hφ χ κ hχ Y hY C cost X
  have hQ : IsUnit (letterTensorLaur (RingHom.id D) (activeXCoeffs W Y) Zt) := by
    rw [letterTensor_active_eq]
    by_contra hn
    have h1 : detOrder (middleSquare a b C cost X) = ⊤ :=
      hOrd.trans (congrArg (scaleDetOrder b) (detOrder_eq_top_iff.mpr hn))
    exact detOrder_eq_top_iff.mp h1 (hA ▸ A.isUnit)
  let Q := hQ.unit
  have hMap := middleSquare_map ρ ψ hφ χ κ hχ Y hY C cost X
  let Q' := ((laurRegularFlatUnit ρ Q).map
    (Matrix.reindexRingEquiv (Laur F) e.symm).toMonoidHom).map
      (mapL κ).mapMatrix.toMonoidHom
  have hUnit : A.map (mapL χ).mapMatrix.toMonoidHom = Q' := Units.ext (by
    change A.val.map (mapL χ) = _
    rw [hA, hMap]
    rfl)
  have hInv : (A⁻¹).val.map (mapL χ) =
      ((laurRegularFlat ρ (Q⁻¹).val).submatrix e e).map (mapL κ) :=
    congrArg (fun Z : (Matrix ((Fin t × Fin b) × Fin p) _ (Laur K))ˣ => (Z⁻¹).val) hUnit
  have hOut := middle_split_profile ρ ψ hφ W Y X hFull hs J hJ Q rfl u v
  have hc (w : Fin t → k) : χ ∘ (algebraMap k 𝕋 ∘ w) = κ ∘ (ψ ∘ w) :=
    funext fun i => hχ (w i)
  apply (ExactScalarProfile.map_iff χ _ _).mp
  rw [scalarTensorOutput_map, hInv, hc u, hc v, ← scalarTensorOutput_map]
  exact (ExactScalarProfile.map_iff κ _ _).mpr hOut

end

end Counting.OrderMin
