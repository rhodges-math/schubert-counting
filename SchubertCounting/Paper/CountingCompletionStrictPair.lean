module

public import SchubertCounting.Paper.CountingCompletionStrictSubst

/-!
# `σ_λ` fixes the least pair

The substitution `σ_λ` (`π ↦ λ⁻¹π`, `U_i ↦ λ^{a_i} U_i`) multiplies each `A_f` by the central unit
`λ^{-b_f}` (`substL_rawMat`), so it maps the pencil `H(Y)` to `H(Y')` with `Y'_f = λ^{-b_f} Y_f`
(`substL_secondPencil`), a minimizing substitution of the same determinant order. It maps the
lattices `R_l`, `V_l` of the iteration `R_{l+1} = R_0 + ∑_f A_f V_l` for `H(Y)⁻¹` to those for
`H(Y')⁻¹` (`substL_pairR`, `substL_pairV`). Both iterations end at the extension of the least pair,
so `σ_λ` fixes the extensions of `V_*` and `R_*` (`substL_extendSet`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

private theorem hσ {K : Type} [Field K] {r : ℕ} (a : Fin r → ℤ) (lam : Kˣ) :
    ∀ x, IsIntL x → IsIntL (substL a lam x) :=
  fun _ hx => isIntL_substL _ _ hx

variable {k : Type} [Field k] {r s : ℕ} {F : Type} (P : OptData k r s F)
  {K : Type} [Field K] [Algebra k K] (lam : Kˣ)

/-- `σ_λ(A_f) = λ^{-b_f} A_f`. -/
theorem substL_rawMat (f : F) (i j : Fin s) :
    substL P.a lam (P.rawMat K f i j) =
      constL K r ((lam⁻¹ ^ P.b f : Kˣ) : K) * P.rawMat K f i j := by
  have h1 : (substL P.a lam).comp ((constL K r).comp (algebraMap k K)) =
      (constL K r).comp (algebraMap k K) :=
    RingHom.ext fun c => substL_constL P.a lam _
  have h2 : (substL P.a lam) ∘ letterL K r P.a = letterL K r P.a :=
    funext fun i => substL_letterL P.a lam i
  change substL P.a lam (piPow (P.b f) * ncEval ((constL K r).comp (algebraMap k K))
      (letterL K r P.a) (P.B f i j)) = _ * (piPow (P.b f) * ncEval
        ((constL K r).comp (algebraMap k K)) (letterL K r P.a) (P.B f i j))
  rw [map_mul, substL_piPow, map_ncEval, h1, h2, mul_assoc]

/-- `σ_λ(A_f x) = A_f (σ_λ(x) λ^{-b_f})`. -/
theorem substL_rawMat_mulVec (f : F) (x : Fin s → Laur (SkewD K r)) :
    vecMap (substL P.a lam) (P.rawMat K f *ᵥ x) =
      P.rawMat K f *ᵥ rMul (vecMap (substL P.a lam) x) (constL K r ((lam⁻¹ ^ P.b f : Kˣ) : K)) := by
  rw [vecMap_mulVec]
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, substL_rawMat, rMul, vecMap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [constL_comm _ (P.rawMat K f i j), mul_assoc, constL_comm]

/-- `σ_λ(H(Y)) = H(Y')` with `Y'_f = λ^{-b_f} Y_f`. -/
theorem substL_secondPencil [Fintype F] {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K) :
    (P.secondPencil K Y).map (substL P.a lam) =
      P.secondPencil K (fun f => ((lam⁻¹ ^ P.b f : Kˣ) : K) • Y f) := by
  refine Matrix.ext fun p q => ?_
  simp only [Matrix.map_apply, OptData.secondPencil, map_sum, map_mul, substL_rawMat,
    substL_constL, Matrix.smul_apply, smul_eq_mul, map_mul (constL K r)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [constL_comm _ (P.rawMat K f p.1 q.1), mul_assoc]

/-- A coefficient map commutes with the slices `K_{ij}`. -/
theorem vecMap_invSlice {h : ℕ} (φ : Laur (SkewD K r) →+* Laur (SkewD K r))
    (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) (i j : Fin h)
    (x : Fin s → Laur (SkewD K r)) :
    vecMap φ (invSlice Hi i j x) = invSlice (Hi.map φ) i j (vecMap φ x) := by
  funext p
  simp only [vecMap, invSlice]
  rw [RingHom.map_mulVec]
  congr 2
  funext q
  by_cases hq : q.2 = j <;> simp [hq]


/-- The extended initial lattice `Σ𝒪^s` is fixed. -/
theorem substL_sigma :
    vecMap (substL P.a lam) '' latOf (P.sigmaMat.map (extendL (k := k) K r)) =
      latOf (P.sigmaMat.map (extendL (k := k) K r)) := by
  have hS : P.sigmaMat.map (extendL (k := k) K r) = diagonal fun i => piPow (P.g i) := by
    rw [OptData.sigmaMat, diagonal_map (map_zero _)]
    congr 1
    funext i
    rw [extendL_eq_mapL, mapL_piPow]
  rw [image_latOf _ (substL P.a lam⁻¹) (hσ P.a lam) (hσ P.a lam⁻¹) (substL_inv P.a lam), hS,
    substL_diagonal_piPow, latOf_mul_unit _ (isIntUnit_constDiag _)]

omit [Algebra k K] in
/-- The slices `K_{ij} w` of a set `T` are mapped to the slices of its image. -/
theorem substL_slices {h : ℕ} (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r)))
    (T : Set (Fin s → Laur (SkewD K r))) :
    vecMap (substL P.a lam) '' {z | ∃ i j w, w ∈ T ∧ z = invSlice Hi i j w} =
      {z | ∃ i j w, w ∈ vecMap (substL P.a lam) '' T ∧
        z = invSlice (Hi.map (substL P.a lam)) i j w} := by
  ext z
  constructor
  · rintro ⟨_, ⟨i, j, w, hw, rfl⟩, rfl⟩
    exact ⟨i, j, _, ⟨w, hw, rfl⟩, vecMap_invSlice _ Hi i j w⟩
  · rintro ⟨i, j, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, j, w, hw, rfl⟩, vecMap_invSlice _ Hi i j w⟩

/-- The image of `{A_f x : x ∈ X}` for a right `𝒪`-closed set `X`. -/
theorem substL_famImg (X : Set (Fin s → Laur (SkewD K r))) (hX : IsRClosed X) :
    vecMap (substL P.a lam) '' {y | ∃ f x, x ∈ X ∧ y = P.rawMat K f *ᵥ x} =
      {y | ∃ f x, x ∈ vecMap (substL P.a lam) '' X ∧ y = P.rawMat K f *ᵥ x} := by
  have hX' : IsRClosed (vecMap (substL P.a lam) '' X) := by
    rw [← rSpan_eq_self hX, image_rSpan _ (substL P.a lam⁻¹) (hσ P.a lam) (hσ P.a lam⁻¹)
      (substL_inv P.a lam)]
    exact isRClosed_rSpan _
  ext y
  constructor
  · rintro ⟨_, ⟨f, x, hx, rfl⟩, rfl⟩
    refine ⟨f, _, hX'.2.2 _ ⟨x, hx, rfl⟩ _ (isIntL_C _), substL_rawMat_mulVec P lam f x⟩
  · rintro ⟨f, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨_, ⟨f, rMul x (constL K r (((lam⁻¹ ^ P.b f)⁻¹ : Kˣ) : K)),
      hX.2.2 _ hx _ (isIntL_C _), rfl⟩, ?_⟩
    rw [substL_rawMat_mulVec, vecMap_rMul, substL_constL]
    congr 1
    funext i
    simp only [rMul, mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      map_one, mul_one]

/-- `σ_λ(R_l) = R_l'` and `σ_λ(V_l) = V_l'` for the iteration `R_{l+1} = R_0 + ∑_f A_f V_l` with
`H(Y')⁻¹ = σ_λ(H(Y)⁻¹)`. -/
theorem substL_pairR {h : ℕ} (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r)))
    (l : ℕ) : vecMap (substL P.a lam) '' P.pairR Hi l = P.pairR (Hi.map (substL P.a lam)) l := by
  have himg := image_rSpan (n := Fin s) _ (substL P.a lam⁻¹) (hσ P.a lam) (hσ P.a lam⁻¹)
    (substL_inv P.a lam)
  induction l with
  | zero => exact substL_sigma P lam
  | succ l ih =>
    rw [OptData.pairR, OptData.pairR, himg, Set.image_union, substL_sigma,
      substL_famImg P lam _ (isRClosed_rSpan _), himg, substL_slices, ih]

/-- `σ_λ(V_l) = V_l'`. -/
theorem substL_pairV {h : ℕ} (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r)))
    (l : ℕ) : vecMap (substL P.a lam) '' P.pairV Hi l = P.pairV (Hi.map (substL P.a lam)) l := by
  rw [OptData.pairV, OptData.pairV,
    image_rSpan _ (substL P.a lam⁻¹) (hσ P.a lam) (hσ P.a lam⁻¹) (substL_inv P.a lam),
    substL_slices,
    substL_pairR]

/-- **`σ_λ` fixes the extended least pair**: given the least maximizing pair at the maximum `d` and
a minimizing substitution `Y` over `K`. -/
theorem substL_extendSet [Fintype F] [FiniteDimensional k K] {d : ℤ}
    {Vs Rs : Set (Fin s → Laur (SkewD k r))}
    (hLP : P.LeastPairAt d Vs Rs) {h : ℕ} (hh : 0 < h) (Y : F → Matrix (Fin h) (Fin h) K)
    (hY : IsOrdDet (P.secondPencil K Y) (h * d)) :
    vecMap (substL P.a lam) '' extendSet K Rs = extendSet K Rs ∧
      vecMap (substL P.a lam) '' extendSet K Vs = extendSet K Vs := by
  obtain ⟨u, hu⟩ := hY.isUnit
  set Hi := (↑u⁻¹ : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r)))
  have h1 : P.secondPencil K Y * Hi = 1 := by rw [← hu]; exact u.mul_inv
  have h2 : Hi * P.secondPencil K Y = 1 := by rw [← hu]; exact u.inv_mul
  obtain ⟨hR, hV, -⟩ := hLP.2.1 h K Y Hi hh hY h1 h2
  set Y' := fun f => ((lam⁻¹ ^ P.b f : Kˣ) : K) • Y f
  have hY' : IsOrdDet (P.secondPencil K Y') (h * d) := by
    rw [← substL_secondPencil]; exact hY.substL P.a lam
  have h1' : P.secondPencil K Y' * Hi.map (substL P.a lam) = 1 := by
    rw [← substL_secondPencil, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2' : Hi.map (substL P.a lam) * P.secondPencil K Y' = 1 := by
    rw [← substL_secondPencil, ← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨hR', hV', -⟩ := hLP.2.1 h K Y' _ hh hY' h1' h2'
  exact ⟨by rw [hR, substL_pairR, ← hR', hR], by rw [hV, substL_pairV, ← hV', hV]⟩

end Counting
