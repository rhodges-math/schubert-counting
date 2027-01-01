module

public import SchubertCounting.Paper.CountingLocalSolve
public import SchubertCounting.Paper.CountingDifferentialInvert
public import SchubertCounting.Paper.CountingFormulaSpace

/-!
# The tangent isomorphism for the pair `(F, G)`

At a chart point (`ChartPoint`, the solution in the charts (2.25) of `F` and `G`), the tangent map
`(v₁, v₂) ↦ v₁ - g_* v₂` in chart coordinates is `PairTangentIso`: for each lower `N` there is
exactly one pair of chart directions `(ξ_x, ξ_y)` with `δgA b - g δgB ≡ N M` modulo `M 𝔟⁺`,
`M = gA b`. Both sides have dimension `ℓ(w)`. Here (`pairTangentIso_of_exists`): solutions exist
for every `N` by hypothesis (the tangents of a family of solutions), and they are unique because the
stabilizer `{N lower : N M ∈ M 𝔟⁺} = X 𝒮 X⁻¹` (`gA = X P_z`) has dimension `m`, so the count
`ℓ(a) - ℓ(z) + ℓ(a') - ℓ(z) + m = N` of (2.10) applies (`eq_of_solution_of_finrank_le`).
-/

@[expose] public section

namespace Counting

open Matrix Module BruhatIntervals BruhatIntervals.TypeA

variable {K : Type*} [Field K] {n h : ℕ}

/-- `extendZero` of a linear combination. -/
theorem extendZero_lincomb {d : ℕ} (t : K) (ξ ξ' : Fin d → Matrix (Fin h) (Fin h) K) :
    extendZero (t • ξ + ξ') = fun k => t • extendZero ξ k + extendZero ξ' k :=
  funext fun k => by unfold extendZero; split_ifs <;> simp

/-- **The chart form of the tangent map** `(ξ_x, ξ_y) ↦ δgA(ξ_x) b - g δgB(ξ_y)`, a linear
map. -/
def pairMap (a a' z : Equiv.Perm (Fin n)) (x y : ℕ → Matrix (Fin h) (Fin h) K)
    (T b : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) :
    ((Fin (paramCount a z) → Matrix (Fin h) (Fin h) K) ×
      (Fin (paramCount a' z) → Matrix (Fin h) (Fin h) K)) →ₗ[K]
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) where
  toFun ξ := chartDiff (insertionWord a) (scanChoices a z) x (extendZero ξ.1) * b -
    T * chartDiff (insertionWord a') (scanChoices a' z) y (extendZero ξ.2)
  map_add' ξ ξ' := by
    have e1 := extendZero_lincomb (1 : K) ξ.1 ξ'.1
    have e2 := extendZero_lincomb (1 : K) ξ.2 ξ'.2
    simp only [one_smul] at e1 e2
    simp only [Prod.fst_add, Prod.snd_add, e1, e2]
    have c1 := chartDiff_lincomb (insertionWord a) (scanChoices a z) x (extendZero ξ.1)
      (extendZero ξ'.1) (1 : K)
    have c2 := chartDiff_lincomb (insertionWord a') (scanChoices a' z) y (extendZero ξ.2)
      (extendZero ξ'.2) (1 : K)
    simp only [one_smul] at c1 c2
    rw [c1, c2, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' t ξ := by
    have e1 := extendZero_lincomb t ξ.1 0
    have e2 := extendZero_lincomb t ξ.2 0
    simp only [add_zero] at e1 e2
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    have z1 : extendZero (0 : Fin (paramCount a z) → Matrix (Fin h) (Fin h) K) = fun _ => 0 :=
      funext fun k => by unfold extendZero; split_ifs <;> rfl
    have z2 : extendZero (0 : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) K) = fun _ => 0 :=
      funext fun k => by unfold extendZero; split_ifs <;> rfl
    rw [z1] at e1
    rw [z2] at e2
    simp only [add_zero] at e1 e2
    rw [e1, e2]
    have c1 := chartDiff_lincomb (insertionWord a) (scanChoices a z) x (extendZero ξ.1)
      (fun _ => 0) t
    have c2 := chartDiff_lincomb (insertionWord a') (scanChoices a' z) y (extendZero ξ.2)
      (fun _ => 0) t
    simp only [add_zero, chartDiff_zero] at c1 c2
    rw [c1, c2, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- The coordinates on the stabilizer `X 𝒮 X⁻¹`: the entries of `X⁻¹ N X` at the positions of
`𝒮` (2.10). -/
def stabCoord (z : Equiv.Perm (Fin n)) (X Xi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) :
    (LowerIdx n → Matrix (Fin h) (Fin h) K) →ₗ[K] (AllowedPos z → Matrix (Fin h) (Fin h) K) where
  toFun ν e := (Xi * lowerEmb n h K ν * X) e.1.row e.1.col
  map_add' ν ν' := by
    funext e
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
  map_smul' t ν := by
    funext e
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply,
      RingHom.id_apply]

/-- **The stabilizer of `M = X P_z b` in the lower matrices** is detected by `stabCoord`: if
`N M + M β = 0` with `N` lower, `β` upper, and the `𝒮`-entries of `X⁻¹ N X` vanish, then
`N = 0`. -/
theorem lowerEmb_eq_zero_of_stab {z : Equiv.Perm (Fin n)}
    {X Xi b bi β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)} (hX : IsLowerUni X)
    (hXi : IsLowerUni Xi) (hl : Xi * X = 1) (hr : X * Xi = 1) (hb : IsUpper b)
    (hbi : IsUpper bi) (hbb : b * bi = 1) (hβ : IsUpper β)
    (ν : LowerIdx n → Matrix (Fin h) (Fin h) K)
    (e : lowerEmb n h K ν * (X * permBlock z * b) + X * permBlock z * b * β = 0)
    (hθ : stabCoord z X Xi ν = 0) : ν = 0 := by
  set N := lowerEmb n h K ν
  set L := Xi * N * X
  have hL : IsLowerTri L :=
    (IsLowerTri.mul (IsLowerTri.mul hXi.1 (isLowerTri_lowerEmb ν)) hX.1)
  have hP : (permBlock z * permBlock z⁻¹ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) = 1
    := by rw [permBlock_mul, mul_inv_cancel, permBlock_one]
  have hLe : L = -(permBlock z * (b * β * bi) * permBlock z⁻¹) := by
    have e1 : L * permBlock z * b = -(permBlock z * b * β) := by
      have := congrArg (fun A => Xi * A) e
      simp only [Matrix.mul_add, Matrix.mul_zero] at this
      rw [eq_neg_iff_add_eq_zero]
      simp only [L, Matrix.mul_assoc] at this ⊢
      rw [← Matrix.mul_assoc Xi X, hl, Matrix.one_mul] at this
      exact this
    calc L = L * permBlock z * b * bi * permBlock z⁻¹ := by
          rw [Matrix.mul_assoc (L * permBlock z) b bi, hbb, Matrix.mul_one, Matrix.mul_assoc, hP,
            Matrix.mul_one]
      _ = -(permBlock z * (b * β * bi) * permBlock z⁻¹) := by
          rw [e1]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  have hL0 : L = 0 := by
    ext r c : 1
    rw [Matrix.zero_apply]
    by_cases hcr : c ≤ r
    · by_cases hal : z.symm r ≤ z.symm c
      · exact congrFun hθ ⟨⟨(r, c), hcr⟩, hal⟩
      · rw [hLe, Matrix.neg_apply, permBlock_mul_mul_permBlock_apply,
          ((hb.mul hβ).mul hbi) _ _ (by simpa [Equiv.Perm.inv_def] using not_le.1 hal), neg_zero]
    · exact hL r c (not_le.1 hcr)
  have hN : N = 0 := by
    calc N = X * L * Xi := by
          simp only [L, Matrix.mul_assoc]; rw [hr, Matrix.mul_one, ← Matrix.mul_assoc, hr,
            Matrix.one_mul]
      _ = 0 := by rw [hL0, Matrix.mul_zero, Matrix.zero_mul]
  rw [← lowerRes_lowerEmb (R := K) ν]
  change lowerRes N = 0
  rw [hN]
  rfl

/-- The dimension count of (2.10) in the form used by `eq_of_solution_of_finrank_le`. -/
theorem finrank_pair_le (a a' z : Equiv.Perm (Fin n))
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n) :
    finrank K ((Fin (paramCount a z) → Matrix (Fin h) (Fin h) K) ×
        (Fin (paramCount a' z) → Matrix (Fin h) (Fin h) K)) +
      finrank K (AllowedPos z → Matrix (Fin h) (Fin h) K) ≤
      finrank K (LowerIdx n → Matrix (Fin h) (Fin h) K) := by
  rw [finrank_prod, finrank_fun_blocks, finrank_fun_blocks, finrank_fun_blocks,
    finrank_fun_blocks, Fintype.card_fin, Fintype.card_fin,
    show Fintype.card (LowerIdx n) = numLower n from Fintype.card_congr (Equiv.refl _), ← hdim,
    numParams]
  apply le_of_eq
  ring

/-- **The tangent isomorphism for `(F, G)`**: if for every lower `N` some chart directions solve
`δgA b - g δgB ≡ N M` modulo `M 𝔟⁺`, then they are unique, by the dimension count
`ℓ(a) - ℓ(z) + ℓ(a') - ℓ(z) + m = N` of (2.10). -/
theorem pairTangentIso_of_exists {a a' z : Equiv.Perm (Fin n)} (p : ChartPoint K n h a a' z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hex : ∀ N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K), IsLowerTri N →
      ∃ ξ β, IsUpper β ∧ pairMap a a' z p.x p.y p.T p.b ξ = N * (p.gA * p.b) + p.gA * p.b * β) :
    PairTangentIso p := by
  intro N hN
  obtain ⟨ξ, β, hβ, e⟩ := hex N hN
  refine ⟨ξ, ⟨β, hβ, e⟩, fun ξ' ⟨β', hβ', e'⟩ => ?_⟩
  set X := shearX a z p.x
  set Xi := shearXInv a z p.x
  obtain ⟨bi, hbi, -, hbb⟩ := p.borel_b.exists_inv
  have hgA : p.gA = X * permBlock z := chartMatrix_eq hz p.x
  have hN' : lowerEmb n h K (lowerRes N) = N := lowerEmb_lowerRes hN
  refine eq_of_solution_of_finrank_le (pairMap a a' z p.x p.y p.T p.b) (lowerEmb n h K)
    (p.gA * p.b) (fun ν => hex _ (isLowerTri_lowerEmb ν)) (stabCoord z X Xi) (fun ν β₀ hβ₀ e₀ hθ =>
      ?_) (finrank_pair_le a a' z hdim) (ν := lowerRes N) hβ' hβ (by rw [hN']; exact e')
    (by rw [hN']; exact e)
  rw [hgA] at e₀
  exact lowerEmb_eq_zero_of_stab (isLowerUni_shearX hz p.x) (isLowerUni_shearXInv hz p.x)
    (shearXInv_mul_shearX a z p.x) (shearX_mul_shearXInv a z p.x) p.borel_b.1 hbi.1 hbb hβ₀ ν
    e₀ hθ

/-- The `x`-part of a list indexed like the list `Q`, as a list of length `ℓ(a) - ℓ(z)`. -/
theorem extendZero_outX {a a' z : Equiv.Perm (Fin n)}
    (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K) :
    extendZero (fun k : Fin (paramCount a z) => outX ξ k.1) = outX ξ :=
  funext fun k => by unfold extendZero outX; split_ifs with h1 <;> simp [h1]

/-- The `y`-part of a list indexed like the list `Q`, as a list of length `ℓ(a') - ℓ(z)`. -/
theorem extendZero_outY {a a' z : Equiv.Perm (Fin n)}
    (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K) :
    extendZero (fun k : Fin (paramCount a' z) => outY ξ k.1) = outY ξ :=
  funext fun k => by unfold extendZero outY; split_ifs with h1 <;> simp [h1]

/-- **The tangent isomorphism for `(F, G)` from enough tangents**: if the linearized system of the
three charts has a solution for every lower target variation `δg`, then `PairTangentIso` holds.
The chart directions for `N` are those of the tangent with `δg = N g`. -/
theorem pairTangentIso_of_linTangent {a a' z : Equiv.Perm (Fin n)} (p : ChartPoint K n h a a' z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hspan : ∀ δT, IsLowerTri δT → ∃ ξ, LinTangent p δT ξ) : PairTangentIso p := by
  refine pairTangentIso_of_exists p hz hdim fun N hN => ?_
  obtain ⟨ξ, δb, δU, δV, δc, hδb, -, -, -, eP, -, -⟩ := hspan (N * p.T) (hN.mul p.lower)
  obtain ⟨bi, hbi, -, hbb⟩ := p.borel_b.exists_inv
  refine ⟨(fun k => outX ξ k.1, fun k => outY ξ k.1), -(bi * δb),
    fun r c hrc => by rw [Matrix.neg_apply, (hbi.1.mul hδb) r c hrc, neg_zero], ?_⟩
  change chartDiff _ _ p.x (extendZero fun k : Fin (paramCount a z) => outX ξ k.1) * p.b -
    p.T * chartDiff _ _ p.y (extendZero fun k : Fin (paramCount a' z) => outY ξ k.1) = _
  rw [extendZero_outX, extendZero_outY]
  change p.dA ξ * p.b - p.T * p.dB ξ = _
  have hpair : p.T * p.gB = p.gA * p.b := p.pair
  calc p.dA ξ * p.b - p.T * p.dB ξ = N * (p.T * p.gB) - p.gA * δb := by
        rw [← Matrix.mul_assoc, show p.dA ξ * p.b = N * p.T * p.gB + p.T * p.dB ξ - p.gA * δb
          by rw [eP]; abel]
        abel
    _ = N * (p.gA * p.b) + p.gA * p.b * -(bi * δb) := by
        rw [hpair, Matrix.mul_neg, Matrix.mul_assoc p.gA, ← Matrix.mul_assoc p.b, hbb,
          Matrix.one_mul, sub_eq_add_neg]

end Counting
