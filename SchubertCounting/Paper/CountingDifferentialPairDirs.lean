module

public import SchubertCounting.Paper.CountingDifferentialTau

/-!
# Chart directions of the pair (the differential identity)

The products of the factors of Construction 2.22 are invertible (`factorProd_exists_inv`), and for
`z ≤ a` a chart variation is a lower orbit tangent: `δ(X P_z) = δX P_z` with `δX` strictly lower
(`chartDiff_lower`). Hence for any directions `(ξ_x, ξ_y)` the target variation
`δg = (δgA b - g δgB) gB⁻¹ = N g`, `N = δX X⁻¹ - g δY Y⁻¹ g⁻¹`, is lower, and by the tangent
isomorphism of the pair its differential has `x`- and `y`-parts `(ξ_x, ξ_y)` (`IsDiff.pair_dirs`).
-/

@[expose] public section

namespace Counting

open Matrix DualNumber BruhatIntervals BruhatIntervals.TypeA

section Inv

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The shear `1 + q E_{cp}` has inverse `1 - q E_{cp}`. -/
theorem shear_mul_shear_neg {c p : Fin n} (hcp : c ≠ p) (q : Q) :
    shear c p q * shear c p (-q) = 1 := by
  rw [shear, shear, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, single_mul_single_of_ne (h := hcp.symm), add_zero,
    add_assoc, ← single_add, add_neg_cancel, single_zero, add_zero]

/-- The product of the factors of Construction 2.22 along any word is invertible. -/
theorem factorProd_exists_inv (w : List (Fin (n - 1))) (ch : List Bool) (q : ℕ → Q) :
    ∃ F : Matrix (Fin n) (Fin n) Q, F * factorProd w ch q = 1 ∧ factorProd w ch q * F = 1 := by
  induction w generalizing ch q with
  | nil => exact ⟨1, by simp [factorProd]⟩
  | cons i w ih =>
    cases ch with
    | nil => exact ⟨1, by simp [factorProd]⟩
    | cons b ch =>
      cases b with
      | true =>
        obtain ⟨F, h1, h2⟩ := ih ch q
        refine ⟨F * permBlock (adjSwap i), ?_, ?_⟩
        · simp only [factorProd]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (permBlock _), permBlock_adjSwap_mul_self,
            Matrix.one_mul, h1]
        · simp only [factorProd]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ F, h2, Matrix.one_mul,
            permBlock_adjSwap_mul_self]
      | false =>
        obtain ⟨F, h1, h2⟩ := ih ch fun j => q (j + 1)
        have hne := (letterLeft_ne_letterRight i).symm
        refine ⟨F * shear (letterRight i) (letterLeft i) (-q 0), ?_, ?_⟩
        · simp only [factorProd]
          have e : shear (letterRight i) (letterLeft i) (-q 0) *
              shear (letterRight i) (letterLeft i) (q 0) = 1 := by
            simpa using shear_mul_shear_neg hne (-q 0)
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (shear _ _ (-q 0)), e, Matrix.one_mul, h1]
        · simp only [factorProd]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ F, h2, Matrix.one_mul,
            shear_mul_shear_neg hne]

/-- A lower unitriangular matrix has a lower triangular two-sided inverse. -/
theorem IsLowerUni.exists_inv {X : Matrix (Fin n) (Fin n) Q} (hX : IsLowerUni X) :
    ∃ Y : Matrix (Fin n) (Fin n) Q, IsLowerTri Y ∧ Y * X = 1 ∧ X * Y = 1 := by
  set P : Matrix (Fin n) (Fin n) Q := permBlock Fin.revPerm
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have hB : InUpperBorel (P * X * P) := by
    refine ⟨fun r c hcr => ?_, fun k => ?_⟩
    · rw [permBlock_mul_mul_permBlock_apply]
      exact hX.1 _ _ (by simpa [Fin.rev_lt_rev] using hcr)
    · rw [permBlock_mul_mul_permBlock_apply]; simp [hX.2]
  obtain ⟨Z, hZ, h1, h2⟩ := hB.exists_inv
  refine ⟨P * Z * P, fun r c hrc => ?_, ?_, ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply]
    exact hZ.1 _ _ (by simpa [Fin.rev_lt_rev] using hrc)
  · calc P * Z * P * X = P * (Z * (P * X * P)) * P := by
          simp only [Matrix.mul_assoc, hPP, Matrix.mul_one]
      _ = 1 := by rw [h1, Matrix.mul_one, hPP]
  · calc X * (P * Z * P) = P * ((P * X * P) * Z) * P := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P P, hPP, Matrix.one_mul]
      _ = 1 := by rw [h2, Matrix.mul_one, hPP]

end Inv

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- **Chart variations are lower orbit tangents** (`z ≤ a`): `δ(X P_z) = δX P_z`, `δX` strictly
lower. -/
theorem chartDiff_lower (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (q ξ : ℕ → Matrix (Fin h) (Fin h) R) : ∃ δX : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      IsStrictLowerTri δX ∧
        chartDiff (insertionWord a) (scanChoices a z) q ξ = δX * permBlock z := by
  have hX := isLowerUni_shearX hz (varyParams q ξ)
  refine ⟨epsMat (shearX a z (varyParams q ξ)), fun r c hrc => ?_, ?_⟩
  · change epsBlk (shearX a z (varyParams q ξ) r c) = 0
    rcases hrc.lt_or_eq with h | h
    · rw [hX.1 r c h, epsBlk_zero]
    · subst h; rw [hX.2, epsBlk_one]
  · rw [← epsMat_factorProd]
    change epsMat (chartMatrix a z (varyParams q ξ)) = _
    rw [chartMatrix_eq hz, epsMat_mul, epsMat_permBlock, Matrix.mul_zero, zero_add,
      fstMat_permBlock]

/-- The chart differential is additive in the directions. -/
theorem chartDiff_sub (w : List (Fin (n - 1))) (ch : List Bool)
    (q ξ ξ' : ℕ → Matrix (Fin h) (Fin h) R) :
    chartDiff w ch q (fun k => ξ k - ξ' k) = chartDiff w ch q ξ - chartDiff w ch q ξ' := by
  have e := chartDiff_lincomb w ch q ξ' ξ (-1)
  simp only [neg_smul, one_smul, ← sub_eq_neg_add] at e
  rw [e]

/-- A strictly lower matrix is lower. -/
theorem IsStrictLowerTri.isLowerTri' {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hM : IsStrictLowerTri M) : IsLowerTri M := fun i j hij => hM i j hij.le

/-- **The `x`- and `y`-parts from the tangent isomorphism of the pair**: if
`δg gB = δgA(ξ_x) b - g δgB(ξ_y) + gA β` with `β` upper, then a solution of the linearized system at
`δg` has `x`- and `y`-parts `(ξ_x, ξ_y)`. -/
theorem LinTangent.xy_parts {p : ChartPoint R n h a a' z}
    {δT : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (hlin : LinTangent p δT ξ)
    (hpair : PairTangentIso p) (ξx : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (ξy : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R)
    (β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (hβ : IsUpper β)
    (eT : δT * p.gB = chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξx) * p.b -
        p.T * chartDiff (insertionWord a') (scanChoices a' z) p.y (extendZero ξy) + p.gA * β) :
    outX ξ = extendZero ξx ∧ outY ξ = extendZero ξy := by
  obtain ⟨δb, -, -, -, hδb, -, -, -, eP, -, -⟩ := hlin
  obtain ⟨b', hb', -, hbb'⟩ := p.borel_b.exists_inv
  set ex : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R := fun k => outX ξ k.1 - ξx k
  set ey : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R := fun k => outY ξ k.1 - ξy k
  have hex : extendZero ex = fun k => outX ξ k - extendZero ξx k := funext fun k => by
    by_cases hk : k < paramCount a z
    · simp [ex, extendZero, hk]
    · simp [extendZero, outX, hk]
  have hey : extendZero ey = fun k => outY ξ k - extendZero ξy k := funext fun k => by
    by_cases hk : k < paramCount a' z
    · simp [ey, extendZero, hk]
    · simp [extendZero, outY, hk]
  have hupβ : IsUpper (b' * (β - δb)) :=
    hb'.1.mul fun r c hcr => by rw [Matrix.sub_apply, hβ r c hcr, hδb r c hcr, sub_zero]
  have hsol : ∃ β, IsUpper β ∧
      chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ex) * p.b -
        p.T * chartDiff (insertionWord a') (scanChoices a' z) p.y (extendZero ey) =
          0 * (p.gA * p.b) + p.gA * p.b * β := by
    refine ⟨_, hupβ, ?_⟩
    rw [hex, hey, chartDiff_sub, chartDiff_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.zero_mul,
      zero_add, Matrix.mul_assoc p.gA, ← Matrix.mul_assoc p.b, hbb', Matrix.one_mul]
    have e2 : p.dA ξ * p.b - p.T * p.dB ξ = δT * p.gB - p.gA * δb := by
      rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, ← eP]; abel
    simp only [ChartPoint.dA, ChartPoint.dB] at e2
    rw [show ∀ A B C E : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      A - C - (B - E) = (A - B) - (C - E) from fun _ _ _ _ => by abel, e2, eT, Matrix.mul_sub]
    abel
  have hzero : ∃ β, IsUpper β ∧
      chartDiff (insertionWord a) (scanChoices a z) p.x
          (extendZero (0 : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)) * p.b -
        p.T * chartDiff (insertionWord a') (scanChoices a' z) p.y
          (extendZero (0 : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R)) =
          0 * (p.gA * p.b) + p.gA * p.b * β :=
    ⟨0, fun _ _ _ => rfl, by simp [extendZero_zero, chartDiff_zero]⟩
  have huniq := (hpair 0 (fun _ _ _ => rfl)).unique (y₁ := (ex, ey)) (y₂ := (0, 0)) hsol hzero
  have h1 := congrArg Prod.fst huniq
  have h2 := congrArg Prod.snd huniq
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · have := congrFun (congrArg extendZero h1) k
    rw [hex, extendZero_zero] at this
    exact sub_eq_zero.mp this
  · have := congrFun (congrArg extendZero h2) k
    rw [hey, extendZero_zero] at this
    exact sub_eq_zero.mp this

namespace IsDiff

variable {p : ChartPoint R n h a a' z}
  {D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) →
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}

/-- **Pair directions** (the differential identity; `z ≤ a`, `z ≤ a'`): for directions
`(ξ_x, ξ_y)` the variation `δg = δX X⁻¹ g - g δY Y⁻¹` is lower, `δg gB = δgA b - g δgB`, and the
`x`- and `y`-parts of `D δg` are `(ξ_x, ξ_y)`, by the tangent isomorphism of the pair. -/
theorem pair_dirs (hD : IsDiff p D) (hpair : PairTangentIso p)
    (hzA : (permutationCoxeterSystem n).BruhatLE z a)
    (hzB : (permutationCoxeterSystem n).BruhatLE z a')
    (ξx : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (ξy : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R) :
    ∃ δT, IsLowerTri δT ∧
      δT * p.gB = chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξx) * p.b -
        p.T * chartDiff (insertionWord a') (scanChoices a' z) p.y (extendZero ξy) ∧
      outX (D δT) = extendZero ξx ∧ outY (D δT) = extendZero ξy := by
  obtain ⟨dXA, hdXA, eA⟩ := chartDiff_lower hzA p.x (extendZero ξx)
  obtain ⟨dXB, hdXB, eB⟩ := chartDiff_lower hzB p.y (extendZero ξy)
  obtain ⟨YA, hYA, hYXA, -⟩ := (isLowerUni_shearX hzA p.x).exists_inv
  obtain ⟨YB, hYB, hYXB, -⟩ := (isLowerUni_shearX hzB p.y).exists_inv
  have hgA : p.gA = shearX a z p.x * permBlock z := chartMatrix_eq hzA p.x
  have hgB : p.gB = shearX a' z p.y * permBlock z := chartMatrix_eq hzB p.y
  set δT := dXA * YA * p.T - p.T * dXB * YB
  have hlow : IsLowerTri δT :=
    ((hdXA.isLowerTri'.mul hYA).mul p.lower).sub ((p.lower.mul hdXB.isLowerTri').mul hYB)
  have hpr : p.T * (shearX a' z p.y * permBlock z) = shearX a z p.x * permBlock z * p.b := by
    rw [← hgA, ← hgB]; exact p.pair
  have eT : δT * p.gB = chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξx) * p.b -
      p.T * chartDiff (insertionWord a') (scanChoices a' z) p.y (extendZero ξy) := by
    rw [eA, eB, hgB, Matrix.sub_mul]
    congr 1
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hpr, ← Matrix.mul_assoc YA, ← Matrix.mul_assoc YA,
        hYXA, Matrix.one_mul, Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc YB, hYXB, Matrix.one_mul]
  refine ⟨δT, hlow, eT, ?_⟩
  exact (hD.tangent δT hlow).xy_parts hpair ξx ξy 0 (fun _ _ _ => rfl)
    (by rw [eT, Matrix.mul_zero, add_zero])

end IsDiff

end Counting
