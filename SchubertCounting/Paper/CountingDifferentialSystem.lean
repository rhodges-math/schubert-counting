module

public import SchubertCounting.Paper.CountingDifferentialLinear
public import SchubertCounting.Paper.CountingDifferentialFactor
public import SchubertCounting.Paper.CountingTangentFlags

/-!
# The linearized system of the three charts

At a point `p` of the three charts (`ChartPoint`) write `gA = X(x) P_z`, `gB = Y(y) P_z` and
`gC = Z(ζ) P_v` for the representatives, and `δgA, δgB, δgC` for the chart differentials in the
directions of a list `ξ` indexed by `Q`. The linearized equations of the pair (2.7), of the third
flag and of the factorization (4.3) are `LinTangent p δg ξ`:

* `δg gB + g δgB = δgA b + gA δb`, with `δb` upper;
* `δgA = δU gC c + U δgC c + U gC δc`, with `δU` strictly upper and `δc` upper;
* `δg = δU P τ V + U P δτ V + U P τ δV`, with `δV` strictly upper and `δτ = diag(ξ_τ τ)`.

Every tangent vector satisfies them (`IsTangentAt.linTangent`), they are linear
(`LinTangent.lincomb`), and by the tangent isomorphism of the pair and its upper analogue in chart
coordinates (`PairTangentIso`, `UpperTangentIso`) they determine `ξ` from `δg`
(`LinTangent.eq_zero`).
-/

@[expose] public section

namespace Counting

open Matrix DualNumber BruhatIntervals BruhatIntervals.TypeA

section Tri

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- A strictly upper, a diagonal and a strictly lower matrix with zero sum all vanish. -/
theorem eq_zero_of_tri_sum {S D L : Matrix (Fin n) (Fin n) Q} (hS : IsStrictUpperTri S)
    (hD : ∀ r c : Fin n, r ≠ c → D r c = 0) (hL : IsStrictLowerTri L) (h : S + D + L = 0) :
    S = 0 ∧ D = 0 ∧ L = 0 := by
  have e : ∀ r c, S r c + D r c + L r c = 0 := fun r c => by
    simpa using congrFun (congrFun h r) c
  have key : ∀ r c, S r c = 0 ∧ D r c = 0 ∧ L r c = 0 := by
    intro r c
    have er := e r c
    rcases lt_trichotomy r c with hrc | rfl | hrc
    · rw [hD r c hrc.ne, hL r c hrc.le, add_zero, add_zero] at er
      exact ⟨er, hD r c hrc.ne, hL r c hrc.le⟩
    · rw [hS r r le_rfl, hL r r le_rfl, zero_add, add_zero] at er
      exact ⟨hS r r le_rfl, er, hL r r le_rfl⟩
    · rw [hS r c hrc.le, hD r c hrc.ne', zero_add, zero_add] at er
      exact ⟨hS r c hrc.le, hD r c hrc.ne', er⟩
  exact ⟨by ext r c; exact (key r c).1, by ext r c; exact (key r c).2.1,
    by ext r c; exact (key r c).2.2⟩

/-- Upper times strictly upper is strictly upper. -/
theorem IsUpper.mul_strict {A B : Matrix (Fin n) (Fin n) Q} (hA : IsUpper A)
    (hB : IsStrictUpperTri B) : IsStrictUpperTri (A * B) := fun r c hcr => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases lt_or_ge m r with h | h
  · rw [hA r m h, zero_mul]
  · rw [hB m c (le_trans hcr h), mul_zero]

/-- Strictly upper times upper is strictly upper. -/
theorem IsStrictUpperTri.mul_upper {A B : Matrix (Fin n) (Fin n) Q} (hA : IsStrictUpperTri A)
    (hB : IsUpper B) : IsStrictUpperTri (A * B) := fun r c hcr => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases lt_or_ge c m with h | h
  · rw [hB m c h, mul_zero]
  · rw [hA r m (le_trans h hcr), zero_mul]

/-- Conjugation by `P_{w₀}` turns strictly upper matrices into strictly lower ones. -/
theorem IsStrictUpperTri.rev_conj {M : Matrix (Fin n) (Fin n) Q} (hM : IsStrictUpperTri M) :
    IsStrictLowerTri (permBlock Fin.revPerm * M * permBlock Fin.revPerm) := fun r c hrc => by
  rw [permBlock_mul_mul_permBlock_apply]
  exact hM _ _ (by simpa [Fin.rev_le_rev] using hrc)

/-- A diagonal matrix with unit diagonal blocks has a diagonal two-sided inverse. -/
theorem IsDiagUnit.exists_inv {τ : Matrix (Fin n) (Fin n) Q} (hτ : IsDiagUnit τ) :
    ∃ τ' : Matrix (Fin n) (Fin n) Q, (∀ r c : Fin n, r ≠ c → τ' r c = 0) ∧ τ * τ' = 1 ∧
      τ' * τ = 1 := by
  refine ⟨diagonal fun k => ↑(hτ.2 k).unit⁻¹, fun r c h => diagonal_apply_ne _ h, ?_, ?_⟩
  · ext r c
    rw [Matrix.mul_diagonal]
    by_cases hrc : r = c
    · subst hrc
      rw [Matrix.one_apply_eq]; exact (hτ.2 r).mul_val_inv
    · rw [hτ.1 r c hrc, zero_mul, Matrix.one_apply_ne hrc]
  · ext r c
    rw [Matrix.diagonal_mul]
    by_cases hrc : r = c
    · subst hrc
      rw [Matrix.one_apply_eq]; exact (hτ.2 r).val_inv_mul
    · rw [hτ.1 r c hrc, mul_zero, Matrix.one_apply_ne hrc]

end Tri

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The chart differential is additive and homogeneous in the directions. -/
theorem chartDiff_lincomb (w : List (Fin (n - 1))) (ch : List Bool)
    (q ξ ξ' : ℕ → Matrix (Fin h) (Fin h) R) (t : R) :
    chartDiff w ch q (fun k => t • ξ k + ξ' k) = t • chartDiff w ch q ξ + chartDiff w ch q ξ' := by
  induction w generalizing ch q ξ ξ' with
  | nil => simp [chartDiff]
  | cons i w ih =>
    cases ch with
    | nil => simp [chartDiff]
    | cons b ch =>
      cases b with
      | true => simp only [chartDiff]; rw [ih, Matrix.mul_add, Matrix.mul_smul]
      | false =>
        simp only [chartDiff]
        rw [ih ch (fun j => q (j + 1)) (fun j => ξ (j + 1)) (fun j => ξ' (j + 1)), Matrix.add_mul,
          Matrix.smul_mul, Matrix.single_add, ← Matrix.smul_single, Matrix.add_mul,
          Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, smul_add]
        abel

/-- The chart differential vanishes in the zero direction. -/
theorem chartDiff_zero (w : List (Fin (n - 1))) (ch : List Bool)
    (q : ℕ → Matrix (Fin h) (Fin h) R) :
    chartDiff w ch q (fun _ => 0) = 0 := by
  induction w generalizing ch q with
  | nil => simp [chartDiff]
  | cons i w ih =>
    cases ch with
    | nil => simp [chartDiff]
    | cons b ch =>
      cases b with
      | true => simp only [chartDiff]; rw [ih, Matrix.mul_zero]
      | false => simp only [chartDiff]; rw [ih]; simp

/-- The representative `gA = X(x) P_z` of `F`. -/
abbrev ChartPoint.gA (p : ChartPoint R n h a a' z) := chartMatrix a z p.x

/-- The representative `gB = Y(y) P_z` of `G`. -/
abbrev ChartPoint.gB (p : ChartPoint R n h a a' z) := chartMatrix a' z p.y

/-- The representative `gC = Z(ζ) P_v` of `H`, `v = w₀ a'`. -/
abbrev ChartPoint.gC (p : ChartPoint R n h a a' z) := chartMatrix a (Fin.revPerm * a') p.ζ

/-- The chart differential `δgA` in the `x`-directions of a list indexed by `Q`. -/
def ChartPoint.dA (p : ChartPoint R n h a a' z)
    (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
  chartDiff (insertionWord a) (scanChoices a z) p.x (outX ξ)

/-- The chart differential `δgB` in the `y`-directions of a list indexed by `Q`. -/
def ChartPoint.dB (p : ChartPoint R n h a a' z)
    (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
  chartDiff (insertionWord a') (scanChoices a' z) p.y (outY ξ)

/-- The chart differential `δgC` in the `ζ`-directions of a list indexed by `Q`. -/
def ChartPoint.dC (p : ChartPoint R n h a a' z)
    (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
  chartDiff (insertionWord a) (scanChoices a (Fin.revPerm * a')) p.ζ (outZ ξ)

/-- The variation `δτ = diag(ξ_τ τ)` of the diagonal factor. -/
def ChartPoint.dTau (p : ChartPoint R n h a a' z)
    (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
  diagonal fun j => ξ (tIdx j.1 j.2) * p.τ j j

/-- **The linearized system of the three charts**: the linearized pair (2.7), third flag and
factorization (4.3) at `p`, for the target variation `δg` and the list `ξ` of right logarithmic
variations of `Q`. -/
def LinTangent (p : ChartPoint R n h a a' z)
    (δT : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) : Prop :=
  ∃ δb δU δV δc : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
    IsUpper δb ∧ IsStrictUpperTri δU ∧ IsStrictUpperTri δV ∧ IsUpper δc ∧
    δT * p.gB + p.T * p.dB ξ = p.dA ξ * p.b + p.gA * δb ∧
    p.dA ξ = δU * p.gC * p.c + p.U * p.dC ξ * p.c + p.U * p.gC * δc ∧
    δT = δU * permBlock Fin.revPerm * p.τ * p.V + p.U * permBlock Fin.revPerm * p.dTau ξ * p.V +
      p.U * permBlock Fin.revPerm * p.τ * δV

/-- **The tangent isomorphism of the pair in chart coordinates**. With `M = gA b = g gB`, for every
lower `N` there is exactly one pair of chart directions `(ξ_x, ξ_y)` with `δgA b - g δgB ≡ N M`
modulo `M 𝔟⁺`. -/
def PairTangentIso (p : ChartPoint R n h a a' z) : Prop :=
  ∀ N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R), IsLowerTri N →
    ∃! ξ : (Fin (paramCount a z) → Matrix (Fin h) (Fin h) R) ×
        (Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R),
      ∃ β, IsUpper β ∧
        chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξ.1) * p.b -
            p.T * chartDiff (insertionWord a') (scanChoices a' z) p.y (extendZero ξ.2) =
          N * (p.gA * p.b) + p.gA * p.b * β

/-- **The upper analogue of the tangent isomorphism of the pair in chart coordinates** (`F = U H`):
for every upper `N` there is exactly one pair `(ξ_x, ξ_ζ)` with `δgA - U δgC c ≡ N gA` modulo
`gA 𝔟⁺`. -/
def UpperTangentIso (p : ChartPoint R n h a a' z) : Prop :=
  ∀ N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R), IsUpper N →
    ∃! ξ : (Fin (paramCount a z) → Matrix (Fin h) (Fin h) R) ×
        (Fin (paramCount a (Fin.revPerm * a')) → Matrix (Fin h) (Fin h) R),
      ∃ β, IsUpper β ∧
        chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξ.1) -
            p.U * chartDiff (insertionWord a) (scanChoices a (Fin.revPerm * a')) p.ζ
              (extendZero ξ.2) * p.c =
          N * p.gA + p.gA * β

/-- Every position of `Q` is a `y`, `τ`, `ζ` or `x` position. -/
theorem outIdx_cases (i : Fin (outLen n a a' z)) :
    (∃ k hk, i = yIdx (a := a) k hk) ∨ (∃ j hj, i = tIdx j hj) ∨
      (∃ k hk, i = zIdx (z := z) k hk) ∨ ∃ k hk, i = xIdx (a' := a') k hk := by
  obtain ⟨i, hi⟩ := i
  unfold outLen at hi
  by_cases h1 : i < paramCount a' z
  · exact Or.inl ⟨paramCount a' z - 1 - i, by omega, Fin.ext (by simp [yIdx]; omega)⟩
  by_cases h2 : i < paramCount a' z + n
  · exact Or.inr (Or.inl ⟨i - paramCount a' z, by omega, Fin.ext (by simp [tIdx]; omega)⟩)
  by_cases h3 : i < paramCount a' z + n + paramCount a (Fin.revPerm * a')
  · exact Or.inr (Or.inr (Or.inl ⟨paramCount a' z + n + paramCount a (Fin.revPerm * a') - 1 - i,
      by omega, Fin.ext (by simp [zIdx]; omega)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i - (paramCount a' z + n + paramCount a (Fin.revPerm * a')),
      by omega, Fin.ext (by simp [xIdx]; omega)⟩))

end Counting
