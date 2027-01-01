module

public import SchubertCounting.Paper.CountingRankLeadingLattice
public import SchubertCounting.Paper.CountingRankLatBasic
public import SchubertCounting.Paper.CountingLatticeLeading

/-!
# The leading-data test

`Counting.OptData.leadingTest` is the leading-data test for `HV = R` and integrality
of `E_0 V`, in the given bases `G_V`, `G_R` (with `Ã_f = G_R⁻¹ A_f G_V`, `Ẽ = E_0 G_V`,
`Σ̃ = G_R⁻¹ Σ`). It reads the orders of the entries of
`Ẽ = E_0 G_V` and the answer to the invertibility over `𝔻` of the reduction
`H_0 = red(G_R⁻¹ H G_V)`; these are the inputs computed by the linear systems over the free skew
field and the weight substitution `φ_a(f) = f((π^{a_i} U_i)_i)`: they give the order of each
`φ_a(g)`, and the rank of an affine pencil tests the invertibility of `H_0`.
For a feasible pair, the test returns `true` exactly when `HV = R` and `E_0 V` consists of integral
columns. It makes `t s` order queries and one invertibility query of size `s`, and `O(t s)` further
operations.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Int

variable {D : Type*} [DivisionRing D] {n : Type*} [Fintype n] [DecidableEq n]

/-- A series is integral iff its order is nonnegative. -/
theorem isIntL_iff_ordL {x : Laur D} : IsIntL x ↔ (0 : WithTop ℤ) ≤ ordL x := by
  by_cases hx : x = 0
  · subst hx
    simp only [ordL, ↓reduceIte, le_top, iff_true]
    exact isIntL_zero
  rw [ordL_of_ne hx, WithTop.coe_nonneg]
  constructor
  · intro h
    by_contra hneg
    exact coeffL_ordZ hx (h _ (not_le.mp hneg))
  · exact fun h j hj => coeffL_lt_ordZ (by omega)

/-- A change of basis by a unit over `𝒪` keeps the lattice. -/
theorem latOf_mul_intUnit {G U : Matrix n n (Laur D)} (hU : IsIntUnit U) :
    latOf (G * U) = latOf G := by
  obtain ⟨hUi, U', hU'i, h1, -⟩ := hU
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨U *ᵥ v, isIntL_mulVec hUi hv, by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨U' *ᵥ v, isIntL_mulVec hU'i hv, by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h1,
      Matrix.mul_one]⟩

end Int

namespace OptData

variable {k : Type*} [Field k] {r s : ℕ} {F : Type*} [Fintype F] (P : OptData k r s F)

/-- **The leading-data test**: `ordE i j` is the order of the entry `(i, j)` of
`E_0 G_V`, and `invH0` the answer to the invertibility of `H_0` over `𝔻`. -/
def leadingTest {t : ℕ} (ordE : Fin t → Fin s → WithTop ℤ) (invH0 : Bool) : Bool :=
  invH0 && decide (∀ i j, (0 : WithTop ℤ) ≤ ordE i j)

end OptData

end Counting
