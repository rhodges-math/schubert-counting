module

public import SchubertCounting.Paper.CountingDigitsTrialLemma

/-!
# The trial range, upper inclusions for the optimization data

For optimization data `P` (`A_f = π^{b_f} B_f((π^{a_i} U_i)_i)`, `Σ = diag(π^{g_i})`) at the new
costs with maximum `d'`, least maximizing pair `(V_*', R_*')` (`OptData.LeastPairAt`) and a
minimizing substitution `Y` of size `h ≤ s + 1` over a finite extension `K`, take trial bases
`S_V`, `S_R` with
`|d' - (vol S_R - vol S_V)| ≤ B` and the trial data `M_f = S_R⁻¹ A_f S_V`, `Σ_0 = S_R⁻¹ Σ` with
all entries of order at least `-B`. Then `S_V⁻¹ V_*'` and `S_R⁻¹ R_*'` lie in `π^{-2sB₁}𝒪^s`,
`B₁ = (s+1)²B`: the lattice iteration commutes with the two changes of basis, so both lattices
are contained in `π^{-2sB₁}𝒪^s`; if the substitution uses an extension of constants, the bound
there implies the same bound over the original field (`isOrdGe_map`, `mem_piLat_of_map`).

For the trial range, `vol S_R - vol S_V = md`, and `|d' - md| ≤ B` by the bound on the change of
the optimum under a change of costs.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Map

variable {D D' : Type*} [DivisionRing D] [DivisionRing D'] {φ : D →+* D'}

/-- Entry orders survive a coefficientwise map. -/
theorem isOrdGe_map {m n : Type*} {X : Matrix m n (Laur D)} {e : ℤ} (hX : IsOrdGe X e) :
    IsOrdGe (X.map (mapL φ)) e := fun i j => by
  have := isIntL_mapL (φ := φ) (hX i j)
  rwa [map_mul, mapL_piPow] at this

/-- An injective coefficient map reflects membership in `π^j𝒪^s`. -/
theorem mem_piLat_of_map {s : ℕ} (hφ : Function.Injective φ) {x : Fin s → Laur D} {j : ℤ}
    (hx : (fun i => mapL φ (x i)) ∈ piLat s j) : x ∈ piLat s j :=
  mem_piLat.2 fun i t ht => hφ (by rw [← coeffL_mapL, mem_piLat.1 hx i t ht, map_zero])

/-- `(X.map φ) (φ x) = φ (X x)`. -/
theorem map_mulVec_mapL {s : ℕ} (X : Matrix (Fin s) (Fin s) (Laur D)) (x : Fin s → Laur D) :
    X.map (mapL φ) *ᵥ (fun i => mapL φ (x i)) = fun i => mapL φ ((X *ᵥ x) i) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

end Map

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F]

end Counting
