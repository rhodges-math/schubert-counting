module

public import SchubertCounting.Paper.CountingDifferentialUpperDirs

/-!
# The third flag in chart coordinates (the differential identity)

The factorization (4.3) `g = U P_{w₀} τ V` determines the variation `δU` of a lower `δg`
(`fsplit_zero`), and the upper analogue of the tangent isomorphism of the pair determines the `x`-
and `ζ`-parts of `D δg` from `N = δU U⁻¹` (`LinTangent.xz_parts`). For every upper `N` its unique
solution is `upperSol`, additive in `N`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- A difference of strictly upper matrices is strictly upper. -/
theorem IsStrictUpperTri.sub {M M' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hM : IsStrictUpperTri M) (hM' : IsStrictUpperTri M') : IsStrictUpperTri (M - M') :=
  fun i j hij => by rw [Matrix.sub_apply, hM i j hij, hM' i j hij, sub_zero]

/-- **The factorization determines `δU`**: if `δU P_{w₀} τ V + U P_{w₀} d V + U P_{w₀} τ δV = 0`
with `δU, δV` strictly upper and `d` block diagonal, then `δU = 0`. -/
theorem fsplit_zero (p : ChartPoint R n h a a' z)
    {δU d δV : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hU : IsStrictUpperTri δU)
    (hd : ∀ r c : Fin n, r ≠ c → d r c = 0) (hV : IsStrictUpperTri δV)
    (e : δU * permBlock Fin.revPerm * p.τ * p.V + p.U * permBlock Fin.revPerm * d * p.V +
      p.U * permBlock Fin.revPerm * p.τ * δV = 0) : δU = 0 := by
  obtain ⟨Ui, hUi, hUiU, hUUi⟩ := p.upper_U.inUpperBorel.exists_inv
  obtain ⟨Vi, hVi, -, hVVi⟩ := p.upper_V.inUpperBorel.exists_inv
  obtain ⟨τi, hτid, hττi, -⟩ := p.diag_τ.exists_inv
  set P : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) := permBlock Fin.revPerm with hPdef
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have h1 : ∀ X, p.V * (Vi * X) = X := fun X => by rw [← Matrix.mul_assoc, hVVi, Matrix.one_mul]
  have h2 : ∀ X, Ui * (p.U * X) = X := fun X => by rw [← Matrix.mul_assoc, hUiU, Matrix.one_mul]
  have h3 : ∀ X, p.τ * (τi * X) = X := fun X => by rw [← Matrix.mul_assoc, hττi, Matrix.one_mul]
  have key : Ui * δU + P * (d * τi) * P + P * (p.τ * (δV * Vi) * τi) * P = 0 := by
    have e0 : Ui * (δU * P * p.τ * p.V + p.U * P * d * p.V + p.U * P * p.τ * δV) * Vi *
        τi * P = 0 := by rw [e]; simp
    rw [← e0]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, h1, h2, h3, hPP, Matrix.mul_one]
  have hτu : IsUpper p.τ := isUpper_of_diag p.diag_τ.1
  have hdiag : ∀ r c : Fin n, r ≠ c → (P * (d * τi) * P) r c = 0 := fun r c hrc => by
    rw [hPdef, permBlock_mul_mul_permBlock_apply, Matrix.mul_apply,
      Finset.sum_eq_single (Fin.revPerm.symm r) (fun m _ hm => by
        rw [hd _ _ (Ne.symm hm), Matrix.zero_mul]) (by simp)]
    rw [hτid _ _ (by simpa using hrc), Matrix.mul_zero]
  obtain ⟨hS0, -, -⟩ := eq_zero_of_tri_sum (hUi.1.mul_strict hU) hdiag
    (IsStrictUpperTri.rev_conj ((hτu.mul_strict (hV.mul_upper hVi.1)).mul_upper
      (isUpper_of_diag hτid))) key
  rw [← Matrix.one_mul δU, ← hUUi, Matrix.mul_assoc, hS0, Matrix.mul_zero]

end Counting
