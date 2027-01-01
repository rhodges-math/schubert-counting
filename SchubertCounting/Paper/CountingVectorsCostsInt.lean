module

public import SchubertCounting.Paper.CountingVectorsCosts
public import SchubertCounting.Paper.CountingLatticeDetBound

/-!
# The integer costs `δ W*`, `δ Ω`

The comparisons `CostComparisons` are stated for integer costs. With
`δ = |det 𝓔|`, the costs `δ W*` (`intCost`) and `δ Ω` (`intWeightCost`) are integers
(`intCost_cast`, `intWeightCost_cast`), and multiplying all costs by `δ > 0` changes no strict
comparison. Here:
* `Δ₀` and the numerators over `ℤ[q]` (`anchorDetZ`, `cramerNumZ`) have the supports of those
  over `ℂ[q]` (`support_anchorDetZ`, `support_cramerNumZ`), with exponents in `[0, m]`;
* the cost of a monomial is `δ` times the reading of its value, and the cost of `μ_e` is
  `δ Ω_e`, since `ν μ_e = ω_e`.
-/

@[expose] public section

namespace Counting

open MvPolynomial Matrix

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- `M(q)` over `ℤ[q]` maps to `M(q)` over `ℂ[q]`. -/
theorem formalMatZ_map :
    (formalMatZ a a' z).map (MvPolynomial.map (Int.castRingHom ℂ)) = formalMatrix a a' z := by
  rw [formalMatZ, paramMatrix_map]
  simp [formalMatrix, Function.comp_def]

/-- `Δ₀` over `ℤ[q]` maps to `Δ₀` over `ℂ[q]`. -/
theorem anchorDetZ_map (L : Label n (numParams a a' z)) :
    MvPolynomial.map (Int.castRingHom ℂ) (anchorDetZ a a' z L) = anchorDet a a' z L := by
  rw [anchorDet, anchorMat, ← formalMatZ_map, submatrix_map, anchorDetZ, RingHom.map_det,
    RingHom.mapMatrix_apply]

/-- The numerators over `ℤ[q]` map to those over `ℂ[q]`. -/
theorem cramerNumZ_map (L : Label n (numParams a a' z)) (e : LowerPos n) (f : AllowedPos z) :
    MvPolynomial.map (Int.castRingHom ℂ) (cramerNumZ a a' z L e f) = cramerNum a a' z L e f := by
  rw [cramerNum, anchorMat, ← formalMatZ_map, submatrix_map, cramerNumZ]
  set φ := MvPolynomial.map (Int.castRingHom ℂ) (σ := Fin (numParams a a' z))
  set B := (formalMatZ a a' z).submatrix (anchorRows z L) id
  have h1 : (adjugate B).map φ = adjugate (B.map φ) := φ.map_adjugate B
  calc φ ((formalMatZ a a' z * adjugate B) e f)
      = ((formalMatZ a a' z * adjugate B).map φ) e f := rfl
    _ = ((formalMatZ a a' z).map φ * (adjugate B).map φ) e f := by rw [Matrix.map_mul]
    _ = _ := by rw [h1]

/-- `ℤ → ℂ` is injective. -/
theorem int_cast_injective : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective

/-- `Δ₀` has the same support over `ℤ[q]` and over `ℂ[q]`. -/
theorem support_anchorDetZ (L : Label n (numParams a a' z)) :
    (anchorDetZ a a' z L).support = (anchorDet a a' z L).support := by
  rw [← anchorDetZ_map, support_map_of_injective _ (int_cast_injective)]

/-- The numerators have the same support over `ℤ[q]` and over `ℂ[q]`. -/
theorem support_cramerNumZ (L : Label n (numParams a a' z)) (e : LowerPos n) (f : AllowedPos z) :
    (cramerNumZ a a' z L e f).support = (cramerNum a a' z L e f).support := by
  rw [← cramerNumZ_map, support_map_of_injective _ (int_cast_injective)]

/-- The exponents of `Δ₀` and of the numerators lie in `[0, m]`. -/
theorem exp_le_of_mem {L : Label n (numParams a a' z)} {f : MvPolynomial (Fin (numParams a a' z)) ℤ}
    (hf : f ∈ insert (anchorDetZ a a' z L) (Set.range fun p : LowerPos n × AllowedPos z =>
      cramerNumZ a a' z L p.1 p.2)) {k : Fin (numParams a a' z) →₀ ℕ} (hk : k ∈ f.support)
    (i : Fin (numParams a a' z)) : k i ≤ Fintype.card (AllowedPos z) := by
  rcases hf with rfl | ⟨⟨e, f⟩, rfl⟩
  · rw [support_anchorDetZ] at hk
    exact (monomial_le_degreeOf i hk).trans (degreeOf_det_rows_le a a' z _ i)
  · rw [support_cramerNumZ, cramerNum_eq_det] at hk
    exact (monomial_le_degreeOf i hk).trans (degreeOf_det_rows_le a a' z _ i)

variable {a a' z} {d : ℕ}

/-- **The integer cost `δ W*_i`** of `q_i`. -/
noncomputable def intCost (L : Label n d) (i : Fin d) : ℤ :=
  ⌊(L.weight : ℚ) * commonValues L i⌋

/-- **The integer cost `δ Ω_e`** of `t_e`. -/
noncomputable def intWeightCost (L : Label n d) (e : LowerPos n) : ℤ :=
  ⌊(L.weight : ℚ) * commonCost n e⌋

variable {L : Label n d}

/-- `δ W*_i` is an integer. -/
theorem intCost_cast (hL : L.IsLabel z) (hn : 0 < n) (i : Fin d) :
    (intCost L i : ℚ) = L.weight * commonValues L i := by
  obtain ⟨k, hk⟩ := (intDigits_values hL hn i).exists_int (vecRadix n)
  rw [Int.cast_natCast] at hk
  rw [intCost, commonValues, hk, Int.floor_intCast]

/-- `δ Ω_e` is an integer. -/
theorem intWeightCost_cast (e : LowerPos n) :
    (intWeightCost L e : ℚ) = L.weight * commonCost n e := by
  obtain ⟨k, hk⟩ := (intDigits_stdWeight (Int.natCast_nonneg L.weight) e).exists_int (vecRadix n)
  rw [Int.cast_natCast] at hk
  rw [intWeightCost, commonCost, hk, Int.floor_intCast]

variable {L : Label n (numParams a a' z)}

end Counting
