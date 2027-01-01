module

public import SchubertCounting.Paper.CountingDifferentialPiForm

/-!
# The alternating part of `𝒦` on `ζ` (the differential identity)

On lists supported on the `ζ`-positions of `Q` the alternating part of `𝒦` is minus the tensor of
the one-chart formula for the chart of `H` (`kForm_alt_third`): the list `ζ` is reversed in `Q`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The `ζ`-positions of `Q`. -/
def IsZPos (i : Fin (outLen n a a' z)) : Prop :=
  paramCount a' z + n ≤ i.val ∧ i.val < paramCount a' z + n + paramCount a (Fin.revPerm * a')

/-- The `ζ`-positions are decidable. -/
instance (i : Fin (outLen n a a' z)) : Decidable (IsZPos i) := by
  unfold IsZPos; infer_instance

/-- A sum over `Q` of terms vanishing off the `ζ`-positions. -/
theorem sum_zPos {M : Type*} [AddCommMonoid M] (F : Fin (outLen n a a' z) → M)
    (hF : ∀ i, ¬ IsZPos i → F i = 0) :
    ∑ i, F i = ∑ k : Fin (paramCount a (Fin.revPerm * a')), F (zIdx k.1 k.2) := by
  symm
  refine Fintype.sum_of_injective (fun k : Fin (paramCount a (Fin.revPerm * a')) =>
    zIdx (z := z) k.1 k.2) (fun k k' e => ?_) _ _ (fun i hi => hF i ?_) (fun k => rfl)
  · simp only [zIdx, Fin.ext_iff] at e
    ext; omega
  · rintro ⟨h1, h2⟩
    exact hi ⟨⟨paramCount a' z + n + paramCount a (Fin.revPerm * a') - 1 - i.val, by omega⟩,
      Fin.ext (by simp [zIdx]; omega)⟩

/-- The pairing with a list supported on the `ζ`-positions. -/
theorem lpair_zPos {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    (hψ : SupportedOn IsZPos ψ) (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    lpair ψ ξ = ∑ k : Fin (paramCount a (Fin.revPerm * a')), (outZ ψ k * outZ ξ k).trace := by
  rw [lpair, sum_zPos _ fun i hi => by rw [hψ i hi, Matrix.zero_mul, Matrix.trace_zero]]
  simp [outZ]

/-- **The alternating part of `𝒦` on `ζ`**: for lists supported on the `ζ`-positions it is
`-π_H` on `ζ` (the differential identity, the third flag). -/
theorem kForm_alt_third (p : ChartPoint R n h a a' z)
    {φ ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    (hφ : SupportedOn IsZPos φ) (hψ : SupportedOn IsZPos ψ) :
    lpair φ (kForm p.rows ψ) - lpair ψ (kForm p.rows φ) =
      -piForm p.rowsZ (outZ φ) (outZ ψ) := by
  rw [lpair_kForm_sub]
  set G : Fin (outLen n a a' z) → Fin (outLen n a a' z) → R := fun i j => if i < j then
    (φ i * diagBlock p.rows i j (ψ j)).trace - (ψ i * diagBlock p.rows i j (φ j)).trace
    else 0 with hG
  have hrow : ∀ i, ¬ IsZPos i → ∀ j, G i j = 0 := fun i hi j => by
    simp [hG, hφ i hi, hψ i hi]
  have hcol : ∀ j, ¬ IsZPos j → ∀ i, G i j = 0 := fun j hj i => by
    simp [hG, hφ j hj, hψ j hj, diagBlock_zero]
  have ez : ∀ (f : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R)
      (k : Fin (paramCount a (Fin.revPerm * a'))), f (zIdx k.1 k.2) = outZ f k :=
    fun f k => by simp [outZ, k.2]
  have hzz : ∀ k k' : Fin (paramCount a (Fin.revPerm * a')), G (zIdx k.1 k.2) (zIdx k'.1 k'.2) =
      if k' < k then piTerm (p.rowsZ[k'.1]'(by rw [p.rowsZ_length]; exact k'.2))
        (p.rowsZ[k.1]'(by rw [p.rowsZ_length]; exact k.2)) (outZ ψ k') (outZ φ k')
        (outZ ψ k) (outZ φ k) else 0 := fun k k' => by
    have e1 : zIdx (z := z) k.1 k.2 < zIdx k'.1 k'.2 ↔ k' < k := by
      rw [Fin.lt_def, Fin.lt_def]; simp only [zIdx]; omega
    have e2 : ∀ (f g : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) i j,
        (f i * diagBlock p.rows i j (g j)).trace = (g j * diagBlock p.rows j i (f i)).trace :=
      fun f g i j => by rw [Matrix.trace_mul_comm, trace_diagBlock_mul]
    simp only [hG, e1]
    rw [e2 φ ψ (zIdx k.1 k.2) (zIdx k'.1 k'.2), e2 ψ φ (zIdx k.1 k.2) (zIdx k'.1 k'.2)]
    simp only [diagBlock_inl_inl p.rows (p.rows_zIdx k' k'.2) (p.rows_zIdx k k.2), ez, piTerm]
  calc (∑ i, ∑ j, G i j)
      = ∑ i, ∑ k : Fin (paramCount a (Fin.revPerm * a')), G i (zIdx k.1 k.2) :=
        Finset.sum_congr rfl fun i _ => sum_zPos (G i) fun j hj => hcol j hj i
    _ = ∑ k : Fin (paramCount a (Fin.revPerm * a')),
          ∑ k' : Fin (paramCount a (Fin.revPerm * a')), G (zIdx k.1 k.2) (zIdx k'.1 k'.2) := by
        rw [sum_zPos _ fun i hi => by simp [hrow i hi]]
    _ = _ := by
        rw [← piForm_swap, piForm_eq_sum_of_length p.rowsZ_length]
        simp only [hzz]
        rw [Finset.sum_comm]

end Counting
