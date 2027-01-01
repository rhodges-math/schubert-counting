module

public import SchubertCounting.Paper.CountingPrimeGenDet
public import SchubertCounting.Paper.CountingPrimeFV
public import SchubertCounting.Paper.CountingLatticeOptimizer

/-!
# The substitution `Y_f = 1` minimizes the normalized order

For every substitution of size `h` on the second factor, the product bounds give determinant
order at least `ℓ h δ` after substituting generic first matrices of size `ℓ`. At `h = 1` with all
`Y_f = 1` the order is exactly `ℓ δ`. These inequalities pass to determinant orders over the
division ring, so the substitution `Y_f = 1` minimizes the normalized order.

For the data `primeData` at one prime over `𝔽_{p₀}`, given the product bounds at the costs:
* `Counting.orddet_second_ge`: every full substitution has `orddet H(Y) ≥ h δ`;
* `Counting.orddet_second_one`, `Counting.orddet_pencilSum`: `H` is invertible with
  `orddet H = δ`; hence a full substitution exists (`Counting.hasFull_primeData`);
* `Counting.eq_of_minFormula`: the maximum `d` of `vol R - vol V` over the lattice pairs with
  `A_f V ⊆ R` is `δ`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))
  (κ : Fin (numParams a a' z) → ℤ) (τ : LowerPos n → ℤ) {p : ℕ} [Fact p.Prime]
  {s m : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m) (gs : ℤ)
  (hPB : ProductBounds a a' z L κ τ p) (hC : CostComparisons a a' z L κ τ)
  (m₀ : Fin (numParams a a' z) →₀ ℕ) (hm₀ : IsLeastMono a a' z κ (anchorDetZ a a' z L) m₀)
  (hγ : ((anchorDetZ a a' z L).coeff m₀ : ZMod p) ≠ 0)
include hPB hC hm₀ hγ

/-- **Every full substitution has `orddet H(Y) ≥ h δ`.** -/
theorem orddet_second_ge {h : ℕ} (hh : 0 < h) {K : Type} [Field K] [Algebra (ZMod p) K]
    [FiniteDimensional (ZMod p) K] (Y : Fin m → Matrix (Fin h) (Fin h) K) (e : ℤ)
    (he : IsOrdDet ((primeData L (ZMod p) eS eF κ τ gs).secondPencil K Y) e) :
    (h : ℤ) * monoWt a a' z κ m₀ ≤ e := by
  have : Finite K := Module.finite_of_finite (ZMod p)
  obtain ⟨ℓ, hℓ, -, h4⟩ := exists_fv_second (primeData L (ZMod p) eS eF κ τ gs) Y
  obtain ⟨hne, hord⟩ := h4 e he
  have hlow := coeff_det_primeGenVal_lt L κ eS eF τ gs hPB hC hℓ hh m₀ hm₀ hγ Y
  have hle : (ℓ : ℤ) * (h * monoWt a a' z κ m₀) ≤ ℓ * e := by
    rw [← hord, ← mul_assoc]
    by_contra hlt
    exact hne (HahnSeries.coeff_order_eq_zero.mp (hlow _ (not_le.1 hlt)))
  exact Int.le_of_mul_le_mul_left hle (by exact_mod_cast hℓ)

/-- **`H(1)` at size one has `orddet = δ`.** -/
theorem orddet_second_one :
    IsOrdDet ((primeData L (ZMod p) eS eF κ τ gs).secondPencil (ZMod p)
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) (ZMod p)))) (monoWt a a' z κ m₀) := by
  obtain ⟨ℓ, hℓ, hU, h4⟩ := exists_fv_second (primeData L (ZMod p) eS eF κ τ gs)
    (K := ZMod p) (fun _ => (1 : Matrix (Fin 1) (Fin 1) (ZMod p)))
  have hc := coeff_det_primeGenVal_one L κ eS eF τ gs hPB hC hℓ m₀ hm₀ hγ
  have hne : (flatMat (primeGenVal (primeData L (ZMod p) eS eF κ τ gs)
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) (ZMod p))) ℓ)).det ≠ 0 := fun h0 => hc (by
    rw [h0]; rfl)
  obtain ⟨d0, hd0⟩ := exists_isOrdDet (hU hne)
  obtain ⟨-, hord⟩ := h4 d0 hd0
  have hlow := coeff_det_primeGenVal_lt L κ eS eF τ gs hPB hC hℓ one_pos m₀ hm₀ hγ
    (K := ZMod p) (fun _ => (1 : Matrix (Fin 1) (Fin 1) (ZMod p)))
  have hup := HahnSeries.order_le_of_coeff_ne_zero hc
  have hge : (ℓ : ℤ) * 1 * monoWt a a' z κ m₀ ≤ ℓ * d0 := by
    rw [← hord]
    by_contra hlt
    exact hne (HahnSeries.coeff_order_eq_zero.mp (hlow _ (not_le.1 hlt)))
  rw [hord] at hup
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have : d0 = monoWt a a' z κ m₀ := by
    have h1 : (ℓ : ℤ) * d0 = ℓ * monoWt a a' z κ m₀ := by linarith
    exact Int.eq_of_mul_eq_mul_left hℓ'.ne' h1
  rwa [this] at hd0

omit hPB hC hm₀ hγ in
/-- `H(1)` at size one is `H`. -/
theorem secondPencil_one_eq {k : Type} [Field k] {r : ℕ} {F : Type} [Fintype F]
    (P : OptData k r s F) :
    (P.secondPencil k (fun _ => (1 : Matrix (Fin 1) (Fin 1) k))).submatrix
      (Equiv.prodUnique (Fin s) (Fin 1)).symm (Equiv.prodUnique (Fin s) (Fin 1)).symm =
      P.pencilSum := by
  refine Matrix.ext fun i j => ?_
  simp only [submatrix_apply, OptData.secondPencil, OptData.pencilSum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [show ((Equiv.prodUnique (Fin s) (Fin 1)).symm i).2 =
    ((Equiv.prodUnique (Fin s) (Fin 1)).symm j).2 from Subsingleton.elim _ _, one_apply_eq,
    map_one, mul_one]
  rfl

/-- **`H` is invertible with `orddet H = δ`.** -/
theorem orddet_pencilSum :
    IsOrdDet (primeData L (ZMod p) eS eF κ τ gs).pencilSum (monoWt a a' z κ m₀) := by
  rw [← secondPencil_one_eq]
  exact (orddet_second_one L κ τ eS eF gs hPB hC m₀ hm₀ hγ).submatrix _

/-- **A full substitution exists**: `Y_f = 1` at size one. -/
theorem hasFull_primeData : (primeData L (ZMod p) eS eF κ τ gs).HasFull :=
  ⟨1, ZMod p, inferInstance, inferInstance, inferInstance, fun _ => 1, one_pos,
    (orddet_second_one L κ τ eS eF gs hPB hC m₀ hm₀ hγ).isUnit⟩

/-- **The maximum of `vol R - vol V` is `δ`**: the min formula is attained at `Y_f = 1`. -/
theorem eq_of_minFormula {d : ℤ} (hd : (primeData L (ZMod p) eS eF κ τ gs).MinFormula d) :
    d = monoWt a a' z κ m₀ := by
  obtain ⟨hall, h, K, _, _, _, Y, hh, hY⟩ := hd
  have h1 := orddet_second_ge L κ τ eS eF gs hPB hC m₀ hm₀ hγ hh Y _ hY
  have h2 := hall 1 (ZMod p) (fun _ => 1) _ one_pos
    (orddet_second_one L κ τ eS eF gs hPB hC m₀ hm₀ hγ)
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have h3 : monoWt a a' z κ m₀ ≤ d := Int.le_of_mul_le_mul_left h1 hh'
  push_cast at h2
  linarith

end Counting
