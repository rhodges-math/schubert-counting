module

public import SchubertCounting.Paper.CountingPrimeInt
public import SchubertCounting.Paper.CountingCompletionStrictWeight

/-!
# Completeness of the test at one prime for the data over a prime field

At a consistent label the lattice optimizer gives `HV_* = R_*` and `δ_{p₀} = δ`, and `E_0` is
integral on all generators of `V_*`. Hence both tests on the least maximizing pair pass: `HV = R`
and the integrality of `E_0 V`.

For `primeData` over `𝔽_p` with the product bounds at the costs, `p ∤ γ` and `g_*` large
(`g_* ≥ 2s²M + sM`, `M` bounding the absolute costs of the anchor inputs and the entry
orders of `H`, `E_0`), every least maximizing pair `(V_*, R_*)` of the maximum `d` satisfies
`d = δ`, `H V_* = R_*` and `E_0` integral on `V_*`, given
the lattice optimizer (`LatticeOptimizer`). The integrality passes from the generators
`(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j` to their right `𝒪`-span (`Counting.isIntL_mulVec_rSpan`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

/-- Integrality of `A x` passes from a set to its right `𝒪`-span. -/
theorem isIntL_mulVec_rSpan {D : Type*} [DivisionRing D] {m n : Type*} [Fintype n]
    {A : Matrix m n (Laur D)} {S : Set (n → Laur D)} (hS : ∀ v ∈ S, ∀ i, IsIntL ((A *ᵥ v) i))
    {x : n → Laur D} (hx : x ∈ rSpan S) (i : m) : IsIntL ((A *ᵥ x) i) := by
  obtain ⟨l, hl, rfl⟩ := hx
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Matrix.mulVec_zero, Pi.zero_apply]
    exact isIntL_zero
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons, Matrix.mulVec_add, Pi.add_apply]
    refine isIntL_add ?_ (ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
    obtain ⟨hq1, hq2⟩ := hl q (by simp)
    have : (A *ᵥ fun j => q.1 j * q.2) i = (A *ᵥ q.1) i * q.2 := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    rw [this]
    exact isIntL_mul (hS _ hq1 i) hq2

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))
  (κ : Fin (numParams a a' z) → ℤ) (τ : LowerPos n → ℤ) {p : ℕ} [Fact p.Prime]
  {s m t : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m)
  (eO : LowerPos n ≃ Fin t) (gs : ℤ)
  (hPB : ProductBounds a a' z L κ τ p) (hC : CostComparisons a a' z L κ τ)
  (m₀ : Fin (numParams a a' z) →₀ ℕ) (hm₀ : IsLeastMono a a' z κ (anchorDetZ a a' z L) m₀)
  (hγ : ((anchorDetZ a a' z L).coeff m₀ : ZMod p) ≠ 0) {c₀ β : ℤ} (hc₀ : 0 ≤ c₀)
  (ha : ∀ i, -primeA κ i ≤ c₀) (hb : ∀ f, |primeIncCost a a' z κ f| ≤ β)
  (hβ : ∀ e, |primeObsExp a a' z L κ τ e| ≤ β) {M : ℤ}
  (hLM : (insertionWord a).length * c₀ + β ≤ M) (hκM : ∑ i, |κ i| ≤ M)
  (hgs : (s : ℤ) * ((2 * s + 1) * M) ≤ gs)

include hPB hC hm₀ hγ hc₀ ha hb hβ hLM hκM hgs in
/-- **`E_0` is integral on the generators** `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j` with
`|w| < s`, for `primeData`. -/
theorem obs_gen_int_primeData
    {Hi : Matrix (Fin s) (Fin s) (Laur (SkewD (ZMod p) (paramCount a z)))}
    (hH : (primeData L (ZMod p) eS eF κ τ gs).pencilSum * Hi = 1)
    (hH' : Hi * (primeData L (ZMod p) eS eF κ τ gs).pencilSum = 1)
    (w : List (Fin m)) (hw : w.length < s) (j : Fin s) (i : Fin t) :
    IsIntL (((primeData L (ZMod p) eS eF κ τ gs).obsMat (primeObs (ZMod p) eS eO)
      (fun i => primeObsExp a a' z L κ τ (eO.symm i)) *ᵥ
      (primeData L (ZMod p) eS eF κ τ gs).anchorGen Hi w j) i) := by
  rcases hj : eS.symm j with x | x
  · have hj' : j = eS (.inl x) := by rw [← hj, Equiv.apply_symm_apply]
    subst hj'
    exact obs_anchorGen_int L κ eS eF eO τ gs hPB hC m₀ hm₀ hγ hH hH' w x i
  · have hM0 : 0 ≤ M := (Finset.sum_nonneg fun i _ => abs_nonneg (κ i)).trans hκM
    have hA : ∀ f, IntAt M ((primeData L (ZMod p) eS eF κ τ gs).rawMat (ZMod p) f) := fun f =>
      (intAt_rawMat_primeData L κ eS eF τ gs (k := ZMod p) hc₀ ha hb f).mono hLM
    have hE := (intAt_obsMat_primeData L κ eS eF eO τ gs (k := ZMod p) hc₀ ha hβ).mono hLM
    have hHM : IntAt M (primeData L (ZMod p) eS eF κ τ gs).pencilSum := fun i' j' => by
      rw [OptData.pencilSum, Matrix.sum_apply, Finset.mul_sum]
      exact isIntL_sum _ fun f _ => hA f i' j'
    have hδ := orddet_pencilSum L κ τ eS eF gs hPB hC m₀ hm₀ hγ
    have hδle := monoWt_le_sq L κ eS hm₀.1 hκM
    have hHi := (intAt_inv_of_ordDet hHM hδ hH').mono (c' := s * M + s * M) (by
      rw [sub_mul, one_mul]; linarith)
    have hg : (primeData L (ZMod p) eS eF κ τ gs).g j = gs := by
      show primeSigma a a' z L τ gs (eS.symm j) = gs
      rw [hj]; rfl
    have hw' : (w.length : ℤ) + 1 ≤ s := by exact_mod_cast hw
    have hBM : 0 ≤ s * M + s * M + M := by positivity
    refine obs_anchorGen_int_high _ _ _ hE hA hHi w j ?_ i
    rw [hg]
    have h1 : (w.length : ℤ) * (s * M + s * M + M) ≤ (s - 1) * (s * M + s * M + M) :=
      mul_le_mul_of_nonneg_right (by linarith) hBM
    have h2 : M + (s * M + s * M + (s - 1) * (s * M + s * M + M)) = (s : ℤ) * ((2 * s + 1) * M) :=
      by ring
    linarith

end Counting
