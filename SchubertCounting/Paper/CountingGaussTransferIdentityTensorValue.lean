module

public import SchubertCounting.Paper.CountingGaussTransferAnchorRowMin
public import SchubertCounting.Paper.CountingGaussTransferBlockLimit

/-! The identity tensor graph has the scalar graph minimum in each split entry. -/

@[expose] public section

namespace Counting.GaussSeries

open Matrix MvPolynomial
open scoped Kronecker

variable {F σ τ a j r : Type*} [Field F] [Fintype σ] [Fintype τ] [Fintype a] [Fintype j]
    [DecidableEq j]
local notation "PF" s => (MvPolynomial s F)
local notation "RF" s => (FractionRing (MvPolynomial s F))

/-- Anchor monomials times independent coordinate blocks. -/
noncomputable def splitAnchorVector (e : (RF σ) →+* (RF τ))
    (t : a → RF σ) (Q : Matrix j j (RF σ)) (X : a × j → RF τ) (q : a × j) : RF τ :=
  e (t q.1) * ∑ l, e (Q q.2 l) * X (q.1, l)

/-- The identity tensor graph gives the scalar graph minimum in each split coordinate. -/
theorem value_identityTensor_mulVec (ν₀ : AddValuation F (WithTop ℝ))
    (w : (τ →₀ ℕ) →+ ℝ) (f : σ → τ) (g : a × j → τ)
    (hfg : Function.Injective (Sum.elim f g)) (hf : Function.Injective f)
    (G : Matrix r a (RF σ)) (t : a → RF σ) (Q : (Matrix j j (RF σ))ˣ)
    (β : a → ℝ)
    (ht : ∀ p, weightedGaussFrac ν₀ w (renameFraction f hf (t p)) = ↑(β p))
    (hQ : ∀ i k, 0 ≤ weightedGaussFrac ν₀ w (renameFraction f hf ((Q : Matrix j j (RF σ)) i k)))
    (hQi : ∀ i k, 0 ≤ weightedGaussFrac ν₀ w (renameFraction f hf ((↑Q⁻¹ : Matrix j j (RF σ)) i k)))
    (hX : ∀ p, weightedGaussFrac ν₀ w (algebraMap (PF τ) (RF τ) (X (g p))) = 0)
    (p : r) (i : j) :
    let ν := weightedGaussFrac ν₀ w
    let e := renameFraction (F := F) f hf
    let X₀ (q : a × j) := algebraMap (PF τ) (RF τ) (X (g q))
    ν (((G.map e ⊗ₖ (1 : Matrix j j (RF τ))) *ᵥ
        splitAnchorVector e t (Q : Matrix j j (RF σ)) X₀) (p, i)) =
      Finset.univ.inf fun a => ν (e (G p a)) + (↑(β a) : WithTop ℝ) := by
  let ν := weightedGaussFrac ν₀ w
  let e : (RF σ) →+* (RF τ) := renameFraction f hf
  let X₀ (q : a × j) := algebraMap (PF τ) (RF τ) (X (g q))
  let G₀ (l : a) (k : j) := if i = k then G p l else 0
  have hG₀ (l : a) (k : j) : (G₀ l ᵥ* (Q : Matrix j j (RF σ))) k =
      G p l * (Q : Matrix j j (RF σ)) i k := by
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single i]
    · simp [G₀]
    · intro q _ hq
      simp [G₀, Ne.symm hq]
    · simp
  have hT : ((G.map e ⊗ₖ (1 : Matrix j j (RF τ))) *ᵥ
      splitAnchorVector e t (Q : Matrix j j (RF σ)) X₀) (p, i) =
      ∑ q : a × j, e (t q.1 * (G₀ q.1 ᵥ* (Q : Matrix j j (RF σ))) q.2) * X₀ q := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply, ite_true,
        mul_one, splitAnchorVector, hG₀, map_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    · intro k _ hki
      simp [Matrix.kroneckerMap_apply, Ne.symm hki]
    · simp
  change ν (((G.map e ⊗ₖ (1 : Matrix j j (RF τ))) *ᵥ
    splitAnchorVector e t (Q : Matrix j j (RF σ)) X₀) (p, i)) = _
  rw [hT]
  have he := value_anchored_transformed_row_eq_inf ν₀ w f g hfg hf G₀ t Q β ht hQ hQi hX
  change ν (∑ q, e (t q.1 * (G₀ q.1 ᵥ* (Q : Matrix j j (RF σ))) q.2) * X₀ q) =
      Finset.univ.inf (fun q : a × j => ν (e (G₀ q.1 q.2)) + ↑(β q.1)) at he
  rw [he]
  apply le_antisymm <;> rw [Finset.le_inf_iff] <;> intro l _
  · exact (Finset.inf_le (Finset.mem_univ (l, i))).trans (by simp [G₀, ν, e])
  · rcases l with ⟨l, k⟩
    by_cases hk : i = k
    · exact (Finset.inf_le (Finset.mem_univ l)).trans (by simp [G₀, hk, ν, e])
    · simp [G₀, hk]

end Counting.GaussSeries
