module

public import SchubertCounting.SkewFields.CanonicalTest
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Completeness of the test for full canonical representations

`SkewFields.canonTest_complete`: the full canonical representation of a function `f` that
vanishes on words containing a letter followed by its inverse passes the test
`SkewFields.canonTest`, when the order is well founded on the prefixes with nonzero derivative
(as for series with well-ordered support). The suffix span is full because the unit rows at
the `pᵢ` identify rows with the independent derivatives; `M_ℓ M_{ℓ⁻¹} = 0` because
`α M_p M_ℓ M_{ℓ⁻¹} M_s β = 0` for every prefix and suffix, and the unit rows at the `pᵢ` and the
full suffix span force the product itself to be zero (the converse of soundness).
-/

@[expose] public section

namespace SkewFields

open Submodule Matrix Echelon

variable {A K : Type*} [Field K] {n : ℕ}

/-- A row orthogonal to all columns `M_s β` vanishes when these span the full space. -/
theorem eq_zero_of_suffix_top {M : A → Matrix (Fin n) (Fin n) K} {β : Fin n → K}
    (htop : suffixSpace M β = ⊤) {y : Fin n → K}
    (hy : ∀ s : List A, y ⬝ᵥ ((s.map M).prod *ᵥ β) = 0) : y = 0 := by
  classical
  funext i
  have := dotProduct_eq_zero_of_suffix hy (v := Pi.single i 1) (htop ▸ mem_top)
  simpa using this

variable {f : List A → K} {r : List A → List A → Prop} {p : Fin n → List A} {α : Fin n → K}
  {M : A → Matrix (Fin n) (Fin n) K} {β : Fin n → K}

/-- In a full canonical representation the unit rows sit at the canonical words. -/
theorem IsFullCanon.unit_rows [IsStrictTotalOrder (List A) r]
    (h : IsFullCanon f r p α M β) (i : Fin n) :
    α ᵥ* ((p i).map M).prod = Pi.single i 1 := by
  refine h.coord_unique fun s => ?_
  rw [← h.deriv_eq]
  simp [Pi.single_apply]

/-- In a full canonical representation the columns `M_s β` span the full space. -/
theorem IsFullCanon.suffixSpace_eq_top [IsStrictTotalOrder (List A) r]
    (h : IsFullCanon f r p α M β) : suffixSpace M β = ⊤ := by
  have hcol : ∀ i s, ((s.map M).prod *ᵥ β) i = f (p i ++ s) := by
    intro i s
    rw [h.eval, eval_append, h.unit_rows, single_dotProduct, one_mul]
  by_contra hne
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let y : Fin n → K := fun i => φ fun j => if i = j then 1 else 0
  have hy : y = 0 := by
    refine Fintype.linearIndependent_iff.1 h.linearIndependent y ?_ |> funext
    funext s
    have h0 : φ ((s.map M).prod *ᵥ β) = 0 := hker (subset_span ⟨s, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simp only [hcol, smul_eq_mul] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  apply hφ
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : y i = 0 := by rw [hy]; rfl
  simp only [y] at this
  rw [this, smul_zero]

variable [DecidableEq K] [DecidableEq A]

/-- Completeness of the test: the full canonical representation of a function
vanishing on unreduced words passes the test, under well-foundedness of the order on the
prefixes with nonzero derivative. -/
theorem canonTest_complete {letters : List A} {inv : A → A} [DecidableRel r]
    [IsStrictTotalOrder (List A) r] (hl : ∀ ℓ, ℓ ∈ letters)
    (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w)) (h : IsFullCanon f r p α M β)
    (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ r p q)
    (hred : ∀ u ℓ v, f (u ++ ℓ :: inv ℓ :: v) = 0) :
    canonTest letters inv r p α M β = true := by
  have htop := h.suffixSpace_eq_top
  have hmem : ∀ i, p i ∈ canonSet f r := fun i => h.range ▸ ⟨i, rfl⟩
  have hfin : (canonSet f r).Finite := h.range ▸ Set.finite_range p
  have hcard : (canonSet f r).ncard = n := by
    rw [← h.range, Set.ncard_range_of_injective h.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  refine canonTest_eq_true.2 ⟨h.lt, ?_, ?_, h.unit_rows, fun i hi => h.start_ne_zero hwf hi,
    ?_, ?_, ?_⟩
  · intro i hi
    have := hmem i
    rw [← List.dropLast_append_getLast hi] at this
    have := mem_canonSet_of_append hR this
    rw [← h.range] at this
    exact this
  · intro i
    have := length_lt_ncard_canonSet hR hfin (hmem i)
    rwa [hcard] at this
  · intro ℓ _ x
    by_cases hz : M ℓ x.1 x.2 = 0
    · exact Or.inl hz
    · exact Or.inr (h.trans_ne_zero hwf hz)
  · intro i
    rw [reduce_eq_zero_iff (isEch_suffixEch letters M β), spanE_suffixEch hl, htop]
    exact mem_top
  · intro ℓ _ i j
    set N := M ℓ * M (inv ℓ)
    have hrow : Pi.single i 1 ᵥ* N = 0 := by
      refine eq_zero_of_suffix_top htop fun s => ?_
      calc (Pi.single i 1 ᵥ* N) ⬝ᵥ ((s.map M).prod *ᵥ β)
          = Pi.single i 1 ⬝ᵥ (N *ᵥ ((s.map M).prod *ᵥ β)) := (dotProduct_mulVec _ _ _).symm
        _ = (α ᵥ* ((p i).map M).prod) ⬝ᵥ (((ℓ :: inv ℓ :: s).map M).prod *ᵥ β) := by
          rw [h.unit_rows, mulVec_mulVec]; simp [N, mul_assoc]
        _ = f (p i ++ ℓ :: inv ℓ :: s) := by rw [h.eval, eval_append]
        _ = 0 := hred _ _ _
    have := congrFun hrow j
    simpa [single_one_vecMul] using this

end SkewFields
