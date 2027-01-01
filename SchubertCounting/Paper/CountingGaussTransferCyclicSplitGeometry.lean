module

public import SchubertCounting.Paper.CountingGaussTransferCyclicGeometry
public import SchubertCounting.Paper.CountingGaussTransferCyclicSolve

/-!
# The cyclic target and its split graph entries

The anchor solve over the cyclic algebra has the same split target as the
tensor graph. The flag span theorem therefore applies to the split block
values when the splitting valuation computes the least entry value.
-/

@[expose] public section

namespace Counting.Incidence

open SkewFields Matrix BruhatIntervals.TypeA Set
open scoped Kronecker

variable {K D F c : Type*} [Field K] [DivisionRing D] [Algebra K D] [FiniteDimensional K D]
variable [Field F] [Fintype c] [DecidableEq c]
variable {n : ℕ} {z : Equiv.Perm (Fin n)}

/-- The fully split incidence, with one block row per lower position. -/
def splitIncidenceMatrix (φ : D →+* Matrix c c F) (X Y : Matrix (Fin n) (Fin n) D) :
    Matrix (LowerPos n × (c × c)) (AllowedPos z × (c × c)) F :=
  fun p q => (φ (X p.1.row q.1.1.row) ⊗ₖ (φ (Y q.1.1.col p.1.col))ᵀ) p.2 q.2

/-- Splitting the cyclic target gives the corresponding tensor target. -/
theorem splitIncidenceMatrix_mulVec_pack (φ : D →+* Matrix c c F)
    (X Y : Matrix (Fin n) (Fin n) D) (s : AllowedPos z → D)
    (e : LowerPos n) (k : c × c) :
    (splitIncidenceMatrix φ X Y *ᵥ packSplitSource φ s) (e, k) =
      (φ ((X * supportedMatrix s * Y) e.row e.col))ᵀ.vec k := by
  have h := congrFun (split_sandwich_rowVec φ X Y s e) k
  simpa only [Matrix.mulVec, dotProduct, splitIncidenceMatrix, packSplitSource,
      Fintype.sum_prod_type,
    Finset.sum_apply] using h.symm

/-- An invertible split anchor gives the cyclic solve and the normalized tensor
graph applied to the anchor values. -/
theorem exists_supported_solve_split_target (φ : D →+* Matrix c c F) (hφ : Function.Injective φ)
    (X Y : Matrix (Fin n) (Fin n) D) (obs : AllowedPos z → LowerPos n)
    (U : (Matrix (AllowedPos z × (c × c)) (AllowedPos z × (c × c)) F)ˣ)
    (hU : (U : Matrix (AllowedPos z × (c × c)) (AllowedPos z × (c × c)) F) =
      splitAnchorMatrix φ X Y obs) (t : AllowedPos z → D) :
    ∃ s : AllowedPos z → D, supportedAnchorLinear (K := K) X Y obs s = t ∧
      ∀ (e : LowerPos n) (k : c × c),
      (φ ((X * supportedMatrix s * Y) e.row e.col))ᵀ.vec k =
        ((splitIncidenceMatrix φ X Y *
          (↑U⁻¹ : Matrix (AllowedPos z × (c × c)) (AllowedPos z × (c × c)) F)) *ᵥ
          packSplitSource φ t) (e, k) := by
  obtain ⟨s, hs⟩ := (supportedAnchorLinear_bijective_of_split (K := K) φ hφ X Y obs
    ⟨U, hU⟩).2 t
  refine ⟨s, hs, fun e k => ?_⟩
  have hp := splitAnchorMatrix_mulVec_pack (K := K) φ X Y obs s
  rw [← hU, hs] at hp
  have hpack := congrArg (fun x =>
    (↑U⁻¹ : Matrix (AllowedPos z × (c × c)) (AllowedPos z × (c × c)) F) *ᵥ x) hp
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec] at hpack
  rw [← splitIncidenceMatrix_mulVec_pack φ X Y s, ← mulVec_mulVec, ← hpack]

variable {u v w₀ : Equiv.Perm (Fin n)}
local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z₀" => Fin.revPerm * w₀

/-- The split cyclic target satisfies the flag span condition with respect to
the least-entry valuation on each block. -/
theorem span_of_split_cyclic_target (K₀ : Type*) [Field K₀] [Algebra K₀ D] [FiniteDimensional K₀ D]
    (hbal : (permutationCoxeterSystem n).length w₀ =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE z₀ a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z₀ a′)
    (φ : D →+* Matrix c c F) (hφ : Function.Injective φ)
    (ν : AddValuation D (WithTop ℝ)) (νF : AddValuation F (WithTop ℝ))
    (hν : ∀ d : D, ν d = Finset.univ.inf fun p : c × c => νF (φ d p.1 p.2))
    (x : Fin (paramCount a z₀) → D) (y : Fin (paramCount a′ z₀) → D)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (obs : AllowedPos z₀ → LowerPos n) (t : AllowedPos z₀ → D)
    (U : (Matrix (AllowedPos z₀ × (c × c)) (AllowedPos z₀ × (c × c)) F)ˣ)
    (hU : (U : Matrix (AllowedPos z₀ × (c × c)) (AllowedPos z₀ × (c × c)) F) =
      splitAnchorMatrix φ (shearX a z₀ (extendParams x)) (shearXInv a′ z₀ (extendParams y)) obs)
    (T : LowerPos n × (c × c) → F)
    (hT : T =
      ((splitIncidenceMatrix φ (shearX a z₀ (extendParams x)) (shearXInv a′ z₀ (extendParams y)) *
        (↑U⁻¹ : Matrix (AllowedPos z₀ × (c × c)) (AllowedPos z₀ × (c × c)) F)) *ᵥ
          packSplitSource φ t))
    (hTne : ∀ e : LowerPos n, ∃ k : c × c, T (e, k) ≠ 0)
    (ω : LowerPos n → ℝ)
    (hω : ω = fun e => (Finset.univ.inf (fun k : c × c => νF (T (e, k)))).untopD 0)
    (hm : IsStrictMongeValue ω) (hi : LinearIndependent ℚ ω) :
    let β : ChartAnchorVar u v w₀ → ℝ :=
      Sum.elim (fun i => val0 ν (x i)) (Sum.elim (fun i => val0 ν (y i)) (fun i => val0 ν (t i)))
    Submodule.span ℚ (range β) ≤ Submodule.span ℚ (range ω) := by
  let X := shearX a z₀ (extendParams x)
  let Y := shearXInv a′ z₀ (extendParams y)
  obtain ⟨s, hs, hsT⟩ := exists_supported_solve_split_target (K := K₀) φ hφ X Y obs U hU t
  let g := X * supportedMatrix s * Y
  have hsplit (e : LowerPos n) (k : c × c) : (φ (g e.row e.col))ᵀ.vec k = T (e, k) := by
    rw [hT]
    exact hsT e k
  have hgne (e : LowerPos n) : g e.row e.col ≠ 0 := by
    obtain ⟨k, hk⟩ := hTne e
    intro he
    have hzero := hsplit e k
    rw [he, map_zero, Matrix.transpose_zero, Matrix.vec_zero, Pi.zero_apply] at hzero
    exact hk hzero.symm
  have hvalues : (fun e : LowerPos n => val0 ν (g e.row e.col)) = ω := by
    rw [hω]
    funext e
    change (ν (g e.row e.col)).untopD 0 =
      (Finset.univ.inf fun k : c × c => νF (T (e, k))).untopD 0
    rw [hν]
    simp only [← hsplit]
    rfl
  have hobs (i : AllowedPos z₀) : g (obs i).row (obs i).col = t i := by
    change (X * supportedMatrix s * Y) (obs i).row (obs i).col = t i
    rw [← supportedAnchorLinear_apply (K := K₀), hs]
  rw [← hvalues]
  exact span_of_supported_anchor_values hbal ha ha' ν x y s t obs hx hy rfl hobs hgne
    (hvalues.symm ▸ hm) (hvalues.symm ▸ hi)

end Counting.Incidence
