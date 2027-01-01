module

public import SchubertCounting.Paper.CountingVectorsSimplex
public import SchubertCounting.Paper.CountingVectorsReps
public import SchubertCounting.Paper.CountingFormulaDimension
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# The representatives of a consistent label

For a consistent label `L` with exponent matrix `𝓔` and least exponent `k_0` of `Δ_J`:
* `labelReps a a' z ω L`: the set `𝒵_L` of representatives;
* `simplexVertex 𝓔 k_0`: the vertices `k_0`, `k_0 + α_e` (`e ∉ J`) of the simplex;
  they are affinely independent since `𝓔` is nonsingular, and
  they are the exponent parts of the transversal points of `J` and of the single replacements
  (`simplexVertex_some`);
* **Representatives** (`labelReps_interior`, `labelReps_bound`):
  `|𝒵_L| = |det 𝓔|`; `z/(ℓ(w) + 1)` lies in the interior of the simplex, i.e. has positive
  barycentric coordinates; every entry of `z` lies between `0` and `(ℓ(w) + 1)(N − ℓ(w))`
  (for a balanced triple, with `m = N − ℓ(w)` by (2.10)).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA

variable {n b : ℕ}

/-- **The vertices**: `k_0` and `k_0 + 𝓔_i`. -/
def simplexVertex {d : ℕ} (E : Matrix (Fin d) (Fin d) ℤ) (k₀ : Fin d → ℤ) :
    Option (Fin d) → Fin d → ℚ
  | none => castVec k₀
  | some i => castVec k₀ + fun j => (E i j : ℚ)

variable {a a' z : Equiv.Perm (Fin n)}

variable (a a' z ω) in
/-- **The set `𝒵_L` of representatives** for a label: `z = (ℓ(w) + 1) k_0 + θ 𝓔`,
`θ ∈ (0, 1]^{ℓ(w)}`.
-/
noncomputable def labelReps (ω : LowerPos n → Fin b → ℚ) (L : Label n (numParams a a' z)) :
    Set (Fin (numParams a a' z) → ℤ) :=
  repSet L.exponentMatrix (baseExp a a' z ω L)

variable {ω : LowerPos n → Fin b → ℚ} {L : Label n (numParams a a' z)} (hL : L.IsLabel z)
include hL

/-- The vertex `k_0 + 𝓔_i` is the exponent part of the transversal point of the single
replacement at the `i`th nonanchor `e`: `(k_0 + α_e, 1_{I_e})`. -/
theorem simplexVertex_some (i : Fin (numParams a a' z)) :
    simplexVertex L.exponentMatrix (baseExp a a' z ω L) (some i) =
      castVec (transPoint a a' z ω L
        (replaceSet z L (L.nonAnchorAt hL.card_nonAnchor i))).1 := by
  rw [transPoint_replaceSet hL (L.anchor_nonAnchorAt_ne _ i)]
  funext j
  simp [simplexVertex, castVec, Label.exponentMatrix_apply hL]

omit hL in
/-- **Interior**: `z/(ℓ(w) + 1)` has positive barycentric coordinates with respect to the
vertices. -/
theorem labelReps_interior {v : Fin (numParams a a' z) → ℤ} (hv : v ∈ labelReps a a' z ω L) :
    ∃ w : Option (Fin (numParams a a' z)) → ℚ, (∀ o, 0 < w o) ∧ ∑ o, w o = 1 ∧
      ∀ j, (v j : ℚ) / (numParams a a' z + 1) =
        ∑ o, w o * simplexVertex L.exponentMatrix (baseExp a a' z ω L) o j := by
  obtain ⟨θ, hθ, hw, he⟩ := repSet_weights _ hv
  have hd : (0 : ℚ) < numParams a a' z + 1 := by positivity
  refine ⟨fun o => Option.elim o (1 - (∑ i, θ i) / (numParams a a' z + 1))
    (fun i => θ i / (numParams a a' z + 1)), fun o => ?_, ?_, fun j => ?_⟩
  · cases o with
    | none => exact lt_of_lt_of_le (by positivity) hw
    | some i => exact div_pos (hθ i).1 hd
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    have : ∑ i, θ i / ((numParams a a' z : ℚ) + 1) =
        (∑ i, θ i) * ((numParams a a' z : ℚ) + 1)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => div_eq_mul_inv _ _
    rw [this, div_eq_mul_inv]
    ring
  · rw [he j, Fintype.sum_option]
    simp [simplexVertex, castVec]

variable (hA : IsConsistent a a' z ω L) (hω : LinearIndependent ℚ ω)
include hA hω

/-- **Entry bound**: every entry of `z ∈ 𝒵_L` lies in `[0, (ℓ(w) + 1) m]`. -/
theorem labelReps_bound {v : Fin (numParams a a' z) → ℤ} (hv : v ∈ labelReps a a' z ω L)
    (j : Fin (numParams a a' z)) :
    0 ≤ v j ∧ v j ≤ ((numParams a a' z : ℤ) + 1) * Fintype.card (AllowedPos z) := by
  refine repSet_bound _ (fun j => ?_) (fun i j => ?_) hv j
  · have h := (transPoint_mem hL hA hω (isTransversal_anchors hL)).1
    rw [transPoint_anchors hL] at h
    exact minorPoints_bound a a' z h j
  · have he := L.anchor_nonAnchorAt_ne hL.card_nonAnchor i
    have h := (transPoint_mem hL hA hω (isTransversal_replaceSet hL
      (L.nonAnchorAt hL.card_nonAnchor i))).1
    rw [transPoint_replaceSet hL he] at h
    have hb := minorPoints_bound a a' z h j
    simp only [Pi.add_apply] at hb
    rwa [Label.exponentMatrix_apply hL]

end Counting
