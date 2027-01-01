module

public import SchubertCounting.Paper.CountingVectorsCosts
public import SchubertCounting.Paper.CountingVectorsRepsLabel

/-!
# The optimization problem

For a proposed cost column `a ∈ ℝ^{ℓ(w)}` and `z ∈ ℤ^{ℓ(w)}`:
* `vecLin n d a`: the linear function `(k, χ) ↦ k a - χ Ω` on `ℝ^{ℓ(w)} × ℝ^N`;
* `vecObj z a`: the objective `k a - χ Ω - z a/(ℓ(w) + 1)`;
* `IsVecMin a a' z z a u`: `u` is the minimum of the objective over `𝓟`;
  over `𝓟` it is the minimum over the generating points (`isVecMin_of_points`), so it exists;
* `simplexPoint hL o`: the generating points of the vertices, of the row sets `J` and
  `I_e = J − j(e) + e` (`simplexPoint_mem`, `simplexPoint_fst`, `simplexPoint_some_fst`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ}

/-- The linear function `(k, χ) ↦ k a - χ Ω`. -/
noncomputable def vecLin (n d : ℕ) (A : Fin d → ℝ) :
    ((Fin d → ℝ) × (LowerPos n → ℝ)) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x.1 i * A i - ∑ e, x.2 e * (commonCost n e : ℝ)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The objective**: `k a - χ Ω - z a/(ℓ(w) + 1)`. -/
noncomputable def vecObj {d : ℕ} (v : Fin d → ℤ) (A : Fin d → ℝ)
    (x : (Fin d → ℝ) × (LowerPos n → ℝ)) : ℝ :=
  vecLin n d A x - ∑ i, (v i : ℝ) * A i / (d + 1)

/-- The objective changes with `a` only through `k − z/(ℓ(w) + 1)`. -/
theorem vecObj_sub {d : ℕ} (v : Fin d → ℤ) (A B : Fin d → ℝ)
    (x : (Fin d → ℝ) × (LowerPos n → ℝ)) :
    vecObj v A x - vecObj v B x =
      ∑ i, x.1 i * (A i - B i) - ∑ i, (v i : ℝ) * (A i - B i) / (d + 1) := by
  simp only [vecObj, vecLin, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, sub_div,
    Finset.sum_sub_distrib]
  ring

variable (a a' z : Equiv.Perm (Fin n))

/-- **`u` is the minimum of the objective over `𝓟`** at the cost column `a`. -/
def IsVecMin (v : Fin (numParams a a' z) → ℤ) (A : Fin (numParams a a' z) → ℝ) (u : ℝ) : Prop :=
  IsLeast (vecObj v A '' minorHull a a' z) u

variable {a a' z}

/-- The minimum over `𝓟` is the minimum over the generating points. -/
theorem isVecMin_of_points {v : Fin (numParams a a' z) → ℤ} {A : Fin (numParams a a' z) → ℝ}
    {u : ℝ} {p₀ : (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)} (hp₀ : p₀ ∈ minorPoints a a' z)
    (hu : vecObj v A (toReal p₀) = u)
    (h : ∀ p ∈ minorPoints a a' z, u ≤ vecObj v A (toReal p)) : IsVecMin a a' z v A u := by
  refine ⟨⟨toReal p₀, subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩, hu⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [minorHull, ← Finset.coe_image] at hx
  have := (le_of_mem_convexHull (V := ℝ) (fun c w hc hw => smul_pos hc hw) (vecLin n _ A)
    ((minorPoints a a' z).image toReal)
    (m := u + ∑ i, (v i : ℝ) * A i / (numParams a a' z + 1)) (fun s hs => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      have := h p hp
      simp only [vecObj] at this
      linarith) hx).1
  simp only [vecObj]
  linarith

/-- A minimum over `𝓟` is at most the objective at every generating point. -/
theorem IsVecMin.le {v : Fin (numParams a a' z) → ℤ} {A : Fin (numParams a a' z) → ℝ} {u : ℝ}
    (h : IsVecMin a a' z v A u) {p : (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)}
    (hp : p ∈ minorPoints a a' z) : u ≤ vecObj v A (toReal p) :=
  h.2 ⟨toReal p, subset_convexHull ℝ _ ⟨p, hp, rfl⟩, rfl⟩

variable {L : Label n (numParams a a' z)}

/-- `k a - χ Ω` at `a = W*` is `k W* - χ Ω`. -/
theorem vecLin_common (p : (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)) :
    vecLin n _ (fun i => (commonValues L i : ℝ)) (toReal p) = (commonVal L p : ℝ) := by
  simp [vecLin, commonVal, toReal]

variable (hL : L.IsLabel z)

/-- **The generating points of the vertices**: `(k_0, 1_J)` and
`(k_0 + α_e, 1_{I_e})`. -/
noncomputable def simplexPoint :
    Option (Fin (numParams a a' z)) → (Fin (numParams a a' z) → ℤ) × (LowerPos n → ℤ)
  | none => (baseExp a a' z stdWeight L, indicator (Finset.univ.image (anchorRows z L)))
  | some i => transPoint a a' z stdWeight L (replaceSet z L (L.nonAnchorAt hL.card_nonAnchor i))

/-- The exponent parts of the points are the vertices. -/
theorem simplexPoint_fst (o : Option (Fin (numParams a a' z))) (j : Fin (numParams a a' z)) :
    ((simplexPoint hL o).1 j : ℚ) =
      simplexVertex L.exponentMatrix (baseExp a a' z stdWeight L) o j := by
  cases o with
  | none => rfl
  | some i => rw [simplexVertex_some hL i]; rfl

/-- The exponent of the replacement point is `k_0 + 𝓔_i`. -/
theorem simplexPoint_some_fst (i j : Fin (numParams a a' z)) :
    (simplexPoint hL (some i)).1 j = (simplexPoint hL none).1 j + L.exponentMatrix i j := by
  simp only [simplexPoint]
  rw [transPoint_replaceSet hL (L.anchor_nonAnchorAt_ne _ i), Label.exponentMatrix_apply hL]
  rfl

variable (hA : IsConsistent a a' z stdWeight L)
include hA

/-- The vertex points are generating points with the least value of `kW − χω`. -/
theorem simplexPoint_mem (o : Option (Fin (numParams a a' z))) :
    simplexPoint hL o ∈ minorPoints a a' z ∧
      pointVal (L.values stdWeight) stdWeight (simplexPoint hL o) =
        pointVal (L.values stdWeight) stdWeight (simplexPoint hL none) := by
  have hω := linearIndependent_stdWeight (n := n)
  cases o with
  | none =>
    have := transPoint_mem hL hA hω (isTransversal_anchors hL)
    rw [transPoint_anchors hL] at this
    exact ⟨this.1, rfl⟩
  | some i => exact transPoint_mem hL hA hω (isTransversal_replaceSet hL _)

end Counting
