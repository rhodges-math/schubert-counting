module

public import SchubertCounting.Paper.CountingOpTransferSpecial
public import SchubertCounting.Paper.CountingSpecLinear
public import SchubertCounting.Paper.CountingSpecAnchorGauss

/-! # The anchor blocks over `K(H)(q, T)` and (5.40)

`K_gen = K(H)`, and the anchor blocks `T_a` are generic matrices over `K(H)(q)`; their entries are
indexed by `(a, k)`, `k : Fin (h²)` (`blockEquiv`). For `τ ≥ 0`, `ν_τ` on `K(H)(q, T)` is the
Gauss valuation over `(K(H), τ ord₀)` with `ν_τ(q) = Val_{ω^δ}(L)` and `ν_τ((T_a)_{bc}) = ω_a^δ`
(`pathVal`); it restricts to the valuation `ν_τ` of Lemma 5.15 on `K(H)(q)`.

* `pathMat`: `P P_𝒜⁻¹` over `K(H)(q)`, as in (5.16).
* `pathVec`: the entries `(G_p)_{ij} = ∑_{a,(b,c)} [(P P_𝒜⁻¹)_{p,a}]_{ij,bc} (T_a)_{bc}` of (5.35).
* `matrix_valuation_path`: **(5.40)**, `min_{i,j} ν_τ((G_p)_{ij}) = d_p(τ)`.
* `pathPsi`: `Ψ^(h)_𝒜(q, Id + H, (Id + H)ᵀ, T)` over `K(H)(q, T)`; `pathPsi_apply`: its entries
  are the `pathVec`.
-/

@[expose] public section

namespace Counting.OpTransfer

open MvPolynomial Matrix Spec Finset GaussSeries
open scoped Kronecker

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (h : ℕ) (K : Type*) [Field K]

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ
local notation "KH" => FractionRing (HRing u v w h K)

/-- The entries of the anchor blocks `T_a`, numbered by `Fin (h²)`. -/
abbrev AVar := AllowedPos ζ × Fin (h * h)

/-- The field `K(H)(q, T)`. -/
abbrev pathField := FractionRing (MvPolynomial (Fin (numParams α α′ ζ) ⊕ AVar w h)
  (FractionRing (HRing u v w h K)))

/-- `𝕀[q] → K(H)(q)`. -/
abbrev genFracH : opRing u v w h K →+* FractionRing (MvPolynomial (Fin d) KH) :=
  genFrac KH (Fin d)

/-- `P P_𝒜⁻¹` over `K(H)(q)`. -/
def pathMat (L : Label n d) :
    Matrix (LowerPos n × Fin (h * h)) (AllowedPos ζ × Fin (h * h))
      (FractionRing (MvPolynomial (Fin d) KH)) :=
  (opP u v w h K).map (genFracH u v w h K) *
    (blockRows ((opP u v w h K).map (genFracH u v w h K)) (anchorRows ζ L))⁻¹

/-- The entries `(G_p)_k = ∑_{a, k'} [(P P_𝒜⁻¹)_{p,a}]_{k,k'} (T_a)_{k'}` in `K(H)(q, T)`. -/
def pathVec (L : Label n d) (p : LowerPos n) (k : Fin (h * h)) : pathField u v w h K :=
  ∑ x : AVar w h, inlFrac KH (Fin d) (AVar w h) (pathMat u v w h K L (p, k) x) *
    anchorVar (K := KH) (σ := Fin d) x

variable {b : ℕ}

/-- The valuation `ν_τ` on `K(H)(q, T)`. -/
def pathVal (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (δ τ : ℝ) :
    AddValuation (pathField u v w h K) (WithTop ℝ) :=
  Counting.weightedGaussFrac (scaledValuation (ordZero K (HVar u v w h)) τ)
    (gaussCosts (Sum.elim (realPriority δ b ∘ L.values ω)
      fun x : AVar w h => realPriority δ b (ω (anchorRows ζ L x.1))))

private theorem inf_inf_add {s t j : Type*} [Fintype s] [Fintype t] [Fintype j]
    [Nonempty s] [Nonempty j] (V : s → t → j → WithTop ℝ) (β : t → ℝ) :
    (univ.inf fun i => univ.inf fun q : t × j => V i q.1 q.2 + ↑(β q.1)) =
      univ.inf fun q : t => (univ.inf fun p : s × j => V p.1 q p.2) + ↑(β q) := by
  apply le_antisymm
  · refine Finset.le_inf fun q _ => ?_
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf (univ : Finset (s × j)) univ_nonempty
      (fun p => V p.1 q p.2)
    rw [hp]
    exact (Finset.inf_le (f := fun i : s => univ.inf fun q : t × j => V i q.1 q.2 + ↑(β q.1))
      (mem_univ p.1)).trans (Finset.inf_le (f := fun q : t × j => V p.1 q.1 q.2 + ↑(β q.1))
        (mem_univ (q, p.2)))
  · refine Finset.le_inf fun i _ => Finset.le_inf fun q _ => ?_
    refine (Finset.inf_le (f := fun q : t => (univ.inf fun p : s × j => V p.1 q p.2) + ↑(β q))
      (mem_univ q.1)).trans (add_le_add ?_ le_rfl)
    exact Finset.inf_le (f := fun p : s × j => V p.1 q.1 p.2) (mem_univ (i, q.2))

/-- **(5.40).** `min_{i,j} ν_τ((G_p)_{ij}) = d_p(τ)`. -/
theorem matrix_valuation_path (hh : 0 < h) (L : Label n d) (ω : LowerPos n → Fin b → ℚ)
    (δ τ : ℝ) (p : LowerPos n) :
    (univ.inf fun k : Fin (h * h) =>
      pathVal u v w h K L ω δ τ (pathVec u v w h K L p k)) =
      anchorSpecMin KH (ordZero K (HVar u v w h)) (realPriority δ b ∘ L.values ω)
        (opP u v w h K) (anchorRows ζ L) (fun a => realPriority δ b (ω (anchorRows ζ L a)))
        τ p := by
  have : Nonempty (Fin (h * h)) := ⟨⟨0, Nat.mul_pos hh hh⟩⟩
  have hlin (k : Fin (h * h)) := weightedGaussFrac_linear
    (scaledValuation (ordZero K (HVar u v w h)) τ) (realPriority δ b ∘ L.values ω)
    (fun x : AVar w h => realPriority δ b (ω (anchorRows ζ L x.1)))
    (fun x => pathMat u v w h K L (p, k) x)
  simp only [pathVal, pathVec, hlin]
  exact inf_inf_add (fun k a k' => specGauss (ordZero K (HVar u v w h))
    (realPriority δ b ∘ L.values ω) τ (pathMat u v w h K L (p, k) (a, k')))
    (fun a => realPriority δ b (ω (anchorRows ζ L a)))

/-- `𝕀[q] → K(H)(q, T)`. -/
abbrev pathHom : opRing u v w h K →+* pathField u v w h K :=
  (inlFrac KH (Fin d) (AVar w h)).comp (genFracH u v w h K)

/-- The anchor block `T_a` over `K(H)(q, T)`. -/
def pathT (a : AllowedPos ζ) : Matrix (Fin h) (Fin h) (pathField u v w h K) :=
  fun b c => anchorVar (K := KH) (σ := Fin d) (a, (blockEquiv h).symm (b, c))

/-- `Ψ^(h)_𝒜(q, Id + H, (Id + H)ᵀ, T)` over `K(H)(q, T)`. -/
def pathPsi (L : Label n d) : LowerPos n → Matrix (Fin h) (Fin h) (pathField u v w h K) :=
  opPsi α α′ ζ L (pathHom u v w h K ∘ fun i => X i)
    (fun i => (opXH u v w h K i).map (pathHom u v w h K))
    (fun j => (opYH u v w h K j).map (pathHom u v w h K)) (pathT u v w h K)

/-- The entries of `pathPsi` are the `pathVec`. -/
theorem pathPsi_apply (L : Label n d) (p : LowerPos n) (i j : Fin h) :
    pathPsi u v w h K L p i j = pathVec u v w h K L p ((blockEquiv h).symm (i, j)) := by
  let e : AllowedPos ζ × Fin (h * h) ≃ AllowedPos ζ × (Fin h × Fin h) :=
    Equiv.prodCongr (Equiv.refl _) (blockEquiv h)
  have hM : opIncidence α α′ ζ (pathHom u v w h K ∘ fun i => X i)
      (fun i => (opXH u v w h K i).map (pathHom u v w h K))
      (fun j => (opYH u v w h K j).map (pathHom u v w h K)) =
        (opIncH u v w h K).map (pathHom u v w h K) := by
    rw [opIncH, opIncidence_map]
  have hA : opAnchor α α′ ζ L (pathHom u v w h K ∘ fun i => X i)
      (fun i => (opXH u v w h K i).map (pathHom u v w h K))
      (fun j => (opYH u v w h K j).map (pathHom u v w h K)) =
        ((opIncH u v w h K).submatrix (fun x => (anchorRows ζ L x.1, x.2)) id).map
          (pathHom u v w h K) := by
    rw [opAnchor, hM]
    rfl
  have hC (x : LowerPos n × Fin (h * h)) (y : AVar w h) :
      inlFrac KH (Fin d) (AVar w h) (pathMat u v w h K L x y) =
        (opIncidence α α′ ζ (pathHom u v w h K ∘ fun i => X i)
          (fun i => (opXH u v w h K i).map (pathHom u v w h K))
          (fun j => (opYH u v w h K j).map (pathHom u v w h K)) *
        (opAnchor α α′ ζ L (pathHom u v w h K ∘ fun i => X i)
          (fun i => (opXH u v w h K i).map (pathHom u v w h K))
          (fun j => (opYH u v w h K j).map (pathHom u v w h K)))⁻¹)
          (x.1, blockEquiv h x.2) (e y) := by
    have hB : blockRows ((opP u v w h K).map (genFracH u v w h K)) (anchorRows ζ L) =
        (((opIncH u v w h K).submatrix (fun x => (anchorRows ζ L x.1, x.2)) id).map
          (genFracH u v w h K)).submatrix e e := rfl
    rw [hM, hA, pathMat, hB, inv_submatrix_equiv, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul]
    congr 1
    have h1 := congrFun (congrFun (map_inv_field (inlFrac KH (Fin d) (AVar w h))
      (((opIncH u v w h K).submatrix (fun x => (anchorRows ζ L x.1, x.2)) id).map
        (genFracH u v w h K))) (e z)) (e y)
    rw [Matrix.map_apply, Matrix.map_map] at h1
    exact h1
  have hv := congrFun (vec_opPsi α α′ ζ L (pathHom u v w h K ∘ fun i => X i)
    (fun i => (opXH u v w h K i).map (pathHom u v w h K))
    (fun j => (opYH u v w h K j).map (pathHom u v w h K)) (pathT u v w h K)) (p, (i, j))
  change vecBlocks (pathPsi u v w h K L) (p, (i, j)) = _
  rw [pathPsi, hv, Matrix.mulVec, dotProduct, pathVec, ← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hx : ((p, (blockEquiv h).symm (i, j)).1, blockEquiv h (p, (blockEquiv h).symm (i, j)).2) =
      (p, (i, j)) := by simp
  rw [hC, hx]
  obtain ⟨a, k⟩ := y
  simp [vecBlocks, pathT, e]

end

end Counting.OpTransfer
