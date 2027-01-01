module

public import SchubertCounting.Paper.CountingOpTransferGeneric
public import SchubertCounting.Paper.CountingOpTransferOrd
public import SchubertCounting.Paper.CountingSpecAnchorDet

/-! # `𝓜` over `𝕀[q]` with `𝕀 = K[H]` (proof of Proposition 5.36)

Put `H_i = 𝐗_i - Id_h` for `i ≤ ℓ(v)` and `H_{ℓ(v)+j} = 𝐘_jᵀ - Id_h`; then `K[𝐗, 𝐘] = K[H]` and
the specialization `𝐗_i, 𝐘_j ↦ Id_h` is evaluation at `H = 0` (`MvPolynomial.constantCoeff`).

* `HVar`, `HRing`: the entries of the `H_i` and `𝕀 = K[H]`; `opRing`: `𝕀[q]`.
* `opIncH`: `𝓜` over `𝕀[q]` at `𝐗_i = Id_h + H_i`, `𝐘_j = (Id_h + H_{ℓ(v)+j})ᵀ`.
* `opP`: the same array with its `h × h` blocks indexed by `Fin (h²)` (`blockEquiv`), the array
  `P = 𝓜` with `r = h²` of Lemma 5.15.
* `opP_specialize`: `P̄ = Inc(q) ⊗ Id_{h²}`.
* `det_opP_anchor_ne_zero`: if `det Inc_𝒜(q) ≠ 0` over `K`, then `det P_𝒜 ≠ 0`, since its
  specialization is `det(Inc_𝒜(q))^{h²}` ((5.12) and (5.14)).
-/

@[expose] public section

namespace Counting.OpTransfer

open MvPolynomial Matrix Spec
open scoped Kronecker

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (h : ℕ) (K : Type*) [Field K]

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w

/-- The entries of the matrices `H_i`, `i < ℓ(w)`. -/
abbrev HVar := Fin (numParams α α′ ζ) × (Fin h × Fin h)

/-- `𝕀 = K[H]`. -/
abbrev HRing := MvPolynomial (HVar u v w h) K

/-- `𝕀[q]`. -/
abbrev opRing := MvPolynomial (Fin (numParams α α′ ζ)) (HRing u v w h K)

/-- The matrix `H_i` over `𝕀[q]`. -/
def hMat (i : Fin (numParams α α′ ζ)) : Matrix (Fin h) (Fin h) (opRing u v w h K) :=
  fun b c => C (X (i, (b, c)))

/-- `𝐗_i = Id_h + H_i`. -/
def opXH (i : Fin (paramCount α ζ)) : Matrix (Fin h) (Fin h) (opRing u v w h K) :=
  1 + hMat u v w h K (Fin.castAdd (paramCount α′ ζ) i)

/-- `𝐘_j = (Id_h + H_{ℓ(v)+j})ᵀ`. -/
def opYH (j : Fin (paramCount α′ ζ)) : Matrix (Fin h) (Fin h) (opRing u v w h K) :=
  (1 + hMat u v w h K (Fin.natAdd (paramCount α ζ) j))ᵀ

/-- `𝓜` over `𝕀[q]`. -/
def opIncH : Matrix (LowerPos n × (Fin h × Fin h)) (AllowedPos ζ × (Fin h × Fin h))
    (opRing u v w h K) :=
  opIncidence α α′ ζ (fun i => X i) (opXH u v w h K) (opYH u v w h K)

/-- The positions of an `h × h` matrix, numbered by `Fin (h²)`. -/
def blockEquiv : Fin (h * h) ≃ Fin h × Fin h := finProdFinEquiv.symm

/-- **The array `P = 𝓜` of Lemma 5.15**, `r = h²`. -/
def opP : Matrix (LowerPos n × Fin (h * h)) (AllowedPos ζ × Fin (h * h)) (opRing u v w h K) :=
  (opIncH u v w h K).submatrix (fun x => (x.1, blockEquiv h x.2))
    (fun x => (x.1, blockEquiv h x.2))

private theorem hMat_specialize (i : Fin (numParams α α′ ζ)) :
    (1 + hMat u v w h K i).map (MvPolynomial.map (constantCoeff (σ := HVar u v w h) (R := K))) =
      1 := by
  ext b c
  simp [hMat, Matrix.one_apply, apply_ite (MvPolynomial.map _)]

/-- **`P̄ = Inc(q) ⊗ Id_{h²}`**: at `H = 0`, `𝓜` specializes to the incidence matrix. -/
theorem opP_specialize :
    (opP u v w h K).map (MvPolynomial.map (constantCoeff (σ := HVar u v w h) (R := K))) =
      (formalMatZ α α′ ζ).map (MvPolynomial.map (Int.castRingHom K)) ⊗ₖ 1 := by
  have hInc : (opIncH u v w h K).map (MvPolynomial.map (constantCoeff (σ := HVar u v w h)
      (R := K))) = (paramMatrix α α′ ζ fun i => (X i : MvPolynomial _ K)) ⊗ₖ
        (1 : Matrix (Fin h × Fin h) (Fin h × Fin h) _) := by
    rw [opIncH, opIncidence_map]
    have h1 : (fun i => (opXH u v w h K i).map
        (MvPolynomial.map (constantCoeff (σ := HVar u v w h) (R := K)))) = fun _ => 1 := by
      funext i
      exact hMat_specialize u v w h K _
    have h2 : (fun j => (opYH u v w h K j).map
        (MvPolynomial.map (constantCoeff (σ := HVar u v w h) (R := K)))) = fun _ => 1 := by
      funext j
      rw [opYH, transpose_map]
      exact (congrArg transpose (hMat_specialize u v w h K _)).trans transpose_one
    have h3 : (MvPolynomial.map (constantCoeff (σ := HVar u v w h) (R := K))) ∘
        (fun i => (X i : opRing u v w h K)) = fun i => X i := by
      funext i
      simp
    rw [h1, h2, h3, opIncidence_one]
  have hZ : (formalMatZ α α′ ζ).map (MvPolynomial.map (Int.castRingHom K)) =
      paramMatrix α α′ ζ fun i => (X i : MvPolynomial _ K) := by
    rw [formalMatZ, paramMatrix_map]
    congr 1
    funext i
    simp
  rw [hZ]
  refine Matrix.ext fun x y => ?_
  change (opIncH u v w h K).map _ (x.1, blockEquiv h x.2) (y.1, blockEquiv h y.2) = _
  rw [hInc, kroneckerMap_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [(blockEquiv h).injective.eq_iff]

/-- If `det Inc_𝒜(q)` is nonzero over `K`, then so is `det P_𝒜` over `𝕀[q]`. -/
theorem det_opP_anchor_ne_zero (L : Label n (numParams α α′ ζ))
    (hdet : (((formalMatZ α α′ ζ).map (MvPolynomial.map (Int.castRingHom K))).submatrix
      (anchorRows ζ L) id).det ≠ 0) :
    (blockRows (opP u v w h K) (anchorRows ζ L)).det ≠ 0 := by
  intro h0
  have hmap := map_det_blockRows (φ := MvPolynomial.constantCoeff (σ := HVar u v w h) (R := K))
    (opP u v w h K) (opP_specialize u v w h K) (anchorRows ζ L)
  rw [h0, map_zero] at hmap
  exact hdet (pow_eq_zero_iff'.mp hmap.symm).1

end

end Counting.OpTransfer
