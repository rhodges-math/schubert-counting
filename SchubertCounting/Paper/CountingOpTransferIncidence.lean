module

public import SchubertCounting.Paper.CountingGaussTransferChart
public import SchubertCounting.Paper.CountingAdmissible
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # The operator incidence matrix and `Ψ^(h)_𝒜` (§5.4)

Fix `q = (x, y)` and lists `𝐗 = (𝐗_i)`, `𝐘 = (𝐘_j)` of `h × h` matrices over a commutative
ring `R`. The factors `Id_n + x_i E_ab` of `L_F` and `Id_n + y_j E_ab` of `L_G` become
`Id_{nh} + x_i (E_ab ⊗ 𝐗_i)` and `Id_{nh} + y_j (E_ab ⊗ 𝐘_jᵀ)`. An `nh × nh` matrix is an
`n × n` matrix with entries in `Mat_h(R)`, so `L_F^#` and `L_G^#` are the shear products of §2.2
over the ring `Mat_h(R)` at the parameters `x_i 𝐗_i` and `y_j 𝐘_jᵀ`.

`vec` lists the entries of an `h × h` matrix row by row; `vec_m` of a tuple is indexed by
`(index, (row, column))`. Rows of `𝓜` are indexed by `(lower position, matrix position)` and its
columns by `(allowed position, matrix position)`.

* `opLeft`, `opRight`, `opRightInv`: `L_F^#`, `L_G^#` and `(L_G^#)⁻¹`.
* `opIncidence`: **the operator incidence matrix `𝓜`**, given block by block by (5.34),
  `𝓜_{(i,j),(a,b)} = (L_F^#)_{ia} ⊗ ([(L_G^#)⁻¹]_{bj})ᵀ`.
* `opIncidence_mulVec`: `𝓜` makes the diagram of §5.4 commute,
  `𝓜 vec_M((S_ab)_{(a,b) ∈ I}) = vec_N((L_F^# S (L_G^#)⁻¹)_{ij})`.
* `opIncidence_one`: at `𝐗_i = 𝐘_j = Id_h`, `𝓜 = Inc(q) ⊗ Id_{h²}`.
* `opAnchor`: **the operator anchor matrix `𝓜_𝒜`**, the block rows of `𝓜` at the anchors.
* `opPsi`: **`Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)`**, the lower triangular blocks of `L_F^# S (L_G^#)⁻¹` for the
  `S` whose anchor blocks are `T`; `vec_opPsi` is **(5.35)**, and `opPsi_anchor`,
  `opFree_unique` say that the anchor blocks are `T` and that `S` is unique.
-/

@[expose] public section

namespace Counting.OpTransfer

open Matrix Incidence

variable {n h : ℕ} {R : Type*} [CommRing R]
variable (a a' z : Equiv.Perm (Fin n)) {d : ℕ}

/-- The parameters `x_i 𝐗_i` of `L_F^#`, extended by the identity. -/
def leftParams (q : Fin d → R) (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R) :
    ℕ → Matrix (Fin h) (Fin h) R :=
  fun j => xPart (paramCount a z) q j • extendParams X j

/-- The parameters `y_j 𝐘_jᵀ` of `L_G^#`, extended by the identity. -/
def rightParams (q : Fin d → R) (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R) :
    ℕ → Matrix (Fin h) (Fin h) R :=
  fun j => yPart (paramCount a z) q j • (extendParams Y j)ᵀ

/-- `L_F^#`, an `n × n` array of `h × h` blocks. -/
def opLeft (q : Fin d → R) (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
  shearX a z (leftParams a z q X)

/-- `L_G^#`, an `n × n` array of `h × h` blocks. -/
def opRight (q : Fin d → R) (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
  shearX a' z (rightParams a a' z q Y)

/-- `(L_G^#)⁻¹`, an `n × n` array of `h × h` blocks. -/
def opRightInv (q : Fin d → R) (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
  shearXInv a' z (rightParams a a' z q Y)

/-- `opRightInv` is a right inverse of the right factor. -/
theorem opRight_mul_opRightInv (q : Fin d → R)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R) :
    opRight a a' z q Y * opRightInv a a' z q Y = 1 :=
  shearX_mul_shearXInv _ _ _

/-- `opRightInv` is a left inverse of the right factor. -/
theorem opRightInv_mul_opRight (q : Fin d → R)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R) :
    opRightInv a a' z q Y * opRight a a' z q Y = 1 :=
  shearXInv_mul_shearX _ _ _

/-- **The operator incidence matrix `𝓜`**, an `Nh² × Mh²` matrix, by (5.34):
`𝓜_{(i,j),(a,b)} = (L_F^#)_{ia} ⊗ ([(L_G^#)⁻¹]_{bj})ᵀ`. -/
def opIncidence (q : Fin d → R) (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R) :
    Matrix (LowerPos n × (Fin h × Fin h)) (AllowedPos z × (Fin h × Fin h)) R :=
  fun r c => kroneckerMap (· * ·) (opLeft a z q X r.1.row c.1.1.row)
    (opRightInv a a' z q Y c.1.1.col r.1.col)ᵀ r.2 c.2

/-- `vec_m`: the entries of a tuple of `h × h` matrices, each listed row by row. -/
def vecBlocks {ι : Type*} (B : ι → Matrix (Fin h) (Fin h) R) : ι × (Fin h × Fin h) → R :=
  fun x => B x.1 x.2.1 x.2.2

/-- The map `S ↦ L_F^# S (L_G^#)⁻¹` on the block matrices `S` supported on the positions `I`
retained by `pr_w`, with blocks `s`. -/
def opOutput (q : Fin d → R) (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R)
    (s : AllowedPos z → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
  opLeft a z q X * supportedMatrix s * opRightInv a a' z q Y

/-- **The diagram of §5.4.** `𝓜 vec_M((S_ab)_{(a,b) ∈ I}) = vec_N((L_F^# S (L_G^#)⁻¹)_{ij})`. -/
theorem opIncidence_mulVec (q : Fin d → R) (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R)
    (s : AllowedPos z → Matrix (Fin h) (Fin h) R) (p : LowerPos n) (i j : Fin h) :
    (opIncidence a a' z q X Y *ᵥ vecBlocks s) (p, (i, j)) =
      opOutput a a' z q X Y s p.row p.col i j := by
  rw [opOutput, mul_supportedMatrix_mul_apply, Matrix.sum_apply]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, opIncidence, vecBlocks,
    kroneckerMap_apply, transpose_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The operator anchor matrix `𝓜_𝒜`**: the block rows of `𝓜` at the anchors of `L`, in the
order of `anchorRows`. -/
noncomputable def opAnchor (L : Label n d) (q : Fin d → R)
    (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R) :
    Matrix (AllowedPos z × (Fin h × Fin h)) (AllowedPos z × (Fin h × Fin h)) R :=
  (opIncidence a a' z q X Y).submatrix (fun x => (anchorRows z L x.1, x.2)) id

/-- The free blocks `S_ab`, `(a, b) ∈ I`, determined by the anchor blocks `T`:
`vec_M(S) = 𝓜_𝒜⁻¹ vec_M(T)`. -/
noncomputable def opFree (L : Label n d) (q : Fin d → R)
    (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R)
    (T : AllowedPos z → Matrix (Fin h) (Fin h) R) : AllowedPos z → Matrix (Fin h) (Fin h) R :=
  fun f i j => ((opAnchor a a' z L q X Y)⁻¹ *ᵥ vecBlocks T) (f, (i, j))

/-- **`Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)`**: the tuple of lower triangular blocks of `G = L_F^# S (L_G^#)⁻¹`
for the `S` supported on `I` whose anchor blocks are `T` (`opPsi_anchor`, `opFree_unique`). -/
noncomputable def opPsi (L : Label n d) (q : Fin d → R)
    (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
    (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R)
    (T : AllowedPos z → Matrix (Fin h) (Fin h) R) : LowerPos n → Matrix (Fin h) (Fin h) R :=
  fun p => opOutput a a' z q X Y (opFree a a' z L q X Y T) p.row p.col

variable (L : Label n d) (q : Fin d → R) (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R)
  (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) R)
  (T : AllowedPos z → Matrix (Fin h) (Fin h) R)

/-- The block vector of the free values is `𝓜_𝒜⁻¹` times that of `T`. -/
theorem vecBlocks_opFree :
    vecBlocks (opFree a a' z L q X Y T) = (opAnchor a a' z L q X Y)⁻¹ *ᵥ vecBlocks T := rfl

/-- The block vector of the outputs is `𝓜` times that of the supported values (5.34). -/
theorem vecBlocks_opOutput (s : AllowedPos z → Matrix (Fin h) (Fin h) R) :
    vecBlocks (fun p : LowerPos n => opOutput a a' z q X Y s p.row p.col) =
      opIncidence a a' z q X Y *ᵥ vecBlocks s := by
  funext x
  obtain ⟨p, i, j⟩ := x
  exact (opIncidence_mulVec a a' z q X Y s p i j).symm

/-- **(5.35)** `vec_N(Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)) = 𝓜 (𝓜_𝒜)⁻¹ vec_M(T)`. -/
theorem vec_opPsi :
    vecBlocks (opPsi a a' z L q X Y T) =
      (opIncidence a a' z q X Y * (opAnchor a a' z L q X Y)⁻¹) *ᵥ vecBlocks T := by
  rw [← mulVec_mulVec, ← vecBlocks_opFree]
  exact vecBlocks_opOutput a a' z q X Y _

/-- The anchor blocks of `vec_N(L_F^# S (L_G^#)⁻¹)` are `𝓜_𝒜 vec_M(S)`. -/
theorem opAnchor_mulVec (s : AllowedPos z → Matrix (Fin h) (Fin h) R) (f : AllowedPos z)
    (i j : Fin h) :
    (opAnchor a a' z L q X Y *ᵥ vecBlocks s) (f, (i, j)) =
      opOutput a a' z q X Y s (anchorRows z L f).row (anchorRows z L f).col i j :=
  opIncidence_mulVec a a' z q X Y s _ i j

/-- When `𝓜_𝒜` is invertible, the anchor blocks of `Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)` are `T`. -/
theorem opPsi_anchor (hA : IsUnit (opAnchor a a' z L q X Y)) (f : AllowedPos z) :
    opPsi a a' z L q X Y T (anchorRows z L f) = T f := by
  ext i j
  have hdet : IsUnit (opAnchor a a' z L q X Y).det := (isUnit_iff_isUnit_det _).mp hA
  rw [opPsi, ← opAnchor_mulVec, vecBlocks_opFree, mulVec_mulVec, mul_nonsing_inv _ hdet,
    one_mulVec]
  rfl

/-- When `𝓜_𝒜` is invertible, `S` is determined by its anchor blocks. -/
theorem opFree_unique (hA : IsUnit (opAnchor a a' z L q X Y))
    (s : AllowedPos z → Matrix (Fin h) (Fin h) R)
    (hs : ∀ f, opOutput a a' z q X Y s (anchorRows z L f).row (anchorRows z L f).col = T f) :
    s = opFree a a' z L q X Y T := by
  have hdet : IsUnit (opAnchor a a' z L q X Y).det := (isUnit_iff_isUnit_det _).mp hA
  have hv : opAnchor a a' z L q X Y *ᵥ vecBlocks s = vecBlocks T := by
    funext x
    obtain ⟨f, i, j⟩ := x
    rw [opAnchor_mulVec, hs]
    rfl
  have hv' : vecBlocks s = (opAnchor a a' z L q X Y)⁻¹ *ᵥ vecBlocks T := by
    rw [← hv, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  funext f
  ext i j
  exact congrFun hv' (f, (i, j))

section Map

variable {S : Type*} [CommRing S] (φ : R →+* S)

private theorem xPart_map (j : ℕ) :
    φ (xPart (paramCount a z) q j) = xPart (paramCount a z) (φ ∘ q) j := by
  unfold xPart
  split_ifs <;> simp

private theorem yPart_map (j : ℕ) :
    φ (yPart (paramCount a z) q j) = yPart (paramCount a z) (φ ∘ q) j := by
  unfold yPart
  split_ifs <;> simp

private theorem extendParams_map {m : ℕ} (B : Fin m → Matrix (Fin h) (Fin h) R) (j : ℕ) :
    (extendParams B j).map φ = extendParams (fun i => (B i).map φ) j := by
  unfold extendParams
  split_ifs
  · rfl
  · ext b c
    simp [Matrix.one_apply, apply_ite φ]

/-- The left parameters commute with a ring homomorphism. -/
theorem leftParams_map (j : ℕ) :
    φ.mapMatrix (leftParams a z q X j) = leftParams a z (φ ∘ q) (fun i => (X i).map φ) j := by
  rw [RingHom.mapMatrix_apply, leftParams, leftParams, ← extendParams_map, ← xPart_map]
  ext b c
  simp [Matrix.smul_apply]

/-- The right parameters commute with a ring homomorphism. -/
theorem rightParams_map (j : ℕ) :
    φ.mapMatrix (rightParams a a' z q Y j) =
      rightParams a a' z (φ ∘ q) (fun i => (Y i).map φ) j := by
  rw [RingHom.mapMatrix_apply, rightParams, rightParams, ← extendParams_map, ← yPart_map]
  ext b c
  simp [Matrix.smul_apply]

/-- The left factor commutes with a ring homomorphism. -/
theorem opLeft_map : (opLeft a z q X).map φ.mapMatrix =
    opLeft a z (φ ∘ q) (fun i => (X i).map φ) := by
  rw [opLeft, opLeft, shearX, shearX, shearList_map]
  congr 1
  funext j
  exact leftParams_map a z q X φ j

/-- The inverse right factor commutes with a ring homomorphism. -/
theorem opRightInv_map : (opRightInv a a' z q Y).map φ.mapMatrix =
    opRightInv a a' z (φ ∘ q) (fun i => (Y i).map φ) := by
  rw [opRightInv, opRightInv, shearXInv, shearXInv, shearListInv_map]
  congr 1
  funext j
  exact rightParams_map a a' z q Y φ j

/-- Changing coefficients commutes with `𝓜`. -/
theorem opIncidence_map : (opIncidence a a' z q X Y).map φ =
    opIncidence a a' z (φ ∘ q) (fun i => (X i).map φ) (fun i => (Y i).map φ) := by
  ext r c
  have h1 := congrFun (congrFun (congrFun (congrFun (opLeft_map a z q X φ) r.1.row) c.1.1.row)
    r.2.1) c.2.1
  have h2 := congrFun (congrFun (congrFun (congrFun (opRightInv_map a a' z q Y φ) c.1.1.col)
    r.1.col) c.2.2) r.2.2
  simp only [Matrix.map_apply, RingHom.mapMatrix_apply] at h1 h2
  simp only [Matrix.map_apply, opIncidence, kroneckerMap_apply, transpose_apply, map_mul, h1, h2]

/-- Changing coefficients commutes with `𝓜_𝒜`. -/
theorem opAnchor_map : (opAnchor a a' z L q X Y).map φ =
    opAnchor a a' z L (φ ∘ q) (fun i => (X i).map φ) (fun i => (Y i).map φ) := by
  rw [opAnchor, opAnchor, ← opIncidence_map]
  rfl

end Map

section Identity

private theorem extendParams_one (m : ℕ) (j : ℕ) :
    extendParams (fun _ : Fin m => (1 : Matrix (Fin h) (Fin h) R)) j = 1 := by
  unfold extendParams
  split_ifs <;> rfl

/-- With all `X_i = Id_h` the left factor is the scalar shear matrix. -/
theorem opLeft_one : opLeft a z q (fun _ => (1 : Matrix (Fin h) (Fin h) R)) =
    (shearX a z (xPart (paramCount a z) q)).map (Matrix.scalar (Fin h)) := by
  rw [opLeft, shearX, shearX, shearList_map]
  congr 1
  funext j
  rw [leftParams, extendParams_one, Function.comp_apply, Matrix.scalar_apply,
    Matrix.smul_one_eq_diagonal]

/-- With all `Y_j = Id_h` the inverse right factor is the scalar inverse shear. -/
theorem opRightInv_one : opRightInv a a' z q (fun _ => (1 : Matrix (Fin h) (Fin h) R)) =
    (shearXInv a' z (yPart (paramCount a z) q)).map (Matrix.scalar (Fin h)) := by
  rw [opRightInv, shearXInv, shearXInv, shearListInv_map]
  congr 1
  funext j
  rw [rightParams, extendParams_one, transpose_one, Function.comp_apply, Matrix.scalar_apply,
    Matrix.smul_one_eq_diagonal]

/-- At `𝐗_i = 𝐘_j = Id_h`, `𝓜 = Inc(q) ⊗ Id_{h²}`. -/
theorem opIncidence_one :
    opIncidence a a' z q (fun _ => (1 : Matrix (Fin h) (Fin h) R)) (fun _ => 1) =
      kroneckerMap (· * ·) (paramMatrix a a' z q)
        (1 : Matrix (Fin h × Fin h) (Fin h × Fin h) R) := by
  ext ⟨p, b₁, b₂⟩ ⟨f, c₁, c₂⟩
  rw [opIncidence, opLeft_one, opRightInv_one]
  simp only [kroneckerMap_apply, transpose_apply, Matrix.map_apply, Matrix.scalar_apply,
    paramMatrix, spaceMap, Matrix.one_apply, Prod.mk.injEq, diagonal_apply]
  rcases eq_or_ne b₁ c₁ with rfl | h1 <;> rcases eq_or_ne b₂ c₂ with rfl | h2
  · simp
  · simp [h2, h2.symm]
  · simp [h1]
  · simp [h1, h2.symm]

end Identity

end Counting.OpTransfer
