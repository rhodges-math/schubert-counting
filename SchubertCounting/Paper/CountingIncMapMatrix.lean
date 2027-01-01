module

public import SchubertCounting.Paper.CountingIncMapDef
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # The incidence matrix in a basis (Definition 2.15, Lemma 2.16)

Let `𝔄` be a finite-dimensional unital `K`-algebra with an ordered basis `ℬ` indexed by a finite
type `β`, so `r = |β|`. Coordinates of tuples in `𝔄^m` are indexed by pairs `(i, k)` of an index
`i` of the tuple and a basis index `k`; a matrix with rows indexed by `LowerPos n × β` and
columns by `AllowedPos z × β` is an `N × M` array of `r × r` blocks.

* `coordB ℬ ι`: **`coord_{ℬ,m} : 𝔄^m → K^{mr}`**; its coordinate at `(i, k)` is the `k`th
  coordinate of the `i`th entry.
* `incMatrix ℬ z L_F L_G`: **the incidence matrix `Inc`** of Definition 2.15.
* `incMatrix_mulVec`, `incMatrix_diagram`, `incMatrix_unique`: the diagram of Definition 2.15
  commutes, and `Inc` is the unique matrix for which it does.
* `incRows I P`: the block rows `P_I` indexed by `I`; `incRows_mulVec` relates them to
  `Inc^𝔄_I`.
* `incMatrix_block`: **Lemma 2.16 (i)**, the blocks (2.17).
* `det_incRows_allowed`: **Lemma 2.16 (ii)**, `det Inc_{I_w} = 1`.
* `mem_range_incMap_iff`: **Lemma 2.16 (iii)**, the criterion (2.18).
-/

@[expose] public section

namespace Counting.IncMap

open Matrix Incidence

noncomputable section

variable {n : ℕ} {K 𝔄 : Type*} [Field K] [Ring 𝔄] [Algebra K 𝔄]
variable {β : Type*} [Fintype β] [DecidableEq β] (ℬ : Module.Basis β K 𝔄)

/-- **`coord_{ℬ,m} : 𝔄^m → K^{mr}`**: the coordinate at `(i, k)` is the `k`th coordinate of the
`i`th entry in the basis `ℬ`. -/
def coordB (ι : Type*) : (ι → 𝔄) ≃ₗ[K] (ι × β → K) :=
  (LinearEquiv.piCongrRight fun _ => ℬ.equivFun).trans (LinearEquiv.curry K K ι β).symm

omit [DecidableEq β] in
/-- The coordinates of a tuple. -/
@[simp] theorem coordB_apply {ι : Type*} (x : ι → 𝔄) (i : ι) (k : β) :
    coordB ℬ ι x (i, k) = ℬ.repr (x i) k := rfl

/-- The tuple with coordinate vector a standard basis vector. -/
theorem coordB_symm_single {ι : Type*} [DecidableEq ι] (i : ι) (l : β) :
    (coordB ℬ ι).symm (Pi.single (i, l) 1) = Pi.single i (ℬ l) := by
  apply (coordB ℬ ι).injective
  rw [LinearEquiv.apply_symm_apply]
  funext x
  obtain ⟨i', k⟩ := x
  rw [coordB_apply]
  by_cases hi : i' = i
  · subst hi
    rw [Pi.single_eq_same, Module.Basis.repr_self, Pi.single_apply, Finsupp.single_apply]
    by_cases hk : k = l
    · simp [hk]
    · simp [hk]
  · rw [Pi.single_eq_of_ne hi, map_zero, zero_apply, Pi.single_apply]
    simp [hi]

variable {z : Equiv.Perm (Fin n)}

variable (z) in
/-- **The incidence matrix `Inc`** of Definition 2.15: the matrix over `K` of `Inc^𝔄` in the
coordinates `coord_{ℬ,M}` and `coord_{ℬ,N}`, an `N × M` array of `r × r` blocks with block rows
indexed by the lower triangular positions and block columns by `I_w`. -/
def incMatrix (LF LG : Matrix (Fin n) (Fin n) 𝔄) :
    Matrix (LowerPos n × β) (AllowedPos z × β) K :=
  LinearMap.toMatrix' ((coordB ℬ (LowerPos n)).toLinearMap ∘ₗ incA K 𝔄 z LF LG ∘ₗ
    (coordB ℬ (AllowedPos z)).symm.toLinearMap)

variable {LF LG : Matrix (Fin n) (Fin n) 𝔄}

/-- The right square of the diagram of Definition 2.15 commutes. -/
theorem incMatrix_mulVec (s : AllowedPos z → 𝔄) :
    incMatrix ℬ z LF LG *ᵥ coordB ℬ _ s = coordB ℬ _ (incA K 𝔄 z LF LG s) := by
  rw [incMatrix, LinearMap.toMatrix'_mulVec]
  simp

/-- **Definition 2.15.** The diagram commutes:
`Inc · coord_{ℬ,M}(lex_{I_w}(S)) = coord_{ℬ,N}(lex(ι(S)))` for `S ∈ im(pr_w)`. -/
theorem incMatrix_diagram (hF : IsLowerUni LF) (hG : IsLowerUni LG)
    (S : LinearMap.range (prW K 𝔄 z)) :
    incMatrix ℬ z LF LG *ᵥ coordB ℬ _ (lexOn K 𝔄 (posW z) S.1) =
      coordB ℬ _ (lex K 𝔄 (incMap K 𝔄 z LF LG hF hG S)) := by
  rw [incMatrix_mulVec, incA_lexOn hF hG]

/-- **Definition 2.15**, uniqueness: `Inc` is the only matrix making the diagram commute. -/
theorem incMatrix_unique (P : Matrix (LowerPos n × β) (AllowedPos z × β) K)
    (hP : ∀ s, P *ᵥ coordB ℬ _ s = coordB ℬ _ (incA K 𝔄 z LF LG s)) :
    P = incMatrix ℬ z LF LG := by
  refine Matrix.toLin'.injective (LinearMap.ext fun c => ?_)
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    ← (coordB ℬ (AllowedPos z)).apply_symm_apply c, hP, incMatrix_mulVec]

/-- **The block rows `P_I`** of a matrix `P` with block rows indexed by the lower triangular
positions, for a family `I` of positions. -/
def incRows {ι : Type*} (I : ι → LowerPos n) (P : Matrix (LowerPos n × β) (AllowedPos z × β) K) :
    Matrix (ι × β) (AllowedPos z × β) K :=
  P.submatrix (Prod.map I id) id

/-- `Inc_I` represents `Inc^𝔄_I`. -/
theorem incRows_mulVec {ι : Type*} (I : ι → LowerPos n) (s : AllowedPos z → 𝔄) :
    incRows I (incMatrix ℬ z LF LG) *ᵥ coordB ℬ _ s = coordB ℬ _ (incAOn K 𝔄 z LF LG I s) := by
  funext x
  exact congrFun (incMatrix_mulVec ℬ s) (I x.1, x.2)

/-- **Lemma 2.16 (i), (2.17).** The block `Inc_{(i,j),(a,b)}` is the matrix in the basis `ℬ` of
`s ↦ (L_F)_{ia} s (L_G⁻¹)_{bj}`. -/
theorem incMatrix_block (e : LowerPos n) (f : AllowedPos z) (k l : β) :
    incMatrix ℬ z LF LG (e, k) (f, l) =
      LinearMap.toMatrix ℬ ℬ (LinearMap.mulLeft K (LF e.row f.1.row) ∘ₗ
        LinearMap.mulRight K (Ring.inverse LG f.1.col e.col)) k l := by
  rw [incMatrix, LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coordB_symm_single, coordB_apply,
    incA_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [Finset.sum_eq_single f, Pi.single_eq_same, mul_assoc]
  · intro f' _ hf'
    rw [Pi.single_eq_of_ne hf', mul_zero, zero_mul]
  · simp

/-- **Lemma 2.16 (ii).** For lower unitriangular `L_F, L_G`, the square block submatrix `Inc_{I_w}`
has determinant one: ordered by the distance from the diagonal, it is block lower triangular
with identity diagonal blocks. -/
theorem det_incRows_allowed (hF : IsLowerUni LF) (hG : IsLowerUni LG) :
    (incRows (posW z) (incMatrix ℬ z LF LG)).det = 1 := by
  let Y := Ring.inverse LG
  have hY : IsLowerUni Y := lowerUni_ringInverse hG
  let A := incRows (posW z) (incMatrix ℬ z LF LG)
  have hA (f' f : AllowedPos z) (k l : β) : A (f', k) (f, l) =
      LinearMap.toMatrix ℬ ℬ (LinearMap.mulLeft K (LF f'.1.row f.1.row) ∘ₗ
        LinearMap.mulRight K (Y f.1.col f'.1.col)) k l :=
    incMatrix_block ℬ f'.1 f k l
  have hzero (f' f : AllowedPos z) (hne : f ≠ f') (hd : depth f' ≤ depth f) (k l : β) :
      A (f', k) (f, l) = 0 := by
    rw [hA]
    have h0 : LinearMap.mulLeft K (LF f'.1.row f.1.row) ∘ₗ
        LinearMap.mulRight K (Y f.1.col f'.1.col) = 0 := by
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.zero_apply, ← mul_assoc]
      exact sandwich_eq_zero_of_depth hF hY hne hd x
    rw [h0, map_zero, Matrix.zero_apply]
  have hdiag (f : AllowedPos z) (k l : β) : A (f, k) (f, l) = if k = l then 1 else 0 := by
    rw [hA, hF.2, hY.2, LinearMap.mulLeft_one, LinearMap.mulRight_one, LinearMap.id_comp,
      LinearMap.toMatrix_id, Matrix.one_apply]
  let b : AllowedPos z × β → ℕᵒᵈ := fun x => OrderDual.toDual (depth x.1)
  have htri : A.BlockTriangular b := by
    rintro ⟨f', k⟩ ⟨f, l⟩ hlt
    have h : depth f' < depth f := hlt
    exact hzero f' f (fun he => (he ▸ h).false) h.le k l
  change A.det = 1
  rw [htri.det]
  refine Finset.prod_eq_one fun a _ => ?_
  suffices A.toSquareBlock b a = 1 by rw [this, det_one]
  ext ⟨⟨f', k⟩, hi⟩ ⟨⟨f, l⟩, hj⟩
  simp only [Matrix.toBlock_apply, Matrix.one_apply]
  by_cases hf : f' = f
  · subst hf
    rw [hdiag]
    simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]
  · have hd : depth f' = depth f := by
      have := hi.trans hj.symm
      exact OrderDual.toDual.injective this
    rw [hzero f' f (Ne.symm hf) hd.le]
    simp [hf]

/-- **Lemma 2.16 (iii), (2.18).** Let `I` be a family of `M` lower triangular positions with
`Inc_I` invertible. Then `g ∈ 𝔟⁻(𝔄)` lies in `im(ι)` if and only if
`coord_{ℬ,N}(lex(g)) = Inc Inc_I⁻¹ coord_{ℬ,M}(lex_I(g))`. -/
theorem mem_range_incMap_iff (hF : IsLowerUni LF) (hG : IsLowerUni LG)
    (I : AllowedPos z → LowerPos n) (hI : IsUnit (incRows I (incMatrix ℬ z LF LG)).det)
    (g : lowerSpace K 𝔄 n) :
    g ∈ LinearMap.range (incMap K 𝔄 z LF LG hF hG) ↔
      coordB ℬ _ (lex K 𝔄 g) = (incMatrix ℬ z LF LG * (incRows I (incMatrix ℬ z LF LG))⁻¹) *ᵥ
        coordB ℬ _ (lexOn K 𝔄 I g) := by
  let P := incMatrix ℬ z LF LG
  let B := incRows I P
  have hrows (g : lowerSpace K 𝔄 n) (c : AllowedPos z × β → K)
      (h : coordB ℬ _ (lex K 𝔄 g) = P *ᵥ c) : coordB ℬ _ (lexOn K 𝔄 I g) = B *ᵥ c := by
    funext x
    exact congrFun h (I x.1, x.2)
  constructor
  · rintro ⟨S, rfl⟩
    have h1 := (incMatrix_diagram ℬ hF hG S).symm
    rw [hrows _ _ h1, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hI,
      Matrix.mul_one]
    exact h1
  · intro h
    let s := (coordB ℬ (AllowedPos z)).symm (B⁻¹ *ᵥ coordB ℬ _ (lexOn K 𝔄 I g))
    refine ⟨supported s, lex_injective ?_⟩
    apply (coordB ℬ (LowerPos n)).injective
    rw [← incA_lexOn hF hG, lexOn_supported, ← incMatrix_mulVec, LinearEquiv.apply_symm_apply,
      Matrix.mulVec_mulVec, ← h]

end

end Counting.IncMap
