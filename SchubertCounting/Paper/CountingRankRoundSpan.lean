module

public import SchubertCounting.Paper.CountingRankRoundCycMem
public import SchubertCounting.Paper.CountingRankSecondMove

/-!
# Coordinates in the cyclic basis (rounding the rank)

At `z = 1`, the vectors `(σ^j c)_{0 ≤ j < h}`, for `c` in a `K`-basis of `L`, are a basis of `Lʰ`
over `L`. Thus the matrices `D(c) Z^j` at `z = 1` span all `h` by `h` matrices over `L`, by
considering one cyclic diagonal at a time. Express each given `Y_i` in this basis. Change the
scalar coefficients one at a time from `L` to `K` while preserving rank greater than `(t-1)h`.

* `isUnit_galMat`: the matrix `(σ^q(b_l))_{q,l}` is invertible (Dedekind);
* `exists_cycV1_coords`: every `h × h` matrix over `L` is `∑_{j,l} λ_{jl} V₁(b_l e_j)`;
* `tensMat_sum_smul`, `exists_moved`: coefficients of a linear family of substitutions can be moved
  into any set of more than `s` central scalars, keeping a square of rank `≥ s`;
* `rightRank_map_ringHom`, `tensMat_extC`: ranks are unchanged by extending constants.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Dedekind

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] {m : ℕ} (σ : L ≃ₐ[K] L)

/-- The matrix `(σ^q(b_l))_{q,l}`. -/
noncomputable def galMat (b : Basis (Fin (m + 1)) K L) : Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  fun q l => (σ ^ (q : ℕ)) (b l)

/-- **Dedekind**: `(σ^q(b_l))` is invertible when `σ` has order `h`. -/
theorem isUnit_galMat (hσ : orderOf σ = m + 1) (b : Basis (Fin (m + 1)) K L) :
    IsUnit (galMat σ b) := by
  rw [← linearIndependent_row_iff_isUnit]
  have hinj : Function.Injective fun q : Fin (m + 1) => σ ^ (q : ℕ) := fun a a' h =>
    Fin.ext (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hσ]; exact a.isLt)
      (by rw [Set.mem_Iio, hσ]; exact a'.isLt) h)
  exact (gal_rows_indep b).comp _ hinj

/-- **The matrices `V₁(b_l e_j)` span all matrices over `L`.** -/
theorem exists_cycV1_coords (hσ : orderOf σ = m + 1) (b : Basis (Fin (m + 1)) K L)
    (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) L) :
    ∃ lam : Fin (m + 1) → Fin (m + 1) → L,
      Y = ∑ j, ∑ l, lam j l • cycV1 σ (Pi.single j (b l)) := by
  classical
  set G := galMat σ b
  have hG : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp (isUnit_galMat σ hσ b))
  refine ⟨fun j => G⁻¹ *ᵥ fun q => Y (q + j) q, ?_⟩
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, cycV1, smul_eq_mul]
  rw [Finset.sum_eq_single (p - q) (fun j _ hj => Finset.sum_eq_zero fun l _ => by
    rw [Pi.single_apply, ite_eq_right (fun h => hj h.symm), map_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same]
  have := congrFun (show G *ᵥ (G⁻¹ *ᵥ fun q' => Y (q' + (p - q)) q') = fun q' => Y (q' + (p - q)) q'
    by rw [Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]) q
  rw [add_sub_cancel] at this
  rw [← this]
  simp only [Matrix.mulVec, dotProduct, G, galMat]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end Dedekind

section Move

variable {E : Type*} [DivisionRing E] {L : Type*} [Field L] [Algebra L E]
  {F : Type*} [Fintype F] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **`M(∑_ω λ_ω Y_ω) = ∑_ω λ_ω M(Y_ω)`.** -/
theorem tensMat_sum_smul {Ω : Type*} [Fintype Ω] (C : F → Matrix (Fin n) (Fin n) E)
    (Yω : Ω → F → Matrix ι ι L) (lam : Ω → L) :
    tensMat C (fun i => ∑ ω, lam ω • Yω ω i) = ∑ ω, lam ω • tensMat C (Yω ω) := by
  ext p q
  simp only [tensMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← mul_assoc, ← mul_assoc, Algebra.commutes]

omit [Fintype ι] [DecidableEq ι] in
/-- **Moving the coefficients of a linear family of substitutions into `T`.** -/
theorem exists_moved {Ω : Type*} [Fintype Ω] (C : F → Matrix (Fin n) (Fin n) E)
    (Yω : Ω → F → Matrix ι ι L) (lam : Ω → L) {a b : Type*} [Fintype a] [Fintype b]
    (rs : a → Fin n × ι) (cs : b → Fin n × ι) {s : ℕ} (T : Finset L) (hT : s < T.card)
    (h : s ≤ rightRank ((tensMat C fun i => ∑ ω, lam ω • Yω ω i).submatrix rs cs)) :
    ∃ β : Ω → L, (∀ ω, β ω ∈ T) ∧
      s ≤ rightRank ((tensMat C fun i => ∑ ω, β ω • Yω ω i).submatrix rs cs) := by
  classical
  have key : ∀ β : Ω → L, (tensMat C fun i => ∑ ω, β ω • Yω ω i).submatrix rs cs =
      0 + ∑ ω, β ω • (tensMat C (Yω ω)).submatrix rs cs := by
    intro β
    rw [tensMat_sum_smul, zero_add]
    ext x y
    simp [Matrix.sum_apply]
  rw [key] at h
  obtain ⟨β, hβ, hs⟩ := move_coords (L := L) 0 (fun ω => (tensMat C (Yω ω)).submatrix rs cs)
    T hT lam h
  exact ⟨β, hβ, by rw [key]; exact hs⟩

end Move

section Extend

variable {R R' : Type*} [DivisionRing R] [DivisionRing R'] {m n : Type*} [Fintype n]

/-- **Ranks are unchanged by a homomorphism of division rings.** -/
theorem rightRank_map_ringHom (φ : R →+* R') (A : Matrix m n R) :
    rightRank (A.map φ) = rightRank A := by
  have h1 := rightRank_add_rightNullity (A.map φ)
  have h2 := rightRank_add_rightNullity A
  rw [rightNullity_map_ringHom] at h1
  omega

end Extend

/-- **Extending constants in `M(Y)`.** -/
theorem tensMat_extC {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] {r : ℕ}
    {F : Type*} [Fintype F] {n : ℕ} {ι : Type*}
    (C : F → Matrix (Fin n) (Fin n) (SkewD k r)) (Y : F → Matrix ι ι k) :
    tensMat (extC K C) (fun i => (Y i).map (algebraMap k K)) =
      (tensMat C Y).map (extendD K r) := by
  ext p q
  simp only [tensMat, extC, Matrix.map_apply, map_sum, map_mul, algebraMap_skewD,
    extendD_constD]

end Counting
