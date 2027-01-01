module

public import SchubertCounting.Paper.CountingSkewRank
public import SchubertCounting.Paper.CountingRankSetup
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The rank of an affine pencil at a matrix substitution

This is the first step of the proof of the common domain. For an affine pencil `A = B₀ + ∑ᵢ Bᵢ Uᵢ`
over `k` and matrices `Zᵢ ∈ Mat_ℓ(K)` over a field `K ⊇ k`, the evaluated matrix `A(Z)` (of size
`mℓ × nℓ`) has rank at most `ℓ` times the rank of `A` over `𝔻`: take a subspace `L ⊆ kⁿ`
maximizing `dim L - dim ∑ᵢ Bᵢ L` in the rank formula for affine pencils and tensor `L` and `∑ᵢ Bᵢ L`
with `K^ℓ`; the evaluated matrix maps the first into the second.

* `evalPencilR B X`: the pencil evaluated at letters `X` in any `k`-algebra `R`;
* `flatMat_evalPencilR`: for `R = Mat_ℓ(K)`, the flattened matrix is `∑_j Bⱼ ⊗ Zⱼ` (`Z₀ = I`);
* `rank_flatMat_evalPencilR_le`: `rank A(Z) ≤ ℓ · rank_𝔻 A`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module
open scoped Kronecker

section Ring

variable {k R : Type*} [Field k] [Ring R] [Algebra k R] {ι m n : Type*} [Fintype ι]

/-- The letters of an affine pencil with the constant term: `U₀ = 1` (index `none`). -/
def optLetter (X : ι → R) : Option ι → R := fun j => j.elim 1 X

/-- An affine pencil `B₀ + ∑ᵢ Bᵢ Xᵢ` evaluated at letters `X` in any `k`-algebra `R`. -/
def evalPencilR (B : Option ι → Matrix m n k) (X : ι → R) : Matrix m n R :=
  Matrix.of fun x y => algebraMap k R (B none x y) + ∑ i, algebraMap k R (B (some i) x y) * X i

/-- The evaluated pencil as one sum over `Option ι`. -/
theorem evalPencilR_apply (B : Option ι → Matrix m n k) (X : ι → R) (x : m) (y : n) :
    evalPencilR B X x y = ∑ j, algebraMap k R (B j x y) * optLetter X j := by
  rw [Fintype.sum_option]
  simp [evalPencilR, optLetter]

end Ring

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι m n : Type*} [Fintype ι]
  [Fintype m] [Fintype n] {ℓ : ℕ}

omit [Fintype m] [Fintype n] in
/-- At matrices `Zᵢ ∈ Mat_ℓ(K)` the flattened pencil is `∑_j Bⱼ ⊗ Zⱼ` with `Z₀ = I_ℓ`. -/
theorem flatMat_evalPencilR (B : Option ι → Matrix m n k) (Z : ι → Matrix (Fin ℓ) (Fin ℓ) K) :
    flatMat (evalPencilR B Z) =
      ∑ j, (B j).map (algebraMap k K) ⊗ₖ optLetter Z j := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [flatMat, evalPencilR_apply, Matrix.sum_apply, kroneckerMap_apply, map_apply,
    algebraMap_eq_diagonal, diagonal_mul, Pi.algebraMap_apply]

omit [Fintype m] in
/-- Matrices over `k` with `B * G = H * T`, mapped to `K` and tensored with `Zⱼ`. -/
theorem kron_mul_kron_eq {d e : Type*} [Fintype e]
    (B : Option ι → Matrix m n k) (G : Matrix n d k) (H : Matrix m e k)
    (T : Option ι → Matrix e d k) (hT : ∀ j, B j * G = H * T j)
    (Z : ι → Matrix (Fin ℓ) (Fin ℓ) K) :
    (∑ j, (B j).map (algebraMap k K) ⊗ₖ optLetter Z j) *
        (G.map (algebraMap k K) ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) K)) =
      (H.map (algebraMap k K) ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) K)) *
        ∑ j, (T j).map (algebraMap k K) ⊗ₖ optLetter Z j := by
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← Matrix.map_mul, ← Matrix.map_mul, hT j,
    mul_one, one_mul]

/-- A family of `d` independent vectors in `kⁿ` as the columns of a matrix with a left inverse. -/
theorem exists_left_inverse {d : Type*} [Fintype d] [DecidableEq d] [DecidableEq n] (b : d → n → k)
    (hb : LinearIndependent k b) :
    ∃ G' : Matrix d n k, G' * Matrix.of (fun p j => b j p) = 1 := by
  set G : Matrix n d k := Matrix.of fun p j => b j p
  have hker : LinearMap.ker G.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hsum : ∑ j, x j • b j = 0 := by
      ext p
      have := congrFun hx p
      simpa [G, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using this
    exact funext fun j => Fintype.linearIndependent_iff.mp hb x hsum j
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
    Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin] at this

/-- The rank of a matrix `A` with `A G = H T`, `G` with a left inverse: the kernel of `A`
contains the image under `G` of the kernel of `T`. -/
theorem rank_le_of_mul_eq {p q d e : Type*} [Fintype p] [Fintype d] [Fintype e]
    [DecidableEq d] (A : Matrix q p K) (G : Matrix p d K) (G' : Matrix d p K) (H : Matrix q e K)
    (T : Matrix e d K) (hG : G' * G = 1) (hAG : A * G = H * T) :
    (A.rank : ℤ) ≤ Fintype.card p - Fintype.card d + Fintype.card e := by
  have hinj : Function.Injective G.mulVecLin := fun x y hxy => by
    have := congrArg G'.mulVecLin hxy
    simpa [Matrix.mulVec_mulVec, hG] using this
  have hmap : (LinearMap.ker T.mulVecLin).map G.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hAG, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
  have h3 : finrank K (LinearMap.ker T.mulVecLin) ≤ finrank K (LinearMap.ker A.mulVecLin) := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
    exact Submodule.finrank_mono hmap
  have h4 : T.rank ≤ Fintype.card e := T.rank_le_card_height
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  simp only [← Matrix.finrank_range_mulVecLin] at h4 ⊢
  omega

/-- The letters `U_i` of `𝔻` are the letters of the rational closure at costs `0`. -/
theorem closureU_eq_letterD {r : ℕ} : closureU (k := k) (ι := Fin r) 0 = letterD k r := rfl

/-- **The common domain, rank bound.** At matrices `Zᵢ ∈ Mat_ℓ(K)` the evaluated affine pencil has
rank at most `ℓ` times its rank over `𝔻`. -/
theorem rank_flatMat_evalPencilR_le {r : ℕ} (B : Option (Fin r) → Matrix m n k)
    (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    (flatMat (evalPencilR B Z)).rank ≤ ℓ * rightRank (evalPencil B (letterD k r)) := by
  classical
  obtain ⟨L, hrank, -⟩ := affineRank_formula B
  rw [closureU_eq_letterD] at hrank
  set W := pencilImage B L
  set bL := Module.finBasis k L
  set bW := Module.finBasis k W
  have hmem : ∀ j c, B j *ᵥ (bL c : n → k) ∈ W := fun j c =>
    (le_iSup (fun j => L.map (B j).mulVecLin) j) ⟨_, (bL c).2, rfl⟩
  set T : Option (Fin r) → Matrix (Fin (finrank k W)) (Fin (finrank k L)) k :=
    fun j => Matrix.of fun i c => bW.repr ⟨_, hmem j c⟩ i
  set G : Matrix n (Fin (finrank k L)) k := Matrix.of fun p c => (bL c : n → k) p
  set H : Matrix m (Fin (finrank k W)) k := Matrix.of fun q i => (bW i : m → k) q
  have hT : ∀ j, B j * G = H * T j := fun j => by
    ext q c
    have h := congrArg (fun v : W => (v : m → k) q) (bW.sum_repr ⟨_, hmem j c⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    simp only [Matrix.mul_apply, G, H, T, Matrix.of_apply]
    rw [show (∑ x, B j q x * (bL c : n → k) x) = (B j *ᵥ (bL c : n → k)) q from rfl, ← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨G', hG'⟩ := exists_left_inverse (fun c => (bL c : n → k))
    (bL.linearIndependent.map' L.subtype (Submodule.ker_subtype _))
  have hGK : (G'.map (algebraMap k K) ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) K)) *
      (G.map (algebraMap k K) ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) K)) = 1 := by
    rw [← mul_kronecker_mul, ← Matrix.map_mul, hG', Matrix.map_one _ (map_zero _) (map_one _),
      one_mul, one_kronecker_one]
  have key := rank_le_of_mul_eq _ _ _ _ _ hGK
    ((flatMat_evalPencilR B Z).symm ▸ kron_mul_kron_eq B G H T hT Z)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at key
  have hr := rightRank_add_rightNullity (evalPencil B (letterD k r))
  have hrk : (rightRank (evalPencil B (letterD k r)) : ℤ) =
      Fintype.card n - (finrank k L - finrank k W) := hrank
  have : ((flatMat (evalPencilR B Z)).rank : ℤ) ≤ ℓ * rightRank (evalPencil B (letterD k r)) := by
    rw [hrk]; nlinarith
  exact_mod_cast this

end Counting
