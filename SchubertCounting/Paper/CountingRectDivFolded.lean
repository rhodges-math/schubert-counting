module

public import SchubertCounting.Paper.CountingRectDivHat
public import SchubertCounting.Paper.CountingRectDivRowDegree
public import SchubertCounting.Paper.CountingRectVanishingPoly
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Vandermonde

/-! # The folded Wronskian

The first steps of the proof of Lemma 7.8. Left Gaussian elimination on the coefficient
vectors of a basis of `V ⊆ E[x]` gives a spanning family `g₁, …, g_t` of `V`, `t = dim V`,
with pairwise distinct degrees `dᵢ < d` and leading coefficients `cᵢ ≠ 0`
(`rectDiv_echelon`). The folded matrix (7.11) is `M(x) = (gᵢ(γ^{j-1} x))_{ij}`
(`rectDivFolded`). Since `γ` is central, the coefficient of `x^{dᵢ}` in the `(i, j)` block of
`M̂(x)` is `γ^{(j-1)dᵢ} ρ(cᵢ)`, so the matrix of row leading coefficients is
`diag(ρ(c₁), …, ρ(c_t)) (V ⊗ Id_r)` for the Vandermonde matrix `V` of
`γ^{d₁}, …, γ^{d_t}`, which is (7.12). It is invertible, whence (7.13): `det M̂(x) ≠ 0` and
`deg det M̂(x) = r ∑ᵢ dᵢ ≤ r t (d - 1)`.
-/

@[expose] public section

namespace Counting

open Polynomial Matrix Module
open scoped Kronecker

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]

private theorem rectDiv_coeffs_inj {d : ℕ} {f g : E[X]} (hf : f ∈ degreeLT E d)
    (hg : g ∈ degreeLT E d) (h : rectCoeffs E d f = rectCoeffs E d g) : f = g := by
  ext n
  by_cases hn : n < d
  · exact congrFun h ⟨n, hn⟩
  · have hle : (d : WithBot ℕ) ≤ n := by exact_mod_cast not_lt.mp hn
    rw [coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp hf).trans_le hle),
      coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp hg).trans_le hle)]

/-- Left Gaussian elimination in `E[x]`: a `t`-dimensional left subspace `V` of polynomials of
degree below `d` is spanned by `g₁, …, g_t ∈ V` with pairwise distinct degrees `dᵢ < d` and
nonzero leading coefficients. -/
theorem rectDiv_echelon {d : ℕ} (V : Submodule E E[X]) (hV : V ≤ degreeLT E d) :
    ∃ (t : ℕ) (g : Fin t → E[X]) (deg : Fin t → ℕ), t = finrank E V ∧
      Submodule.span E (Set.range g) = V ∧ Function.Injective deg ∧ (∀ i, deg i < d) ∧
      (∀ i n, deg i < n → (g i).coeff n = 0) ∧ (∀ i, (g i).coeff (deg i) ≠ 0) := by
  classical
  let W := V.map (rectCoeffs E d)
  let B := Module.finBasis E W
  let q : Fin (finrank E W) → Fin d → E := fun i => (B i : Fin d → E)
  have hq : Submodule.span E (Set.range q) = W := by
    have hr : Set.range q = W.subtype '' Set.range B := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨t, p, degrees, ht, hspan, hinj, hupper, hlead⟩ := exists_folded_degree_basis q
  rw [hq] at ht hspan
  let g : Fin t → E[X] := fun i => ∑ c : Fin d, monomial c (p i c)
  have hcoeff (i : Fin t) (n : ℕ) : (g i).coeff n = if h : n < d then p i ⟨n, h⟩ else 0 := by
    simp only [g, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨n, h⟩ (fun c _ hc => ?_) (by simp)]
      · simp
      · simp only [ite_eq_right_iff]
        intro he
        exact absurd (Fin.ext he).symm hc
    · refine Finset.sum_eq_zero fun c _ => ?_
      simp only [ite_eq_right_iff]
      intro he
      have := c.isLt
      omega
  have hgdeg (i : Fin t) : g i ∈ degreeLT E d :=
    Submodule.sum_mem _ fun c _ => mem_degreeLT.mpr
      ((degree_monomial_le _ _).trans_lt (by exact_mod_cast c.isLt))
  have hgc (i : Fin t) : rectCoeffs E d (g i) = p i := by
    funext c
    change (g i).coeff c = p i c
    simp [hcoeff, c.isLt]
  have hgV (i : Fin t) : g i ∈ V := by
    have hp : p i ∈ W := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨f, hfV, hf⟩ := hp
    rw [← rectDiv_coeffs_inj (hV hfV) (hgdeg i) (hf.trans (hgc i).symm)]
    exact hfV
  have hle : Submodule.span E (Set.range g) ≤ V := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hgV i)
  have htV : t = finrank E V := ht.trans (rectCoeffs_finrank V hV)
  have hcomp : (rectCoeffs E d) ∘ g = p := funext hgc
  have hmap : (Submodule.span E (Set.range g)).map (rectCoeffs E d) =
      Submodule.span E (Set.range p) := by
    rw [Submodule.map_span, ← Set.range_comp, hcomp]
  have hfin : Module.Finite E (Submodule.span E (Set.range g)) :=
    Module.Finite.span_of_finite E (Set.finite_range g)
  have hdim : finrank E V ≤ finrank E (Submodule.span E (Set.range g)) := by
    calc finrank E V = finrank E W := (rectCoeffs_finrank V hV).symm
      _ = finrank E ((Submodule.span E (Set.range g)).map (rectCoeffs E d)) := by
          rw [hmap, hspan]
      _ ≤ finrank E (Submodule.span E (Set.range g)) := Submodule.finrank_map_le _ _
  have : FiniteDimensional E V := by
    refine Module.Finite.of_injective ((rectCoeffs E d).domRestrict V) fun f f' h => ?_
    exact Subtype.ext (rectDiv_coeffs_inj (hV f.2) (hV f'.2) h)
  refine ⟨t, g, fun i => (degrees i).val, htV,
    Submodule.eq_of_le_of_finrank_le hle hdim, fun i j h => hinj (Fin.ext h),
    fun i => (degrees i).isLt, fun i n hn => ?_, fun i => ?_⟩
  · rw [hcoeff]
    split_ifs with h
    · exact hupper i ⟨n, h⟩ hn
    · rfl
  · simpa [hcoeff, (degrees i).isLt] using hlead i

/-- **(7.11).** The folded matrix `M(x) = (gᵢ(γ^{j-1} x))_{ij}`, with `j` counted from `0`. -/
noncomputable def rectDivFolded {t : ℕ} (γ : k) (g : Fin t → E[X]) :
    Matrix (Fin t) (Fin t) E[X] :=
  Matrix.of fun i j => rectDivScale (algebraMap k E (γ ^ (j : ℕ))) (g i)

variable [FiniteDimensional k E]

/-- The coefficients of the blocks of `M̂(x)`: the coefficient of `xⁿ` in the `(i, j)` block is
`(γʲ)ⁿ ρ(gᵢ,ₙ)`. -/
theorem rectDivFolded_coeff {t : ℕ} (γ : k) (g : Fin t → E[X]) (i j : Fin t)
    (a b : Fin (finrank k E)) (n : ℕ) :
    (rectDivHat k (rectDivFolded γ g) (i, a) (j, b)).coeff n =
      rectDivRho k E ((g i).coeff n) a b * (γ ^ (j : ℕ)) ^ n := by
  rw [rectDivHat_apply, rectDivHatPoly_coeff]
  simp only [rectDivFolded, Matrix.of_apply, rectDivScale_coeff]
  rw [← map_pow, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The block-diagonal matrix `diag(ρ(c₁), …, ρ(c_t))` with rows and columns indexed by
`(i, a)`. -/
noncomputable def rectDivLeadDiag {t r : ℕ} (c : Fin t → Matrix (Fin r) (Fin r) k) :
    Matrix (Fin t × Fin r) (Fin t × Fin r) k :=
  (Matrix.blockDiagonal c).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

/-- **(7.12).** The matrix of row leading coefficients of `M̂(x)` (the coefficient of `x^{dᵢ}`
in the rows `(i, ·)`) is `diag(ρ(c₁), …, ρ(c_t)) (V ⊗ Id_r)`, `V` the Vandermonde matrix of
`γ^{d₁}, …, γ^{d_t}`. -/
theorem rectDivFolded_lead {t : ℕ} (γ : k) (g : Fin t → E[X]) (deg : Fin t → ℕ) :
    (Matrix.of fun p q => (rectDivHat k (rectDivFolded γ g) p q).coeff (deg p.1)) =
      rectDivLeadDiag (fun i => rectDivRho k E ((g i).coeff (deg i))) *
        (vandermonde (fun i => γ ^ deg i) ⊗ₖ (1 : Matrix (Fin (finrank k E)) _ k)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.of_apply, rectDivFolded_coeff, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single i, Finset.sum_eq_single b]
  · simp only [rectDivLeadDiag, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Matrix.blockDiagonal_apply_eq, Matrix.kroneckerMap_apply, vandermonde_apply,
      Matrix.one_apply_eq, mul_one]
    rw [← pow_mul, ← pow_mul]
    ring
  · intro a' _ ha'
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha', mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun a' _ => ?_
    simp only [rectDivLeadDiag, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [Matrix.blockDiagonal_apply_ne _ _ _ (Ne.symm hi'), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The matrix of row leading coefficients is invertible: each `ρ(cᵢ)` is invertible, and the
Vandermonde matrix of the pairwise distinct `γ^{dᵢ}` is invertible. -/
theorem rectDivFolded_lead_det {t : ℕ} (γ : k) (g : Fin t → E[X]) (deg : Fin t → ℕ)
    (hlead : ∀ i, (g i).coeff (deg i) ≠ 0)
    (hdist : Function.Injective fun i => γ ^ deg i) :
    (Matrix.of fun p q => (rectDivHat k (rectDivFolded γ g) p q).coeff (deg p.1)).det ≠ 0 := by
  rw [rectDivFolded_lead, Matrix.det_mul, rectDivLeadDiag, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    (pow_ne_zero _ (det_vandermonde_ne_zero_iff.mpr hdist))
  have h1 : rectDivRho k E ((g i).coeff (deg i)) * rectDivRho k E ((g i).coeff (deg i))⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (hlead i), map_one]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one] at h2
  exact left_ne_zero_of_mul_eq_one h2

/-- **(7.13).** `det M̂(x) ≠ 0` and `deg det M̂(x) = r ∑ᵢ dᵢ ≤ r t (d - 1)`. -/
theorem rectDivFolded_det {t d : ℕ} (γ : k) (g : Fin t → E[X]) (deg : Fin t → ℕ)
    (hdeg : ∀ i, deg i < d) (hupper : ∀ i n, deg i < n → (g i).coeff n = 0)
    (hlead : ∀ i, (g i).coeff (deg i) ≠ 0) (hdist : Function.Injective fun i => γ ^ deg i) :
    (rectDivHat k (rectDivFolded γ g)).det ≠ 0 ∧
      (rectDivHat k (rectDivFolded γ g)).det.natDegree = finrank k E * ∑ i, deg i ∧
      finrank k E * ∑ i, deg i ≤ finrank k E * (t * (d - 1)) := by
  have hrow : ∀ p q, (rectDivHat k (rectDivFolded γ g) p q).natDegree ≤ deg p.1 := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [rectDivFolded_coeff, hupper i n hn, map_zero, Matrix.zero_apply, zero_mul]
  obtain ⟨h1, h2⟩ := rectDiv_det_rowDegree _ (fun p : Fin t × Fin (finrank k E) => deg p.1) hrow
  have hsum : ∑ p : Fin t × Fin (finrank k E), deg p.1 = finrank k E * ∑ i, deg i := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.mul_sum]
  have hne := rectDivFolded_lead_det γ g deg hlead hdist
  rw [← h2] at hne
  have hdet : (rectDivHat k (rectDivFolded γ g)).det ≠ 0 := fun h => hne (by rw [h, coeff_zero])
  refine ⟨hdet, ?_, ?_⟩
  · rw [← hsum]
    exact le_antisymm h1 (le_natDegree_of_ne_zero hne)
  · refine Nat.mul_le_mul_left _ ?_
    calc ∑ i, deg i ≤ ∑ _i : Fin t, (d - 1) :=
          Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hdeg i)
      _ = t * (d - 1) := by simp

end Counting
