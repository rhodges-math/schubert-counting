module

public import SchubertCounting.Paper.CountingPerturbThirdFlagPrefix
public import SchubertCounting.Paper.CountingPerturbFactorMap

/-! # Denominators of the observed blocks

By the adjugate formula its entries have polynomial denominators that are products of
normalized corner determinants and prefix numerators. Over `h × h`
blocks of a commutative ring `R`, with a subring `S` containing the entries of the target
`g = U P_{w₀} τ V` and of `X`, and unit corner determinants `d_k`, let `𝓗 = U⁻¹ X`. For an
observation `O` (rows `R`, observed row `i`) of `𝓗` with invertible pivot square of determinant
`Δ`, every entry of the observed block times `d_{n-1-i} · Δ · ∏_s d_{n-1-R_s}^h` lies in `S`
(`obs_mul_mem`). The pivot square is inverted by flattening (`ringInverse_eq_unflat`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {h n : ℕ}

/-- The ring inverse of a square of blocks with unit flattened determinant is the unflattened
inverse. -/
theorem ringInverse_eq_unflat {k : ℕ} (A : Matrix (Fin k) (Fin k) (Matrix (Fin h) (Fin h) R))
    (hA : IsUnit (flatBlk A).det) : Ring.inverse A = unflatBlk (flatBlk A)⁻¹ := by
  refine ring_inverse_eq ?_ (unflatBlk_inv_mul A hA)
  apply flatBlk_injective
  rw [flatBlk_mul, flatBlk_unflatBlk, Matrix.mul_nonsing_inv _ hA, flatBlk_one]

/-- `det F · ∏ d · F⁻¹` has entries in `S` when `diag(d) F` has entries in `S` and `d` does. -/
theorem det_mul_prod_mul_inv_mem (S : Subring R) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι R) (d : ι → R) (hd : ∀ x, d x ∈ S)
    (hE : ∀ x y, d x * F x y ∈ S) (hF : IsUnit F.det) (x y : ι) :
    F.det * (∏ z, d z) * F⁻¹ x y ∈ S := by
  have hEs : ∀ x y, (Matrix.diagonal d * F) x y ∈ S := fun x y => by
    rw [Matrix.diagonal_mul]
    exact hE x y
  set E := Matrix.diagonal d * F
  have hadj : (adjugate E) x y = (adjugate F * Matrix.diagonal fun i =>
      ∏ j ∈ Finset.univ.erase i, d j) x y := by
    rw [adjugate_mul_distrib, adjugate_diagonal]
  rw [Matrix.mul_diagonal] at hadj
  have e : F.det * (∏ z, d z) * F⁻¹ x y = adjugate E x y * d y := by
    rw [hadj, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_prod_erase _ d
      (Finset.mem_univ y)]
    have : F.det * Ring.inverse F.det = 1 := Ring.mul_inverse_cancel _ hF
    linear_combination (d y * (∏ j ∈ Finset.univ.erase y, d j) * adjugate F x y) * this
  rw [e]
  exact S.mul_mem (adjugate_mem_subring S E hEs x y) (hd y)

/-- **Denominators of an observed block**: every entry of an observed
block of `𝓗 = U⁻¹ X` times `d_{n-1-i} · Δ · ∏_s d_{n-1-R_s}^h` lies in `S`. -/
theorem obs_mul_mem (S : Subring R) {U τ V W g : Matrix (Fin n) (Fin n)
    (Matrix (Fin h) (Fin h) R)} (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hg : g = U * permBlock Fin.revPerm * τ * V) (hW : IsUpperUni W) (hWU : W * U = 1)
    (hgS : ∀ r c a b, g r c a b ∈ S) (hd : ∀ k (hk : k ≤ n), IsUnit (cornerDet g k hk))
    (X : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (hX : ∀ r c a b, X r c a b ∈ S)
    (O : ObsData n) (hsq : IsUnit (flatBlk (prefixSquare (W * X) O.l O.hl O.R)).det)
    (i l : Fin h) :
    rowDen g O.row * ((flatBlk (prefixSquare (W * X) O.l O.hl O.R)).det *
      ∏ s, rowDen g (O.R s) ^ h) * observation O (W * X) i l ∈ S := by
  have hH := corner_mul_reprH_mem S hτ hV hg hW hWU hgS hd X hX
  set H := W * X with hHdef
  set F := flatBlk (prefixSquare H O.l O.hl O.R)
  set dv : Fin h × Fin O.l → R := fun x => rowDen g (O.R x.2)
  have hprod : ∏ x : Fin h × Fin O.l, dv x = ∏ s, rowDen g (O.R s) ^ h := by
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    simp [dv, Finset.prod_const]
  have hrow : ∀ i, rowDen g i ∈ S := fun i => det_mem_subring S _ fun x y => hgS _ _ _ _
  have hkey := det_mul_prod_mul_inv_mem S F dv (fun x => hrow _)
    (fun x y => hH (O.R x.2) (Fin.castLE O.hl y.2) x.1 y.1) hsq
  rw [hprod] at hkey
  rw [observation, prefixSolve, ringInverse_eq_unflat _ hsq]
  simp only [Matrix.mul_apply, prefixCols, Matrix.submatrix_apply, id, Matrix.sum_apply,
    unflatBlk, Matrix.of_apply, Finset.mul_sum]
  refine S.sum_mem fun m _ => S.sum_mem fun e _ => ?_
  have e1 : rowDen g O.row * (F.det * ∏ s, rowDen g (O.R s) ^ h) *
      (H O.row (Fin.castLE O.hl m) i e * F⁻¹ (e, m) (l, O.col)) =
      (rowDen g O.row * H O.row (Fin.castLE O.hl m) i e) *
        (F.det * (∏ s, rowDen g (O.R s) ^ h) * F⁻¹ (e, m) (l, O.col)) := by ring
  rw [e1]
  exact S.mul_mem (hH _ _ _ _) (hkey _ _)

end Counting
