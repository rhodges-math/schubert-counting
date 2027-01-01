module

public import SchubertCounting.Paper.CountingRankFullExt
public import SchubertCounting.Paper.CountingRankDigitSecond

/-!
# Generic and specialized second matrices

At a fixed size `h`, if any substitution in the second factor makes `H(Y)` invertible, a generic
one does; the generic determinant order is at most the order at any particular substitution.

Over a finite extension `K` of `𝕜` holding the particular substitution, evaluation at generic
matrices over
`K(Y)` is applied at one size `ℓ` of generic first matrices to the generic and the specialized
squares. Their evaluated determinants are the images of one polynomial `T` under the weighted
evaluations at the generic and at the particular second matrices; the first is injective, so the
coefficient of `π^j` of the specialized determinant vanishes whenever the generic one does
(`order_wtMap_le`): specialization can annihilate a lowest coefficient but cannot produce an
earlier one. Extension of constants from `𝕜(Y)` to `K(Y)` preserves invertibility and
determinant orders (`generic_extend`). The result is `generic_le_special`.
-/

@[expose] public section

namespace Counting

namespace CostChange

open SkewFields Matrix MvPolynomial

/-- **Specialization cannot lower the order.** For an injective `ι` and any `ι'`, a nonzero
`wtMap ι' w P` has order at least that of `wtMap ι w P`. -/
theorem order_wtMap_le {σ K L : Type*} [Field K] [Field L] {ι ι' : MvPolynomial σ K →+* L}
    (hι : Function.Injective ι) (w : σ → ℤ) {P : MvPolynomial σ K} (h' : wtMap ι' w P ≠ 0) :
    (wtMap ι w P).order ≤ (wtMap ι' w P).order := by
  have hc : (wtMap ι' w P).coeff (wtMap ι' w P).order ≠ 0 := fun h0 =>
    h' (HahnSeries.coeff_order_eq_zero.mp h0)
  rw [coeff_wtMap] at hc
  refine HahnSeries.order_le_of_coeff_ne_zero ?_
  rw [coeff_wtMap]
  exact (map_ne_zero_iff _ hι).mpr fun h0 => hc (by rw [h0, map_zero])

/-- **Specialization of the second matrices.** If `H(Y)` has determinant order `e` at a substitution
`Y` of size `h` over a finite extension `K`, then at generic second matrices of size `h` the square
is invertible and its determinant order is at most `e`. -/
theorem generic_le_special (hFV : FiniteValues) {k : Type} [Field k] [Fintype k] {r s : ℕ}
    {F : Type} [Fintype F] (P : OptData k r s F) {h : ℕ} {K : Type} [Field K] [Algebra k K]
    [FiniteDimensional k K] (Y : F → Matrix (Fin h) (Fin h) K) {e : ℤ}
    (he : IsOrdDet (P.secondPencil K Y) e) :
    IsUnit (P.secondPencil (GenSecond k F h) (rankGenSecond k h)) ∧
      ∀ e₀, IsOrdDet (P.secondPencil (GenSecond k F h) (rankGenSecond k h)) e₀ → e₀ ≤ e := by
  have : Finite K := Module.finite_of_finite k
  let Ys : F → Matrix (Fin h) (Fin h) (GenSecond K F h) :=
    fun f => (Y f).map (algebraMap K (GenSecond K F h))
  have hes : IsOrdDet (P.secondPencil (GenSecond K F h) Ys) e := by
    rw [secondPencil_extend, extendL_eq_mapL]
    exact he.mapL
  let σe : Fin (s * h) ≃ Fin s × Fin h := finProdFinEquiv.symm
  let Yc : Bool → F → Matrix (Fin h) (Fin h) (GenSecond K F h) :=
    fun t => cond t Ys (rankGenSecond K h)
  let E : Bool → Matrix (Fin (s * h)) (Fin (s * h)) (RatExpr (GenSecond K F h) (Option (Fin r))) :=
    fun t => (secondExpr P (Yc t)).submatrix σe σe
  obtain ⟨ℓ, hℓ, hfv⟩ := hFV (GenSecond K F h) (Or.inr ⟨K, F × Fin h × Fin h, inferInstance,
    inferInstance, inferInstance, ⟨RingEquiv.refl _⟩⟩) r {P.a} Bool Bool
    (fun _ => s * h) (fun _ => s * h) (fun _ => s * h) E E fun a _ =>
      ⟨fun t i j => ⟨_, eval_secondExpr_L { P with a := a } (Yc t) (σe i) (σe j)⟩,
        fun t i j => ⟨_, eval_secondExpr_L { P with a := a } (Yc t) (σe i) (σe j)⟩⟩
  obtain ⟨-, -, h3, h4⟩ := hfv P.a (Finset.mem_singleton_self _)
  let T := (flatMat fun i j => secPolyK (K := K) (ℓ := ℓ) P.B (σe i) (σe j)).det
  let Mℓ : Bool → Matrix (Fin (s * h)) (Fin (s * h)) (Matrix (Fin ℓ) (Fin ℓ) _) :=
    fun t i j => wtAt P.a P.b (Yc t) (secPolyK (K := K) P.B (σe i) (σe j))
  have hKL : ∀ c : k, algebraMap k (GenSecond K F h) c =
      algebraMap K (GenSecond K F h) (algebraMap k K c) := fun c =>
    IsScalarTower.algebraMap_apply k K (GenSecond K F h) c
  have hgen : ∀ t i j, (E t i j).Eval (algebraMap (GenSecond K F h) _) (genLetter ℓ P.a)
      (Mℓ t i j) := fun t i j => eval_secondExpr_at P P.a (Yc t) (σe i) (σe j) hKL
  have hlow : ∀ t i j, (E t i j).Eval (constL (GenSecond K F h) r) (compLetter P.a)
      ((P.secondPencil (GenSecond K F h) (Yc t)).submatrix σe σe i j) := fun t i j =>
    eval_secondExpr_L P (Yc t) (σe i) (σe j)
  have hdet : ∀ t, (flatMat (Mℓ t)).det = wtMap (embAt (Yc t)) (secWt P.a P.b) T := fun t =>
    (RingHom.map_det (wtMap (embAt (Yc t)) (secWt P.a P.b)) _).symm
  have hs := h4 true _ (Mℓ true) e (hlow true) (hgen true) (hes.submatrix σe)
  rw [hdet] at hs
  have hT : T ≠ 0 := fun h0 => hs.1 (by rw [h0, map_zero])
  have hg0 : wtMap (embAt (Yc false)) (secWt P.a P.b) T ≠ 0 :=
    (map_ne_zero_iff _ (wtMap_injective embAt_generic_injective _)).mpr hT
  have hunitL : IsUnit (P.secondPencil (GenSecond K F h) (rankGenSecond K h)) := by
    have hr := h3 false _ (Mℓ false) (hlow false) (hgen false)
    have hu : IsUnit (flatMat (Mℓ false)) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet]
      exact isUnit_iff_ne_zero.mpr hg0
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hr
    have hr' : rightRank ((P.secondPencil (GenSecond K F h) (Yc false)).submatrix σe σe) =
        Fintype.card (Fin (s * h)) := by
      rw [Fintype.card_fin]
      exact Nat.eq_of_mul_eq_mul_right hℓ hr
    have := isUnit_submatrix (isUnit_of_rightRank_eq hr') σe.symm
    simpa [Matrix.submatrix_submatrix, Yc] using this
  have hext := generic_extend (F := F) K h P
  refine ⟨hext.1.mp hunitL, fun e₀ he₀ => ?_⟩
  have hg := h4 false _ (Mℓ false) e₀ (hlow false) (hgen false) ((hext.2 e₀ he₀).submatrix σe)
  rw [hdet] at hg
  have hle : (wtMap (embAt (Yc false)) (secWt P.a P.b) T).order ≤
      (wtMap (embAt (Yc true)) (secWt P.a P.b) T).order :=
    order_wtMap_le (embAt_generic_injective (r := r) (ℓ := ℓ) (F := F) (h := h))
      (secWt P.a P.b) (P := T) (ι' := embAt (Yc true)) hs.1
  rw [hg.2, hs.2] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast hℓ)

end CostChange

end Counting
