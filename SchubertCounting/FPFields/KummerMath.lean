module

public import SchubertCounting.FPFields.ArtinSchreier
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Extensions of prime degree `l ≠ p₀`: the mathematics

The cyclic extension of prime degree `l ≠ p₀` over a finite field `K` with `|K| = Q`:
* an irreducible factor `φ` of `1 + z + ⋯ + z^{l-1}` (squarefree, `FPFields.cycPoly_squarefree`)
  gives a primitive `l`-th root of unity in `K' = K[z]/(φ)` (`FPFields.isPrimitiveRoot_root`);
* a binomial `z^l - c` with `c ≠ 0` splits over `K'` if it has a root there, so the factor
  algorithm decides whether it has one (`FPFields.natDegree_factor_of_root`); without a root it
  is irreducible; each step multiplies the order by `l` (`FPFields.orderOf_of_pow`);
* the fixed points of the `Q`-th power map are the elements of `K`
  (`FPFields.exists_algebraMap_of_pow_card`), those of the `Q^l`-th power map outside `K` have
  degree `l` over `K` (`FPFields.natDegree_minpoly_of_fix`), and such points exist when
  `l ∣ [L : K]` (`FPFields.exists_fix_not_mem`).
-/

@[expose] public section

namespace FPFields

open Polynomial Finset

section Fix

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]

/-- **The fixed points of the `|K|`-th power map are the elements of `K`.** -/
theorem exists_algebraMap_of_pow_card {x : L} (hx : x ^ Fintype.card K = x) :
    ∃ a : K, algebraMap K L a = x := by
  classical
  by_contra hne
  push Not at hne
  have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
  set q : L[X] := X ^ Fintype.card K - X
  have hq0 : q ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq1
  set S : Finset L := Finset.univ.image (algebraMap K L)
  have hS : S.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ]
  have hsub : insert x S ⊆ q.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hq0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
      rw [← map_pow, FiniteField.pow_card]
  have hxS : x ∉ S := fun h => by
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
    exact hne s hs
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxS, hS] at h1
  have h2 := (Multiset.toFinset_card_le q.roots).trans (card_roots' q)
  rw [Polynomial.natDegree_X_pow_sub_X hq1] at h2
  omega

/-- **A point fixed by the `|K|^l`-th power map and outside `K` has degree `l` over `K`**: the
Frobenius of `K[z]/(minpoly)` has order the degree and its `l`-th power fixes the root. -/
theorem natDegree_minpoly_of_fix {l : ℕ} (hl : l.Prime) {x : L} (hint : IsIntegral K x)
    (hx : x ^ Fintype.card K ^ l = x) (hnot : x ∉ (algebraMap K L).range) :
    (minpoly K x).natDegree = l := by
  set g := minpoly K x
  have hirr : Irreducible g := minpoly.irreducible hint
  have : Fact (Irreducible g) := ⟨hirr⟩
  have : Module.Finite K (AdjoinRoot g) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite K
  have hev : g.eval₂ (algebraMap K L) x = 0 := by rw [← aeval_def]; exact minpoly.aeval K x
  set ψ := AdjoinRoot.lift (algebraMap K L) x hev
  have hr : AdjoinRoot.root g ^ Fintype.card K ^ l = AdjoinRoot.root g :=
    ψ.injective (by rw [map_pow, AdjoinRoot.lift_root, hx])
  set σ := FiniteField.frobeniusAlgEquivOfAlgebraic K (AdjoinRoot g)
  have hσ : σ ^ l = 1 := by
    have hext : ((σ ^ l : AdjoinRoot g ≃ₐ[K] AdjoinRoot g) : AdjoinRoot g →ₐ[K] AdjoinRoot g) =
        AlgHom.id K (AdjoinRoot g) := by
      refine AdjoinRoot.algHom_ext ?_
      show (σ ^ l) (AdjoinRoot.root g) = AdjoinRoot.root g
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
      exact hr
    exact AlgEquiv.ext fun y => DFunLike.congr_fun hext y
  have hd : g.natDegree ∣ l := by
    have := orderOf_dvd_of_pow_eq_one hσ
    rwa [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
      (AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at this
  have h1 : g.natDegree ≠ 1 := fun h => hnot (minpoly.natDegree_eq_one_iff.mp h)
  exact ((Nat.dvd_prime hl).mp hd).resolve_left h1

/-- **Points fixed by the `|K|^l`-th power map outside `K` exist** when `l ∣ [L : K]`: the fixed
field of the `l`-th power of the Frobenius has degree `l` over `K`. -/
theorem exists_fix_not_mem [Finite L] {l : ℕ} (hl : l.Prime)
    (hdvd : l ∣ Module.finrank K L) :
    ∃ x : L, x ^ Fintype.card K ^ l = x ∧ x ∉ (algebraMap K L).range := by
  classical
  have : FiniteDimensional K L := Module.Finite.of_finite
  set σ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  set F := IntermediateField.fixedField (Subgroup.zpowers (σ ^ l))
  have hn := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : 0 < m := by
    have := Module.finrank_pos (R := K) (M := L)
    rw [hm] at this
    exact Nat.pos_of_mul_pos_left this
  have hord : orderOf (σ ^ l) = m := by
    rw [orderOf_pow' σ hl.ne_zero, hn, hm, Nat.gcd_eq_right (Dvd.intro m rfl),
      Nat.mul_div_cancel_left m hl.pos]
  have hFL : Module.finrank F L = m := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hord]
  have hKF : Module.finrank K F = l := by
    have := Module.finrank_mul_finrank K F L
    rw [hFL, hm] at this
    exact Nat.eq_of_mul_eq_mul_right hm0 this
  have hne : F ≠ ⊥ := fun h => by
    rw [h, IntermediateField.finrank_bot] at hKF
    exact hl.one_lt.ne hKF
  obtain ⟨x, hxF, hxbot⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hne)
  refine ⟨x, ?_, fun h => hxbot (IntermediateField.mem_bot.mpr h)⟩
  have hfix := (IntermediateField.mem_fixedField_iff _ x).mp hxF (σ ^ l)
    (Subgroup.mem_zpowers _)
  have h2 : (σ ^ l) x = x ^ Fintype.card K ^ l := by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rw [← h2]
  exact hfix

end Fix

section Roots

variable {K : Type*} [Field K] {l : ℕ}

/-- The polynomial `1 + z + ⋯ + z^{l-1}`. -/
noncomputable def cycPoly (K : Type*) [Field K] (l : ℕ) : K[X] := ∑ i ∈ range l, X ^ i

/-- `(z - 1)(1 + z + ⋯ + z^{l-1}) = z^l - 1`. -/
theorem cycPoly_mul (l : ℕ) : cycPoly K l * (X - C 1) = X ^ l - C 1 := by
  rw [cycPoly, C_1, geom_sum_mul]

/-- `1 + z + ⋯ + z^{l-1}` is monic. -/
theorem cycPoly_monic (hl : l ≠ 0) : (cycPoly K l).Monic := monic_geom_sum_X hl

/-- `1 + z + ⋯ + z^{l-1}` has degree `l - 1`. -/
theorem cycPoly_natDegree (hl : l ≠ 0) : (cycPoly K l).natDegree = l - 1 := by
  have h := congrArg natDegree (cycPoly_mul (K := K) l)
  rw [natDegree_mul (cycPoly_monic hl).ne_zero (X_sub_C_ne_zero 1), natDegree_X_sub_C,
    natDegree_X_pow_sub_C] at h
  omega

/-- **`1 + z + ⋯ + z^{l-1}` is squarefree when `l ≠ 0` in `K`.** -/
theorem cycPoly_squarefree (hl : (l : K) ≠ 0) : Squarefree (cycPoly K l) := by
  have hs := separable_X_pow_sub_C (1 : K) hl one_ne_zero
  rw [← cycPoly_mul] at hs
  exact hs.of_mul_left.squarefree

/-- **A root of a factor of `1 + z + ⋯ + z^{l-1}` is a primitive `l`-th root of unity.** -/
theorem isPrimitiveRoot_root (hl : l.Prime) (hl0 : (l : K) ≠ 0) {φ : K[X]} [Fact (Irreducible φ)]
    (hdvd : φ ∣ cycPoly K l) : IsPrimitiveRoot (AdjoinRoot.root φ) l := by
  have : Fact l.Prime := ⟨hl⟩
  have hev : ∀ q : K[X], φ ∣ q → aeval (AdjoinRoot.root φ) q = 0 := fun q hq => by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]; exact hq
  have hpow : AdjoinRoot.root φ ^ l = 1 := by
    have := hev _ (hdvd.trans (Dvd.intro _ (cycPoly_mul l)))
    rwa [map_sub, map_pow, aeval_X, aeval_C, map_one, sub_eq_zero] at this
  have hne : AdjoinRoot.root φ ≠ 1 := fun h => by
    have := hev _ hdvd
    rw [h, cycPoly, map_sum] at this
    simp only [map_pow, aeval_X, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at this
    exact hl0 ((algebraMap K (AdjoinRoot φ)).injective (by rw [map_natCast, this, map_zero]))
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hpow hne)

/-- **A binomial with a root splits over a field with a primitive `l`-th root of unity**, so
its irreducible factors are linear. -/
theorem natDegree_factor_of_root (hl : 0 < l) {ζ : K} (hζ : IsPrimitiveRoot ζ l) {c b : K}
    (hb : b ^ l = c) {g : K[X]} (hg : Irreducible g) (hgd : g ∣ X ^ l - C c) :
    g.natDegree = 1 :=
  ((X_pow_sub_C_splits_of_isPrimitiveRoot hζ hb).of_dvd (X_pow_sub_C_ne_zero hl c)
    hgd).natDegree_eq_one_of_irreducible hg

/-- The root of a monic linear factor of `z^l - c` is an `l`-th root of `c`. -/
theorem pow_root_of_linear {c : K} {g : K[X]} (hg : g.Monic) (hg1 : g.natDegree = 1)
    (hgd : g ∣ X ^ l - C c) : (-g.coeff 0) ^ l = c := by
  have h0 : g.eval (-g.coeff 0) = 0 := by
    rw [hg.eq_X_add_C hg1]; simp
  have := eval_eq_zero_of_dvd_of_eval_eq_zero hgd h0
  rwa [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this

/-- **An `l`-th root multiplies the order by `l`** when `l` divides the order. -/
theorem orderOf_of_pow (hl : l.Prime) {r c : K} (h : r ^ l = c) (hc : l ∣ orderOf c) :
    orderOf r = l * orderOf c := by
  have ho := orderOf_pow' r hl.ne_zero
  rw [h] at ho
  by_cases hr : l ∣ orderOf r
  · rw [Nat.gcd_eq_right hr] at ho
    rw [ho, Nat.mul_div_cancel' hr]
  · rw [(Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hl).mpr hr)).gcd_eq_one,
      Nat.div_one] at ho
    exact absurd (ho ▸ hc) hr

end Roots

end FPFields
