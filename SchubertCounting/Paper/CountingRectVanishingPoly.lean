module

public import SchubertCounting.Paper.CountingRectVanishing

/-! # The polynomial vanishing bound in `E[x]`

Lemma 7.8 for a left `E`-subspace `V ⊆ E[x]` of polynomials of degree below `D`. The first `D`
coefficients identify the polynomials of degree below `D` with `E^D`, and evaluation at a
central point `x` becomes `c ↦ ∑ⱼ xʲ cⱼ`; the statement then follows from the form on
coefficient vectors.
-/

@[expose] public section

namespace Counting

open Module Polynomial

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {b h l D n : ℕ}

/-- The first `D` coefficients of a polynomial. -/
noncomputable def rectCoeffs (E : Type*) [DivisionRing E] (D : ℕ) : E[X] →ₗ[E] (Fin D → E) :=
  LinearMap.pi fun i => lcoeff E i

/-- Evaluation of a polynomial at the central points `x`, left `E`-linear. -/
noncomputable def rectPolyEval (x : Fin n → k) : E[X] →ₗ[E] (Fin n → E) where
  toFun f j := f.eval (algebraMap k E (x j))
  map_add' f g := by
    funext j
    simp [eval_add]
  map_smul' c f := by
    funext j
    simp [eval_smul]

/-- `V_S` in `E[x]`: the members of `V` vanishing at the points `x`. -/
noncomputable def rectPolyVanish (V : Submodule E E[X]) (x : Fin n → k) : Submodule E E[X] :=
  V ⊓ LinearMap.ker (rectPolyEval x)

/-- Evaluation at a central point of a polynomial of degree below `D` is `∑ⱼ xʲ cⱼ` on its
first `D` coefficients. -/
theorem rectCoeffs_eval (x : k) (f : E[X]) (hf : f ∈ degreeLT E D) :
    f.eval (algebraMap k E x) = foldedEval x (rectCoeffs E D f) := by
  by_cases hf0 : f = 0
  · subst hf0
    simp [foldedEval, rectCoeffs]
  have hn : f.natDegree < D :=
    (natDegree_lt_iff_degree_lt hf0).mpr (mem_degreeLT.mp hf)
  rw [eval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow, ← Algebra.commutes]
  rfl

private theorem rectCoeffs_injOn (W : Submodule E E[X]) (hW : W ≤ degreeLT E D) :
    Function.Injective ((rectCoeffs E D).domRestrict W) := by
  intro f g hfg
  apply Subtype.ext
  ext i
  by_cases hi : i < D
  · exact congrFun hfg ⟨i, hi⟩
  · have hle : (D : WithBot ℕ) ≤ i := by exact_mod_cast not_lt.mp hi
    rw [coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp (hW f.2)).trans_le hle),
      coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp (hW g.2)).trans_le hle)]

/-- The coefficient map preserves the dimension of subspaces of polynomials of degree
below `D`. -/
theorem rectCoeffs_finrank (W : Submodule E E[X]) (hW : W ≤ degreeLT E D) :
    finrank E (W.map (rectCoeffs E D)) = finrank E W := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (rectCoeffs_injOn W hW)

/-- The coefficient map sends `V_S` to the vanishing space of the coefficient vectors. -/
theorem rectPolyVanish_map (V : Submodule E E[X]) (hV : V ≤ degreeLT E D) (x : Fin n → k) :
    (rectPolyVanish V x).map (rectCoeffs E D) = rectVanish (V.map (rectCoeffs E D)) x := by
  ext y
  constructor
  · rintro ⟨f, ⟨hfV, hf0⟩, rfl⟩
    refine ⟨⟨f, hfV, rfl⟩, LinearMap.mem_ker.mpr (funext fun j => ?_)⟩
    have he := congrFun (LinearMap.mem_ker.mp hf0) j
    change foldedEval (x j) (rectCoeffs E D f) = 0
    rw [← rectCoeffs_eval _ f (hV hfV)]
    exact he
  · rintro ⟨⟨f, hfV, rfl⟩, hy⟩
    refine ⟨f, ⟨hfV, LinearMap.mem_ker.mpr (funext fun j => ?_)⟩, rfl⟩
    have he := congrFun (LinearMap.mem_ker.mp hy) j
    change f.eval (algebraMap k E (x j)) = 0
    rw [rectCoeffs_eval _ f (hV hfV)]
    exact he

end Counting
