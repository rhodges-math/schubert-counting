module

public import SchubertCounting.Paper.CountingRankOptExist

/-!
# Adapted bases and lifted lattices (for the optimum formula)

Enlarge `V` by adjoining `π⁻¹` times lifts of a basis of `L` in `V`, and enlarge `R` in the same
way using `W`. The two volume exponents decrease by `dim L` and `dim W`, respectively, as is
seen by completing each lifted list to a lattice basis.

* `exists_adapted`: an invertible `T` over `D` whose columns in `J` (`|J| = dim L`) span `L`;
* `rankLiftMat T`: the constant lift of `T`, a unit over `𝒪` when `T` is invertible;
* `exists_enlarge`: for integral `Ã_f` with reductions `Ā_f`, a subspace `L` and
  `W = ∑_f Ā_f L`, there are changes of lattice basis of orders `-dim L` and `-dim W` keeping
  every `Ã_f` integral.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- **A basis adapted to a subspace**: an invertible `T` and a set `J` of `dim L` columns, lying
in `L`, such that every vector of `L` is `T u` with `u` supported on `J`. -/
theorem exists_adapted (L : Submodule Dᵐᵒᵖ (Fin s → D)) :
    ∃ (T : Matrix (Fin s) (Fin s) D) (J : Finset (Fin s)), IsUnit T ∧
      J.card = finrank Dᵐᵒᵖ L ∧ (∀ j ∈ J, (fun i => T i j) ∈ L) ∧
      ∀ x ∈ L, ∃ u : Fin s → D, (∀ j ∉ J, u j = 0) ∧ x = T *ᵥ u := by
  classical
  obtain ⟨Lc, hc⟩ := L.exists_isCompl
  let B : Basis (Fin (finrank Dᵐᵒᵖ L) ⊕ Fin (finrank Dᵐᵒᵖ Lc)) Dᵐᵒᵖ (Fin s → D) :=
    ((Module.finBasis Dᵐᵒᵖ L).prod (Module.finBasis Dᵐᵒᵖ Lc)).map
      (Submodule.prodEquivOfIsCompl L Lc hc)
  have hcard : Fintype.card (Fin (finrank Dᵐᵒᵖ L) ⊕ Fin (finrank Dᵐᵒᵖ Lc)) =
      Fintype.card (Fin s) :=
    (Module.finrank_eq_card_basis B).symm.trans finrank_columns
  let e := Fintype.equivOfCardEq hcard
  let T : Matrix (Fin s) (Fin s) D := fun i j => B (e.symm j) i
  let J : Finset (Fin s) :=
    Finset.univ.map ⟨fun a => e (Sum.inl a), e.injective.comp Sum.inl_injective⟩
  have hT : ∀ u : Fin s → D, T *ᵥ u = ∑ y, MulOpposite.op (u (e y)) • B y := by
    intro u
    funext i
    simp only [Matrix.mulVec, dotProduct, T, Finset.sum_apply, Pi.smul_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
  have hBl : ∀ a, B (Sum.inl a) = ((Module.finBasis Dᵐᵒᵖ L a : L) : Fin s → D) := by
    intro a
    simp [B, Basis.prod_apply]
  have hrepr : ∀ x ∈ L, ∀ c, B.repr x (Sum.inr c) = 0 := by
    intro x hx c
    have := Submodule.prodEquivOfIsCompl_symm_apply_left (h := hc) (x := ⟨x, hx⟩)
    simp only at this
    simp [B, Basis.map_repr, this]
  refine ⟨T, J, ?_, by simp [J], ?_, ?_⟩
  · refine (isUnit_iff_mulVec_eq_zero T).mpr fun u hu => ?_
    rw [hT] at hu
    have h := Fintype.linearIndependent_iff.mp B.linearIndependent _ hu
    funext j
    have h2 := h (e.symm j)
    simp only [Equiv.apply_symm_apply, MulOpposite.op_eq_zero_iff] at h2
    exact h2
  · intro j hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hj
    change (fun i => B (e.symm (e (Sum.inl a))) i) ∈ L
    simp only [Equiv.symm_apply_apply, hBl]
    exact Submodule.coe_mem _
  · intro x hx
    refine ⟨fun j => (B.repr x (e.symm j)).unop, fun j hj => ?_, ?_⟩
    · rcases h : e.symm j with a | c
      · exact absurd (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, by
          simp only [Function.Embedding.coeFn_mk, ← h, Equiv.apply_symm_apply]⟩) hj
      · show MulOpposite.unop (B.repr x (e.symm j)) = 0
        rw [h, hrepr x hx c, MulOpposite.unop_zero]
    · rw [hT]
      conv_lhs => rw [← B.sum_repr x]
      simp only [Equiv.symm_apply_apply, MulOpposite.op_unop]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The constant lift of a matrix over `D` to `D((π))`. -/
noncomputable def rankLiftMat {m l : Type*} (T : Matrix m l D) : Matrix m l (Laur D) :=
  T.map MNSeries.C

omit [Fintype n] [DecidableEq n] in
/-- Constant lifts are integral. -/
theorem isIntMat_liftMat {m l : Type*} (T : Matrix m l D) : IsIntMat (rankLiftMat T) :=
  fun _ _ => isIntL_C _

omit [Fintype n] [DecidableEq n] in
/-- The reduction of a constant lift is the matrix itself. -/
theorem redMat_liftMat {m l : Type*} (T : Matrix m l D) : redMat (rankLiftMat T) = T :=
  Matrix.ext fun _ _ => redL_C _

/-- **The lift of an invertible matrix is a unit over `𝒪`.** -/
theorem isIntUnit_liftMat {T Ti : Matrix n n D} (h1 : T * Ti = 1) (h2 : Ti * T = 1) :
    IsIntUnit (rankLiftMat T) :=
  ⟨isIntMat_liftMat T, rankLiftMat Ti, isIntMat_liftMat Ti,
    by rw [rankLiftMat, rankLiftMat, ← Matrix.map_mul, h1,
      Matrix.map_one _ (map_zero _) (map_one _)],
    by rw [rankLiftMat, rankLiftMat, ← Matrix.map_mul, h2,
      Matrix.map_one _ (map_zero _) (map_one _)]⟩

/-- `diag(π^{-[j ∈ J]})`. -/
noncomputable def dropDiag (J : Finset n) (c : ℤ) : Matrix n n (Laur D) :=
  diagonal fun j => piPow (if j ∈ J then c else 0)

/-- `orddet diag(π^{-[j ∈ J]}) = -|J|`. -/
theorem isOrdDet_dropDiag (J : Finset n) :
    IsOrdDet (dropDiag (D := D) J (-1)) (-J.card) := by
  refine ⟨1, 1, fun j => if j ∈ J then -1 else 0, isIntUnit_one, isIntUnit_one, by
    rw [Matrix.one_mul, Matrix.mul_one]; rfl, ?_⟩
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one]

/-- `diag(π^{[j ∈ J]}) diag(π^{-[j ∈ J]}) = 1`. -/
theorem dropDiag_mul (J : Finset n) :
    dropDiag (D := D) J 1 * dropDiag J (-1) = 1 := by
  rw [dropDiag, dropDiag, diag_piPow_mul]
  convert diagonal_one (n := n) (α := Laur D) using 2
  funext j
  split_ifs <;> simp [piPow_zero]

/-- An integral series with zero reduction stays integral after division by `π`. -/
theorem isIntL_mul_piPow_neg_one {x : Laur D} (hx : IsIntL x) (h0 : redL x = 0) :
    IsIntL (x * piPow (-1)) := fun a ha => by
  rw [coeffL_mul_piPow]
  rcases lt_or_eq_of_le (show a + 1 ≤ 0 by omega) with h | h
  · exact hx _ (by omega)
  · rw [show a - -1 = 0 by omega]
    exact h0

end Counting
