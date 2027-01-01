module

public import SchubertCounting.Paper.CountingCoeffPathReach
public import SchubertCounting.Paper.CountingRankEvalDomainFactor

/-!
# Restricting an affine system to invariant subspaces

Equal-dimensional source and target subspaces respecting the coefficient matrices give a
square restricted pencil. Its inclusions intertwine every coefficient. Invertibility and
outputs are preserved under this restriction, and path products intertwine the inclusions.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module MulOpposite

variable {E F ι : Type*} [DivisionRing E] {n s : ℕ}

private theorem exists_subspaceColumns (U : Submodule Eᵐᵒᵖ (Fin s → E))
    (hU : finrank Eᵐᵒᵖ U = n) :
    ∃ Q : Matrix (Fin s) (Fin n) E, (∀ x, Q *ᵥ x = 0 → x = 0) ∧
      LinearMap.range (mulVecRight Q) = U := by
  let b := (Module.finBasis Eᵐᵒᵖ U).reindex (finCongr hU)
  let Q : Matrix (Fin s) (Fin n) E := Matrix.of fun i j => (b j : Fin s → E) i
  have hQ (x : Fin n → E) :
      Q *ᵥ x = ((∑ j, op (x j) • b j : U) : Fin s → E) := by
    funext i
    simp [Q, Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine ⟨Q, ?_, le_antisymm ?_ ?_⟩
  · intro x hx
    have he : (∑ j, op (x j) • b j : U) = 0 := Subtype.ext ((hQ x).symm.trans hx)
    have hd := Fintype.linearIndependent_iff.mp b.linearIndependent _ he
    funext j
    exact op_injective (hd j)
  · rintro _ ⟨x, rfl⟩
    rw [mulVecRight_apply, hQ]
    exact Submodule.coe_mem _
  · intro y hy
    refine ⟨fun j => (b.repr ⟨y, hy⟩ j).unop, ?_⟩
    rw [mulVecRight_apply, hQ]
    simp only [op_unop]
    exact congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)

/-- Choose bases of two invariant subspaces and restrict the coefficients to those bases. -/
theorem exists_restricted_pencil (C : F → Matrix (Fin s) (Fin s) E)
    (U V : Submodule Eᵐᵒᵖ (Fin s → E)) (hUV : finrank Eᵐᵒᵖ U = finrank Eᵐᵒᵖ V)
    (hC : ∀ f, U.map (mulVecRight (C f)) ≤ V) :
    let d := finrank Eᵐᵒᵖ U
    ∃ (Q P : Matrix (Fin s) (Fin d) E) (C' : F → Matrix (Fin d) (Fin d) E),
      (∀ x, Q *ᵥ x = 0 → x = 0) ∧ (∀ x, P *ᵥ x = 0 → x = 0) ∧
      LinearMap.range (mulVecRight Q) = U ∧ LinearMap.range (mulVecRight P) = V ∧
      ∀ f, C f * Q = P * C' f := by
  classical
  let d := finrank Eᵐᵒᵖ U
  obtain ⟨Q, hQi, hQU⟩ := exists_subspaceColumns (n := d) U rfl
  obtain ⟨P, hPi, hPV⟩ := exists_subspaceColumns (n := d) V hUV.symm
  have hcol (i : Fin d) : Q.col i ∈ U := by
    rw [← hQU]
    refine ⟨Pi.single i 1, ?_⟩
    funext r
    simp [mulVecRight_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have himg (f : F) (i : Fin d) : C f *ᵥ Q.col i ∈ LinearMap.range (mulVecRight P) := by
    rw [hPV]
    exact hC f ⟨Q.col i, hcol i, rfl⟩
  choose z hz using himg
  refine ⟨Q, P, fun f => Matrix.of fun r i => z f i r, hQi, hPi, hQU, hPV, fun f => ?_⟩
  refine Matrix.ext fun r i => ?_
  exact (congrFun (hz f i) r).symm

/-- An injective source inclusion intertwining a full square with its square restriction proves
the restriction full. -/
theorem restricted_pencil_isUnit {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] {L : Matrix a a E} (hL : IsUnit L)
    {Q P : Matrix a b E} (hQ : ∀ x, Q *ᵥ x = 0 → x = 0)
    {R : Matrix b b E} (hR : L * Q = P * R) : IsUnit R := by
  refine (isUnit_iff_mulVec_eq_zero _).2 fun x hx => hQ _ ?_
  refine (isUnit_iff_mulVec_eq_zero _).mp hL _ ?_
  rw [Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- The inverse of an intertwined pencil maps the included target through the inverse of the
restricted system and the source inclusion. -/
theorem restricted_pencil_inverse {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] {L Li : Matrix a a E} (hL : Li * L = 1)
    {R Ri : Matrix b b E} (hR : R * Ri = 1)
    {Q P : Matrix a b E} (h : L * Q = P * R) :
    Li * P = Q * Ri := by
  calc
    Li * P = Li * P * (R * Ri) := by rw [hR, Matrix.mul_one]
    _ = Li * (P * R) * Ri := by simp only [Matrix.mul_assoc]
    _ = Q * Ri := by rw [← h, ← Matrix.mul_assoc Li, hL, Matrix.one_mul]

/-- Intertwining the coefficients and the inverse copy blocks intertwines every affine path. -/
theorem affinePath_intertwines (C : F → Matrix (Fin s) (Fin s) E)
    (C' : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin s × ι) (Fin s × ι) E) (A' : Matrix (Fin n × ι) (Fin n × ι) E)
    (P Q : Matrix (Fin s) (Fin n) E) (hC : ∀ f, C f * Q = P * C' f)
    (hA : ∀ a b, copyBlock A a b * P = Q * copyBlock A' a b)
    (a b : ι) (es : List (F × ι × ι)) :
    affinePath C A a es b * P = Q * affinePath C' A' a es b := by
  induction es generalizing a with
  | nil => exact hA a b
  | cons e es ih =>
    calc
      _ = copyBlock A a e.2.1 * (C e.1 * (affinePath C A e.2.2 es b * P)) := by
        simp only [affinePath, Matrix.mul_assoc]
      _ = copyBlock A a e.2.1 * (C e.1 * (Q * affinePath C' A' e.2.2 es b)) := by
        rw [ih]
      _ = (copyBlock A a e.2.1 * P) * (C' e.1 * affinePath C' A' e.2.2 es b) := by
        rw [← Matrix.mul_assoc (C e.1), hC]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA]; simp only [affinePath, Matrix.mul_assoc]

end Counting
