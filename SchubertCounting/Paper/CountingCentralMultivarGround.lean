module

public import SchubertCounting.Paper.CountingCentralMultivarOre
public import SchubertCounting.SkewFields.FreeExtensionBasis

/-! # Ground-field realization of the two-group central fractions

The extended two-group field over the central rational functions contains
the central fraction ring of the original two-group field. Independence of
the ground-field monomials over the original field survives the extension
of free letters, so this realization is injective.
-/

@[expose] public section

namespace Counting.CentralMultivar

open SkewFields Multiplicative

noncomputable section

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] {g r : ℕ}

local notation "E" => (ι →₀ ℕ)
local notation "K" => Frac k ι
local notation "D" => TwoGroupField k (Fin g) (Fin r)
local notation "F" => TwoGroupField K (Fin g) (Fin r)

/-- The two-group field over `k` is a division ring. -/
local instance groundBaseDivisionRing : DivisionRing D :=
  Subfield.toDivisionRing (TwoGroupField k (Fin g) (Fin r))

/-- The two-group field over the central rational functions is a division ring. -/
local instance groundFracDivisionRing : DivisionRing F :=
  Subfield.toDivisionRing (TwoGroupField K (Fin g) (Fin r))

/-- The ground constants in the central rational function field. -/
def groundConst : k →+* K :=
  algebraMap k K

/-- A ground constant is the constant polynomial `c`. -/
@[simp] theorem groundConst_apply (c : k) : groundConst (ι := ι) c =
    ofPoly (AddMonoidAlgebra.single 0 c) := rfl

/-- The monomial with coefficient one, viewed in the central rational function field. -/
def groundMonomial (e : E) : K :=
  ofPoly (AddMonoidAlgebra.single e 1)

/-- The monomials with coefficient one, as a multiplicative map into the central rational function
field. -/
def groundMonomials : Multiplicative E →* K :=
  ofPoly.toMonoidHom.comp (AddMonoidAlgebra.of k E)

private theorem groundMonomial_smul (c : k) (e : E) :
    c • (groundMonomial e : K) = ofPoly (AddMonoidAlgebra.single e c) := by
  rw [Algebra.smul_def]
  change ofPoly (AddMonoidAlgebra.single 0 c) * ofPoly (AddMonoidAlgebra.single e 1) = _
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

private theorem groundMonomials_independent {J : Type*} [Fintype J] (e : J ↪ E) :
    LinearIndependent k (fun j => (groundMonomial (e j) : K)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  simp only [groundMonomial_smul, ← map_sum] at ha
  have h : ∑ i, AddMonoidAlgebra.single (e i) (a i) = (0 : Polys k ι) :=
    ofPoly_injective (ha.trans ofPoly.map_zero.symm)
  let atJ : Polys k ι →+ k :=
    { toFun := fun p => p.coeff (e j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hj := congrArg atJ h
  rw [map_sum, map_zero] at hj
  change (∑ i, (AddMonoidAlgebra.single (e i) (a i) : Polys k ι).coeff (e j)) = 0 at hj
  rw [Finset.sum_eq_single j] at hj
  · simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using hj
  · intro i _ hne
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h => hne (e.injective h.symm))]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

/-- Extend the scalars of the original two-group field to the central rational functions. -/
def groundExtension : D →+* F :=
  TwoGroupField.extend groundConst

/-- Evaluate polynomials over the two-group field with their central variables in the
extended ground field. -/
def groundPolynomial : Polys D ι →+* F :=
  AddMonoidAlgebra.liftNCRingHom
    groundExtension (TwoGroupField.const.toMonoidHom.comp groundMonomials)
    (fun x e => (TwoGroupField.const_central (groundMonomials e) (groundExtension x)).symm)

/-- The evaluation of a monomial `x X^e` is the ground monomial `X^e` times the extended
coefficient `x`. -/
theorem groundPolynomial_single (e : E) (x : D) :
    groundPolynomial (AddMonoidAlgebra.single e x) =
      TwoGroupField.const (groundMonomial e : K) * groundExtension x := by
  have h := AddMonoidAlgebra.liftNCRingHom_single
    (groundExtension (k := k) (ι := ι) (g := g) (r := r))
    (TwoGroupField.const.toMonoidHom.comp groundMonomials)
    (fun x e => (TwoGroupField.const_central (groundMonomials e) (groundExtension x)).symm) e x
  change groundPolynomial (AddMonoidAlgebra.single e x) =
    groundExtension x * TwoGroupField.const (groundMonomial e : K) at h
  exact h.trans (TwoGroupField.const_central (groundMonomial e : K) (groundExtension x)).symm.eq

private theorem groundPolynomial_expand (p : Polys D ι) :
    groundPolynomial p = ∑ j : ↥p.coeff.support,
      TwoGroupField.const (groundMonomial (j : E) : K) * groundExtension (p.coeff j) := by
  classical
  let f (j : E) : F := TwoGroupField.const (groundMonomial j : K) * groundExtension (p.coeff j)
  change groundPolynomial p = ∑ j : ↥p.coeff.support, f j
  have hp : ∑ j ∈ p.coeff.support, AddMonoidAlgebra.single j (p.coeff j) = p :=
    AddMonoidAlgebra.sum_coeff_single _
  calc
    groundPolynomial p =
        ∑ j ∈ p.coeff.support, groundPolynomial (AddMonoidAlgebra.single j (p.coeff j)) := by
      rw [← map_sum, hp]
    _ = ∑ j ∈ p.coeff.support, f j :=
      Finset.sum_congr rfl fun j _ => groundPolynomial_single j (p.coeff j)
    _ = ∑ j : ↥p.coeff.support, f j := (Finset.sum_coe_sort p.coeff.support f).symm

private theorem eq_zero_of_groundPolynomial_eq_zero (p : Polys D ι)
    (hp : (groundPolynomial p : F) = 0) : p = 0 := by
  classical
  let J := ↥p.coeff.support
  let e : J ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  let x (j : J) : D := p.coeff j.val
  have hsum : ∑ j : J, (TwoGroupField.const (groundMonomial (e j) : K) : F) *
      groundExtension (x j) = 0 := (groundPolynomial_expand p).symm.trans hp
  have hi : LinearIndependent k (fun j : J => (groundMonomial (e j) : K)) :=
    groundMonomials_independent e
  have hzero (j : J) : x j = 0 :=
    TwoGroupField.const_rightIndependent (k := k) hi x hsum j
  exact AddMonoidAlgebra.ext (Finsupp.ext fun d => by
    by_cases hd : d ∈ p.coeff.support
    · exact hzero ⟨d, hd⟩
    · exact Finsupp.notMem_support_iff.mp hd)

/-- The central-polynomial embedding is injective by independence of distinct monomials. -/
theorem groundPolynomial_injective :
    Function.Injective (groundPolynomial : Polys D ι →+* F) :=
  (injective_iff_map_eq_zero (groundPolynomial : Polys D ι →+* F)).2
    eq_zero_of_groundPolynomial_eq_zero

/-- The full division ring obtained by adjoining central variables embeds in a two-group
field whose ground field is the central rational function field. -/
def groundFraction : Frac D ι →+* F := by
  let f : Polys D ι →+* F := groundPolynomial
  refine lift f fun p hp => isUnit_iff_ne_zero.2 ?_
  exact (map_ne_zero_iff f groundPolynomial_injective).2 hp

/-- On polynomials the embedding of fractions is the polynomial evaluation. -/
@[simp] theorem groundFraction_ofPoly (p : Polys D ι) :
    groundFraction (ofPoly p) = groundPolynomial p := lift_ofPoly _ _ _

end

end Counting.CentralMultivar
