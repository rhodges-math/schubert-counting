module

public import SchubertCounting.Paper.CountingValueLatticeCharacters
public import SchubertCounting.Paper.CountingResidueLaurent

/-! # Tuples of homogeneous residue roots and exponent characters -/

@[expose] public section

namespace Counting

open MonoidAlgebra MvPolynomial TorusEquations

variable {n d : ℕ} {k : Type*} [Field k]

private theorem aeval_monomial_torusExponent (x : Fin d → kˣ) (e : Fin d →₀ ℕ) (c : k) :
    aeval (fun i => (x i : k)) (monomial e c) =
      c * (torusExponentChar x (Multiplicative.ofAdd (ordinaryLaurentExponent e)) : kˣ) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  change c * (∏ j, (x j : k) ^ e j) = c * ↑(∏ j, x j ^ (e j : ℤ))
  simp only [zpow_natCast, Units.coe_prod, Units.val_pow_eq_pow_val]

private theorem eval_binomials_iff_exponentKernel (L : Label n d)
    (E : Fin d → MvPolynomial (Fin d) k) (lo hi : Fin d → Fin d →₀ ℕ)
    (hTerms : ∀ i, E i = monomial (lo i) 1 - monomial (hi i) 1)
    (hExp : ∀ i, ordinaryLaurentExponent (hi i) = ordinaryLaurentExponent (lo i) +
      L.exponentMatrix i)
    (x : Fin d → kˣ) :
    (∀ i, aeval (fun j => (x j : k)) (E i) = 0) ↔ x ∈ Label.ExponentKernel L k := by
  let f := torusExponentChar x
  have hEq (i : Fin d) :
      aeval (fun j => (x j : k)) (E i) = 0 ↔ monomialMap L.exponentMatrix x i = 1 := by
    have h (i : Fin d) : Multiplicative.ofAdd (ordinaryLaurentExponent (hi i)) =
        Multiplicative.ofAdd (ordinaryLaurentExponent (lo i)) *
          Multiplicative.ofAdd (L.exponentMatrix i) := by
      rw [hExp]
      rfl
    rw [hTerms, map_sub, sub_eq_zero, aeval_monomial_torusExponent, aeval_monomial_torusExponent,
      one_mul, one_mul, h, map_mul, Units.val_mul]
    change (f _ : k) = (f _ : k) * ((monomialMap L.exponentMatrix x i : kˣ) : k) ↔ _
    constructor
    · intro he
      apply Units.ext
      exact mul_left_cancel₀ (f _).ne_zero (he.symm.trans (mul_one _).symm)
    · intro he
      rw [he, Units.val_one, mul_one]
  change (∀ i, aeval (fun j => (x j : k)) (E i) = 0) ↔ x ∈ (monomialHom L.exponentMatrix).ker
  rw [MonoidHom.mem_ker]
  exact ⟨fun h => funext fun i => (hEq i).mp (h i), fun h i => (hEq i).mpr (congrFun h i)⟩

/-- The homogeneous normalized residue equations give exactly the exponent kernel. -/
theorem exists_homogeneous_residue_equiv (L : Label n d)
    (E : Fin d → MvPolynomial (Fin d) k) (lo hi : Fin d → Fin d →₀ ℕ)
    (hTerms : ∀ i, E i = monomial (lo i) 1 - monomial (hi i) 1)
    (hExp : ∀ i, ordinaryLaurentExponent (hi i) = ordinaryLaurentExponent (lo i) +
      L.exponentMatrix i) :
    let X := {x : {x : Fin d → k // ∀ i, IsUnit (x i)} // ∀ i, aeval x.val (E i) = 0}
    ∃ e : X ≃ Label.ExponentKernel L k, ∀ x i, ((e x).val i : k) = x.val.val i := by
  intro X
  let toTuple (x : X) (i : Fin d) := (x.val.property i).unit
  have hTuple (x : X) : (fun i => (toTuple x i : k)) = x.val.val :=
    funext fun i => (x.val.property i).unit_spec
  let toPoint (x : X) : Label.ExponentKernel L k :=
    ⟨toTuple x, (eval_binomials_iff_exponentKernel L E lo hi hTerms hExp _).mp
      (by rw [hTuple]; exact x.property)⟩
  let fromPoint (x : Label.ExponentKernel L k) : X :=
    ⟨⟨fun i => x.val i, fun i => (x.val i).isUnit⟩,
      (eval_binomials_iff_exponentKernel L E lo hi hTerms hExp _).mpr x.property⟩
  refine ⟨⟨toPoint, fromPoint, ?_, ?_⟩, fun x i => congrFun (hTuple x) i⟩
  · intro x
    exact Subtype.ext (Subtype.ext (hTuple x))
  · intro x
    exact Subtype.ext (funext fun i => Units.ext (congrFun (hTuple (fromPoint x)) i))

end Counting
