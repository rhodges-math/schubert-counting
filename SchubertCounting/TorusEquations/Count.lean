module

public import SchubertCounting.TorusEquations.Monomial
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.BigOperators.Fin
public import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
public import TauCeti.Algebra.BigOperators.Finset.Pairs
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Algebra.BigOperators.Finset.Powerset
public import TauCeti.Algebra.GCDMonoid.Fin2Tuple
public import TauCeti.Data.Fin.PartialProd
public import TauCeti.Data.Fin.PrefixCount
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Finset.Basic
public import TauCeti.Data.Finset.Card
public import TauCeti.Data.Finset.Sort
public import TauCeti.Data.Fintype.Card.Embedding
public import TauCeti.Data.Fintype.Sort
public import TauCeti.Data.Set.PowersetCard
public import TauCeti.Data.SignType.Basic
public import TauCeti.LinearAlgebra.Basis.Exact
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.LinearMap.Range
public import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.LinearAlgebra.Matrix.Divisibility
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Equivalence
public import TauCeti.Logic.Equiv.Basic
public import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The number of solutions of a monomial system on a torus

Let `K` be an algebraically closed field of characteristic zero, `P` an integer `d × d` matrix
with `det P ≠ 0`, and `c ∈ (Kˣ)^d`. The system `x ^ P = c`, that is `∏ j, x j ^ P i j = c i` for
every `i`, has exactly `|det P|` solutions `x ∈ (Kˣ)^d` (`card_monomialMap_eq`).

The proof is the Smith normal form argument. Integer row and column operations give
`L * P * R = diagonal δ` with `L, R` invertible over `ℤ` and all `δ i > 0`. The column
operations are the monomial change of torus coordinates `y = x ^ (R⁻¹)`, and the row operations
replace the equations by invertible monomial combinations of them. The resulting separate power
equations `y i ^ δ i = c' i` have `δ i` solutions each, by the `δ i`-th roots of unity, and
`∏ i, δ i = |det P|`.
-/

@[expose] public section

namespace TorusEquations

open Matrix

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

variable (K) in
/-- In an algebraically closed field of characteristic zero there are exactly `n` roots of unity
of order dividing `n`, for `n > 0`. -/
theorem card_rootsOfUnity_of_isAlgClosed {n : ℕ} (hn : 0 < n) :
    Nat.card (rootsOfUnity n K) = n := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : K) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  exact hζ.card_rootsOfUnity

/-- A power equation `t ^ n = c` with `n > 0` and `c` a unit has exactly `n` solutions in `Kˣ`. -/
theorem card_pow_eq_units {n : ℕ} (hn : 0 < n) (c : Kˣ) :
    Nat.card {t : Kˣ // t ^ n = c} = n := by
  obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_pow_nat_eq (c : K) hn
  have ht0 : t₀ ≠ 0 := by
    rintro rfl
    exact c.ne_zero (by rw [← ht₀, zero_pow hn.ne'])
  set u := Units.mk0 t₀ ht0
  have hu : u ^ n = c := Units.ext (by simp [u, ht₀])
  let e : {t : Kˣ // t ^ n = c} ≃ rootsOfUnity n K :=
    { toFun := fun t => ⟨t * u⁻¹, by rw [mem_rootsOfUnity, mul_pow, t.2, inv_pow, hu,
        mul_inv_cancel]⟩
      invFun := fun ζ => ⟨ζ * u, by rw [mul_pow, (mem_rootsOfUnity _ _).1 ζ.2, one_mul, hu]⟩
      left_inv := fun t => by ext; simp
      right_inv := fun ζ => by ext; simp }
  rw [Nat.card_congr e, card_rootsOfUnity_of_isAlgClosed K hn]

/-- A power equation `t ^ δ = c` with a positive integer exponent `δ` has `δ` solutions
in `Kˣ`. -/
theorem card_zpow_eq_units {δ : ℤ} (hδ : 0 < δ) (c : Kˣ) :
    Nat.card {t : Kˣ // t ^ δ = c} = δ.toNat := by
  have h : δ = ((δ.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hδ.le).symm
  have : {t : Kˣ // t ^ δ = c} = {t : Kˣ // t ^ δ.toNat = c} := by
    congr! 3 with t
    rw [h, zpow_natCast, Int.toNat_natCast]
  rw [this, card_pow_eq_units (by omega) c]

/-- A diagonal system `y i ^ δ i = c i` with all `δ i > 0` has `∏ i, δ i` solutions. -/
theorem card_monomialMap_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ι → ℤ}
    (hδ : ∀ i, 0 < δ i) (c : ι → Kˣ) :
    Nat.card {y : ι → Kˣ // monomialMap (diagonal δ) y = c} = ∏ i, (δ i).toNat := by
  have e : {y : ι → Kˣ // monomialMap (diagonal δ) y = c} ≃
      ((i : ι) → {t : Kˣ // t ^ δ i = c i}) :=
    (Equiv.subtypeEquivRight fun y => by
      rw [funext_iff]
      exact forall_congr' fun i => by rw [monomialMap_diagonal]).trans
      Equiv.subtypePiEquivPi
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_zpow_eq_units (hδ i) (c i)

/-- The determinant of an invertible integer matrix has absolute value one. -/
theorem natAbs_det_GL {ι : Type*} [Fintype ι] [DecidableEq ι] (U : GL ι ℤ) :
    (U : Matrix ι ι ℤ).det.natAbs = 1 := by
  have : IsUnit (U : Matrix ι ι ℤ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.isUnit _
  exact Int.isUnit_iff_natAbs_eq.mp this

/-- **The torus count.** For an integer `d × d` matrix `P` with `det P ≠ 0` and constants
`c ∈ (Kˣ)^d`, the system `x ^ P = c` has exactly `|det P|` solutions in `(Kˣ)^d`. -/
theorem card_monomialMap_eq {d : ℕ} (P : Matrix (Fin d) (Fin d) ℤ) (hP : P.det ≠ 0)
    (c : Fin d → Kˣ) :
    Nat.card {x : Fin d → Kˣ // monomialMap P x = c} = P.det.natAbs := by
  obtain ⟨L, R, δ, hpos, -, hLPR⟩ := exists_smith_normal_form_of_det_ne_zero P hP
  have hR : ∀ x : Fin d → Kˣ,
      monomialMap (R : Matrix (Fin d) (Fin d) ℤ) (monomialMap (↑R⁻¹ : Matrix _ _ ℤ) x) = x :=
    fun x => (monomialEquiv (M := Kˣ) R).apply_symm_apply x
  have e : {x : Fin d → Kˣ // monomialMap P x = c} ≃
      {y : Fin d → Kˣ // monomialMap (diagonal δ) y = monomialMap (L : Matrix _ _ ℤ) c} :=
    (monomialEquiv (M := Kˣ) R⁻¹).toEquiv.subtypeEquiv fun x => by
      change _ ↔ monomialMap (diagonal δ) (monomialMap (↑R⁻¹ : Matrix _ _ ℤ) x) = _
      rw [← hLPR, monomialMap_mul, monomialMap_mul, hR]
      exact (monomialEquiv (M := Kˣ) L).injective.eq_iff.symm
  have hdet : P.det.natAbs = ∏ i, (δ i).toNat := by
    have h := congrArg (fun A : Matrix (Fin d) (Fin d) ℤ => A.det.natAbs) hLPR
    simp only [Matrix.det_mul, Int.natAbs_mul, natAbs_det_GL, one_mul, mul_one,
      Matrix.det_diagonal] at h
    rw [h]
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_natAbs, Nat.cast_prod, abs_of_pos (Finset.prod_pos fun i _ => hpos i)]
    exact Finset.prod_congr rfl fun i _ => (Int.toNat_of_nonneg (hpos i).le).symm
  rw [Nat.card_congr e, card_monomialMap_diagonal hpos, hdet]

end TorusEquations
