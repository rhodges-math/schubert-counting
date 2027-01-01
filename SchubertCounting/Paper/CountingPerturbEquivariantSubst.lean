module

public import SchubertCounting.Paper.CountingPerturbEquivariantWeyl
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.FractionRing

/-! # The generic substitution into the cyclic algebra

Each matrix `b_j` of indeterminates is replaced by a combination
`Σ_{a,b} c_{jab} P^a Q^b` of the basis of the cyclic algebra with new independent central
coefficients `c_{jab}`. In the Hahn model, `P^a Q^b` is the monomial `t^{(a,b)}` with matrix
coefficient the Weyl monomial `D^a S^b`. The entries of the substituted matrices are then
generic: the substitution `Counting.weylSubst` of the entries of `b` is injective
(`Counting.weylSubst_injective`). It factors through

* the invertible linear change `Counting.weylCoord` from matrix entries to Weyl coordinates
  (Fourier inversion, `Counting.weylCoordInv_comp`), and
* the embedding `y ↦ y t^{w(y)}` (`Counting.weightEmbed`), injective because distinct monomials
  stay distinct in the coefficient at their weight (`Counting.coeff_weightEmbed_weight`).
-/

@[expose] public section

namespace Counting

open HahnSeries MvPolynomial FreeField.QuantumMatrices

noncomputable section

section Embed

variable {k τ Γ : Type*} [Field k] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The weight `Σ_y m(y) w(y)` of a monomial `m` for weights `w` of the variables. -/
def monoWeight (w : τ → Γ) (m : τ →₀ ℕ) : Γ := m.sum fun y n => n • w y

/-- A finite product of monomials of Hahn series is a monomial. -/
theorem prod_single_eq {R : Type*} [CommRing R] (s : Finset τ) (g : τ → Γ) (r : τ → R) :
    ∏ y ∈ s, single (g y) (r y) = single (∑ y ∈ s, g y) (∏ y ∈ s, r y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
    rw [Finset.prod_insert hy, Finset.prod_insert hy, Finset.sum_insert hy, ih, single_mul_single]

variable (k) in
/-- The embedding `y ↦ y t^{w(y)}` of polynomials into Hahn series with polynomial coefficients. -/
def weightEmbed (w : τ → Γ) : MvPolynomial τ k →ₐ[k] HahnSeries Γ (MvPolynomial τ k) :=
  aeval fun y => single (w y) (X y)

/-- A monomial goes to the same monomial placed at its weight. -/
theorem weightEmbed_monomial (w : τ → Γ) (m : τ →₀ ℕ) (c : k) :
    weightEmbed k w (monomial m c) = single (monoWeight w m) (monomial m c) := by
  rw [weightEmbed, aeval_monomial, monomial_eq, Finsupp.prod, Finsupp.prod]
  simp_rw [single_pow]
  rw [prod_single_eq, HahnSeries.algebraMap_apply, MvPolynomial.algebraMap_eq, HahnSeries.C_apply,
    single_mul_single, zero_add]
  rfl

/-- The coefficient of `m` in the coefficient at the weight of `m` recovers the coefficient. -/
theorem coeff_weightEmbed_weight (w : τ → Γ) (P : MvPolynomial τ k) (m : τ →₀ ℕ) :
    ((weightEmbed k w P).coeff (monoWeight w m)).coeff m = P.coeff m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, HahnSeries.coeff_sum, MvPolynomial.coeff_sum]
  simp_rw [weightEmbed_monomial, HahnSeries.coeff_single]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      split_ifs <;> simp [coeff_monomial, Ne.symm hm']
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero, eq_comm, ← MvPolynomial.notMem_support_iff]
    · exact hm
    · intro m' hm'
      have hne : m' ≠ m := fun h => hm (h ▸ hm')
      split_ifs <;> simp [coeff_monomial, hne.symm]

/-- The weighted embedding is injective. -/
theorem weightEmbed_injective (w : τ → Γ) : Function.Injective (weightEmbed k w) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext m
  rw [← coeff_weightEmbed_weight w P m, hP]
  simp

/-- Applying an injective map to the coefficients of Hahn series is injective. -/
theorem mapCoeff_injective {R S : Type*} [Ring R] [Ring S] {φ : R →+* S}
    (hφ : Function.Injective φ) :
    Function.Injective (FreeField.HahnMatrix.mapCoeff (Γ := Γ) φ) := by
  intro x y h
  ext g
  apply hφ
  exact congrArg (fun z : HahnSeries Γ S => z.coeff g) h

end Embed

section Coord

/-- Exchange of two pairs of finite sums. -/
theorem sum_comm_four {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e :=
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ a, ∑ c, ∑ b, ∑ e, f a b c e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ e, ∑ b, f a b c e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, f a b c e := Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {k : Type*} [Field k] [CharZero k] {d : ℕ} [NeZero d] (χ : AddChar (ZMod d) k)
variable {J ι : Type*} [Fintype ι] (e : ι ≃ ZMod d)

/-- The Weyl coordinates `b_{j,il} ↦ Σ_{a,b} (D^a S^b)_{e(i),e(l)} y_{j,a,b}` of the entries of
the matrices `b_j`. -/
def weylCoord :
    MvPolynomial (J × ι × ι) k →ₐ[k] MvPolynomial (J × ZMod d × ZMod d) k :=
  aeval fun y => ∑ a, ∑ b, C (weyl χ a b (e y.2.1) (e y.2.2)) * X (y.1, a, b)

/-- The inverse change of coordinates, by the Fourier coefficients of the matrix units. -/
def weylCoordInv :
    MvPolynomial (J × ZMod d × ZMod d) k →ₐ[k] MvPolynomial (J × ι × ι) k :=
  aeval fun y => ∑ i, ∑ l,
    C (fourierCoeff χ (Matrix.single (e i) (e l) (1 : k)) y.2.1 y.2.2) * X (y.1, i, l)

variable {χ}

/-- Fourier inversion at one entry. -/
theorem sum_weyl_fourierCoeff (hχ : χ.IsPrimitive) (R : Matrix (ZMod d) (ZMod d) k)
    (x y : ZMod d) : ∑ a, ∑ b, weyl χ a b x y * fourierCoeff χ R a b = R x y := by
  conv_rhs => rw [← fourier_reconstruction χ hχ R]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The Weyl coordinates are an invertible change of variables. -/
theorem weylCoordInv_comp (hχ : χ.IsPrimitive) :
    (weylCoordInv χ e).comp (weylCoord (J := J) χ e) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  rintro ⟨j, i, l⟩
  simp only [AlgHom.comp_apply, weylCoord, weylCoordInv, aeval_X, map_sum, map_mul, aeval_C,
    algebraMap_eq, AlgHom.id_apply]
  simp only [Finset.mul_sum, ← mul_assoc, ← C_mul]
  rw [sum_comm_four]
  simp_rw [← Finset.sum_mul, ← map_sum, sum_weyl_fourierCoeff hχ]
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single l]
  · simp
  · intro l' hl'
    rw [Matrix.single_apply_of_ne _ _ _ _ _ fun h => hl' (e.injective h.2), map_zero, zero_mul]
  · intro i' hi'
    refine Finset.sum_eq_zero fun l' _ => ?_
    rw [Matrix.single_apply_of_ne _ _ _ _ _ fun h => hi' (e.injective h.1), map_zero, zero_mul]

/-- The Weyl coordinates are injective. -/
theorem weylCoord_injective (hχ : χ.IsPrimitive) :
    Function.Injective (weylCoord (J := J) χ e) := by
  intro P Q h
  have := congrArg (weylCoordInv χ e) h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, weylCoordInv_comp e hχ] at this

end Coord

end

end Counting
