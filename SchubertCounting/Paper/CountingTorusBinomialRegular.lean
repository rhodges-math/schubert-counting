module

public import Mathlib.Data.List.OfFn
public import Mathlib.RingTheory.Regular.RegularSequence
public import SchubertCounting.Paper.CountingTorusBinomialLength
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon

/-! # Regularity of the full-rank torus binomial equations -/

@[expose] public section

namespace Counting

open MonoidAlgebra RingTheory.Sequence TorusEquations

variable {k G : Type*} [CommRing k] [CommGroup G]

/-- Subtracting one from an infinite-order monomial gives a nonzerodivisor, since a
finite support cannot be invariant under translation by that exponent. -/
theorem monomial_sub_one_regular (g : G) (hg : Function.Injective fun n : ℕ => g ^ n) :
    IsSMulRegular (MonoidAlgebra k G) (MonoidAlgebra.of k G g - 1) := by
  classical
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro x hx
  have he : MonoidAlgebra.of k G g * x = x := by
    change (MonoidAlgebra.of k G g - 1) * x = 0 at hx
    simpa only [sub_mul, one_mul, sub_eq_zero] using hx
  by_contra hn
  obtain ⟨a, ha⟩ : ∃ a : G, x.coeff a ≠ 0 := by
    by_contra! h
    exact hn (coeff_injective (Finsupp.ext fun a => by simpa using h a))
  have hinv (r : G) : x.coeff (g * r) = x.coeff r := by
    have h := congrArg (fun y : MonoidAlgebra k G => y.coeff (g * r)) he
    change (single g 1 * x).coeff (g * r) = x.coeff (g * r) at h
    simpa only [coeff_single_mul_apply, inv_mul_cancel_left, one_mul] using h.symm
  have hpow (n : ℕ) : x.coeff (g ^ n * a) = x.coeff a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hinv, ih]
  let y (n : ℕ) : x.coeff.support :=
    ⟨g ^ n * a, Finsupp.mem_support_iff.mpr ((hpow n).trans_ne ha)⟩
  let _ : Finite ℕ := Finite.of_injective y fun _ _ h =>
    hg (mul_right_cancel (congrArg Subtype.val h))
  exact not_finite ℕ

private theorem binomialQuotientEquiv_of {ι : Type*} (g : ι → G) (χ : G →* kˣ) (x : G) :
    binomialQuotientEquiv g χ
      (Ideal.Quotient.mk (monomialBinomialIdeal g (χ ∘ g)) (MonoidAlgebra.of k G x)) =
      algebraMap k (MonoidAlgebra k (G ⧸ Subgroup.closure (Set.range g))) (χ x : k) *
        MonoidAlgebra.of k _ (QuotientGroup.mk' _ x) := by
  let H := Subgroup.closure (Set.range g)
  let C := MonoidAlgebra k (G ⧸ H)
  let φ : G →* C := ((algebraMap k C).toMonoidHom.comp ((Units.coeHom k).comp χ)) *
    ((MonoidAlgebra.of k _).comp (QuotientGroup.mk' H))
  change MonoidAlgebra.lift k C G φ (MonoidAlgebra.of k G x) = _
  rw [MonoidAlgebra.lift_of]
  rfl

private theorem binomial_regular_after_prefix {ι : Type*} (g : ι → G) (χ : G →* kˣ) (x : G)
    (hx : Function.Injective fun n : ℕ =>
      (QuotientGroup.mk' (Subgroup.closure (Set.range g)) x) ^ n) :
    IsSMulRegular (MonoidAlgebra k G ⧸ monomialBinomialIdeal g (χ ∘ g))
      (MonoidAlgebra.of k G x - algebraMap k (MonoidAlgebra k G) (χ x : k)) := by
  let I := monomialBinomialIdeal g (χ ∘ g)
  let B := MonoidAlgebra k G ⧸ I
  let H := Subgroup.closure (Set.range g)
  let C := MonoidAlgebra k (G ⧸ H)
  let q := QuotientGroup.mk' H
  let e := binomialQuotientEquiv g χ
  let u := algebraMap k C (χ x : k)
  let v := MonoidAlgebra.of k _ (q x) - 1
  have hUnit : IsUnit u := (χ x).isUnit.map (algebraMap k C)
  have hV : IsSMulRegular C v := monomial_sub_one_regular (q x) hx
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro y hy
  change (Ideal.Quotient.mk I (MonoidAlgebra.of k G x - algebraMap k _ (χ x : k))) * y = 0 at hy
  have hEval : e (Ideal.Quotient.mk I (MonoidAlgebra.of k G x - algebraMap k _ (χ x : k))) =
      u * v := by
    have hCoeff : e (Ideal.Quotient.mk I (algebraMap k (MonoidAlgebra k G) (χ x : k))) = u :=
      e.commutes _
    rw [map_sub, map_sub, binomialQuotientEquiv_of, mul_sub, mul_one, hCoeff]
  have h := congrArg e hy
  rw [map_mul, map_zero, hEval, mul_assoc] at h
  exact e.injective ((isSMulRegular_iff_right_eq_zero_of_smul.mp hV _)
    (hUnit.mul_right_eq_zero.mp h))

variable {F : Type*} [Field F] [IsAlgClosed F] {d : ℕ}

private theorem independent_prefix_powers (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (i : Fin d) (j : Fin i.val → Fin d) (hj : ∀ m, (j m).val = m.val) :
    Function.Injective fun n : ℕ =>
      (QuotientGroup.mk' (Subgroup.closure (Set.range fun m => Multiplicative.ofAdd (A (j m))))
        (Multiplicative.ofAdd (A i))) ^ n := by
  let g := fun m : Fin i.val => Multiplicative.ofAdd (A (j m))
  let H₀ := AddSubgroup.closure (Set.range fun m => A (j m))
  let H := Subgroup.closure (Set.range g)
  let q := QuotientGroup.mk' H
  let x := Multiplicative.ofAdd (A i)
  intro n m hn
  have h : q (x ^ n * (x ^ m)⁻¹) = 1 := by
    change q x ^ n = q x ^ m at hn
    rw [map_mul, map_inv, map_pow, map_pow, hn, mul_inv_cancel]
  have hX : x ^ n * (x ^ m)⁻¹ ∈ H₀.toSubgroup := by
    rw [show H₀.toSubgroup = H from AddSubgroup.toSubgroup_closure _]
    exact (QuotientGroup.eq_one_iff _).mp h
  have hNm : ((n : ℤ) - (m : ℤ)) • A i ∈ Submodule.span ℤ (Set.range fun m => A (j m)) := by
    change ((n : ℤ) - (m : ℤ)) • A i ∈
      (Submodule.span ℤ (Set.range fun a => A (j a))).toAddSubgroup
    rw [Submodule.span_int_eq_addSubgroupClosure, sub_smul, sub_eq_add_neg, natCast_zsmul,
      natCast_zsmul]
    exact hX
  have hIncl : Set.range (fun m => A (j m)) ⊆ A '' (Set.univ \ {i}) := by
    rintro _ ⟨r, rfl⟩
    refine ⟨j r, ⟨Set.mem_univ _, ?_⟩, rfl⟩
    intro he
    have heq : j r = i := he
    exact (Nat.ne_of_lt r.isLt) ((hj r).symm.trans (congrArg Fin.val heq))
  have hz := (Matrix.linearIndependent_rows_of_det_ne_zero hA).eq_zero_of_smul_mem_span
    i _ (Submodule.span_mono hIncl hNm)
  exact_mod_cast sub_eq_zero.mp hz

/-- Ordered Laurent binomial equations with a nonsingular exponent matrix form a regular
sequence in the sense of successive nonzerodivisors, in every characteristic. -/
theorem torus_binomial_weaklyRegular (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (b : Fin d → Fˣ) :
    IsWeaklyRegular (MonoidAlgebra F (Multiplicative (Fin d → ℤ)))
      (List.ofFn fun i => MonoidAlgebra.of F _ (Multiplicative.ofAdd (A i)) -
        algebraMap F _ (b i : F)) := by
  classical
  let G := Multiplicative (Fin d → ℤ)
  let S := MonoidAlgebra F G
  let g (i : Fin d) : G := Multiplicative.ofAdd (A i)
  let f (i : Fin d) : S := MonoidAlgebra.of F G (g i) - algebraMap F S (b i : F)
  obtain ⟨t, ht⟩ := monomialMap_surjective_of_det A hA b
  let χ := torusExponentChar t
  have hχ (i : Fin d) : χ (g i) = b i := congrFun ht i
  change IsWeaklyRegular S (List.ofFn f)
  apply (isWeaklyRegular_iff_fin _ _).mpr
  intro i
  have hi : i.val < d := by simpa using i.isLt
  let l : Fin d := ⟨i.val, hi⟩
  let j (m : Fin i.val) : Fin d := ⟨m.val, m.isLt.trans hi⟩
  have hTake : (List.ofFn f).take i.val = List.ofFn (f ∘ j) := by
    apply List.ext_getElem <;> simp [j, Nat.min_eq_left hi.le]
  let I := monomialBinomialIdeal (g ∘ j) (χ ∘ (g ∘ j))
  have hI : Ideal.ofList (List.ofFn (f ∘ j)) = I := by
    change Ideal.span _ = Ideal.span _
    congr 1
    have he : f ∘ j = fun m => MonoidAlgebra.of F G ((g ∘ j) m) -
        algebraMap F S ((χ ∘ (g ∘ j)) m : F) := by
      funext m
      simp only [f, Function.comp_apply, hχ]
    ext p
    change p ∈ List.ofFn (f ∘ j) ↔ p ∈ Set.range _
    rw [List.mem_ofFn', he]
  have hElem : (List.ofFn f).get i = f l := by simp [l]
  have hBefore : (Ideal.ofList ((List.ofFn f).take i.val) • (⊤ : Submodule S S)) = I := by
    rw [hTake, hI, Ideal.smul_eq_mul, Ideal.mul_top]
  change IsSMulRegular (S ⧸ (Ideal.ofList ((List.ofFn f).take i.val) •
    (⊤ : Submodule S S))) ((List.ofFn f).get i)
  rw [hBefore, hElem]
  have hReg := binomial_regular_after_prefix (g ∘ j) χ (g l)
    (independent_prefix_powers A hA l j (fun _ => rfl))
  simpa only [f, hχ] using hReg

end Counting
