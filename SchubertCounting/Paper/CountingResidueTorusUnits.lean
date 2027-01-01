module

public import SchubertCounting.Paper.CountingTorusBinomialRegular

/-! # Unit factors in the reduced Laurent equations -/

@[expose] public section

namespace Counting

open MonoidAlgebra RingTheory.Sequence

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Multiplying finitely many generators by units preserves the generated ideal. -/
theorem ofList_ofFn_unit_mul (f : Fin n → R) (u : Fin n → Rˣ) :
    Ideal.ofList (List.ofFn fun i => (u i : R) * f i) = Ideal.ofList (List.ofFn f) := by
  refine le_antisymm ?_ ?_
  · apply Ideal.span_le.mpr
    intro r hr
    change r ∈ List.ofFn _ at hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · apply Ideal.span_le.mpr
    intro r hr
    change r ∈ List.ofFn f at hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    have h : (u i : R) * f i ∈ Ideal.ofList (List.ofFn fun i => (u i : R) * f i) :=
      Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have he := Ideal.mul_mem_left _ (↑(u i)⁻¹) h
    rwa [← mul_assoc, Units.inv_mul, one_mul] at he

/-- Multiplying each equation by a unit preserves regularity of the sequence. -/
theorem isWeaklyRegular_ofFn_unit_mul (f : Fin n → R) (u : Fin n → Rˣ)
    (h : IsWeaklyRegular R (List.ofFn f)) :
    IsWeaklyRegular R (List.ofFn fun i => (u i : R) * f i) := by
  let g := fun i => (u i : R) * f i
  change IsWeaklyRegular R (List.ofFn g)
  apply (isWeaklyRegular_iff_fin _ _).mpr
  intro i
  have hi : i.val < n := by simpa using i.isLt
  let l : Fin n := ⟨i.val, hi⟩
  let j (m : Fin i.val) : Fin n := ⟨m.val, m.isLt.trans hi⟩
  let j₀ : Fin (List.ofFn f).length := ⟨i.val, by simpa using hi⟩
  have hTake (a : Fin n → R) : (List.ofFn a).take i.val = List.ofFn (a ∘ j) := by
    apply List.ext_getElem <;> simp [j, Nat.min_eq_left hi.le]
  have hIdeal : Ideal.ofList ((List.ofFn g).take i.val) =
      Ideal.ofList ((List.ofFn f).take i.val) := by
    rw [hTake g, hTake f]
    exact ofList_ofFn_unit_mul (f ∘ j) (u ∘ j)
  have hf : IsSMulRegular (R ⧸ (Ideal.ofList ((List.ofFn f).take i.val) •
      (⊤ : Submodule R R))) (f l) := by
    have hElem : (List.ofFn f).get j₀ = f l := by simp [j₀, l]
    exact hElem ▸ (isWeaklyRegular_iff_fin _ _).mp h j₀
  have hElem : (List.ofFn g).get i = (u l : R) * f l := by simp [g, l]
  change IsSMulRegular (R ⧸ (Ideal.ofList ((List.ofFn g).take i.val) •
    (⊤ : Submodule R R))) ((List.ofFn g).get i)
  rw [hIdeal, hElem]
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro z hz
  apply (isSMulRegular_iff_right_eq_zero_of_smul.mp hf _)
  have he := congrArg (fun x => (↑(u l)⁻¹ : R) • x) hz
  simpa only [← mul_smul, ← mul_assoc, Units.inv_mul, one_mul, smul_zero] using he

variable {G : Type*} [CommGroup G]

/-- A Laurent equation with a monomial on both sides differs from its rearranged
binomial equation by a unit. -/
theorem laurent_binomial_unit_factor (d a : G) (b : Rˣ) :
    ∃ u : (MonoidAlgebra R G)ˣ,
      single d 1 - single (d * a) (b : R) =
        (u : MonoidAlgebra R G) *
          (MonoidAlgebra.of R G a - algebraMap R (MonoidAlgebra R G) (↑b⁻¹ : R)) := by
  let U := (Units.map (algebraMap R (MonoidAlgebra R G)).toMonoidHom b) *
    (MonoidAlgebra.of R G).toHomUnits d
  refine ⟨-U, ?_⟩
  have hval : (U : MonoidAlgebra R G) = single d (b : R) := by
    change (single 1 (b : R)) * single d 1 = single d (b : R)
    rw [single_mul_single, one_mul, mul_one]
  rw [Units.val_neg, hval, neg_mul, mul_sub]
  change _ = -(single d (b : R) * single a 1 - single d (b : R) * single 1 (↑b⁻¹ : R))
  rw [single_mul_single, single_mul_single, mul_one, mul_one, Units.mul_inv]
  exact (neg_sub (single (d * a) (b : R)) (single d (1 : R))).symm

variable {d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]

/-- The residual two-term equations of a label form a regular sequence once the
differences of their exponent vectors form a nonsingular integer matrix. -/
theorem torus_binomial_unit_scaled_regular (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (c : Fin d → Multiplicative (Fin d → ℤ)) (u : Fin d → kˣ) :
    IsWeaklyRegular (MonoidAlgebra k (Multiplicative (Fin d → ℤ)))
      (List.ofFn fun i => single (c i) 1 -
        single (c i * Multiplicative.ofAdd (A i)) (u i : k)) := by
  classical
  choose b hb using fun i => laurent_binomial_unit_factor (c i) (Multiplicative.ofAdd (A i)) (u i)
  simp_rw [hb]
  exact isWeaklyRegular_ofFn_unit_mul _ b (torus_binomial_weaklyRegular A hA fun i => (u i)⁻¹)

omit [IsAlgClosed k] in
/-- The two-term torus equations generate the Laurent binomial ideal of the corresponding
exponent differences. -/
theorem torus_binomial_unit_scaled_ideal (A : Matrix (Fin d) (Fin d) ℤ)
    (c : Fin d → Multiplicative (Fin d → ℤ)) (u : Fin d → kˣ) :
    Ideal.ofList (List.ofFn fun i => single (c i) 1 -
        single (c i * Multiplicative.ofAdd (A i)) (u i : k)) =
      monomialBinomialIdeal (fun i => Multiplicative.ofAdd (A i)) (fun i => (u i)⁻¹) := by
  classical
  choose b hb using fun i => laurent_binomial_unit_factor (c i) (Multiplicative.ofAdd (A i)) (u i)
  simp_rw [hb]
  rw [ofList_ofFn_unit_mul]
  change Ideal.span _ = Ideal.span _
  congr 1
  ext x
  exact List.mem_ofFn' _ _

end Counting
