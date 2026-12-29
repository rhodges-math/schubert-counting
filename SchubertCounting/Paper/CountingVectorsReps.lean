import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-!
# Representatives of the cosets of the row lattice

For a nonsingular integer matrix `𝓔` of order `d` and an integer row `k_0`:
* `repSet 𝓔 k_0`: the set of integer rows `z = (d + 1) k_0 + θ 𝓔` with `θ ∈ (0, 1]^d`;
* `card_repSet`: it has `|det 𝓔|` elements. Right multiplication by `𝓔⁻¹` and reduction of each
  coordinate into `(0, 1]` give a unique representative `θ 𝓔` of each coset of the row lattice
  `ℤ^d 𝓔`, whose index is `|det 𝓔|` (Mathlib's `AddSubgroup.relIndex_eq_abs_det`, proved by the
  Smith normal form);
* `repSet_weights`: `z/(d + 1)` is the combination of the vertices `k_0`, `k_0 + 𝓔_i`
  with the positive weights `1 − ∑θ/(d + 1) ≥ 1/(d + 1)` and `θ_i/(d + 1)`;
* `repSet_bound`: if all vertices lie in `[0, M]^d`, every entry of `z` lies in `[0, (d + 1) M]`.
-/

namespace Counting

open Matrix

variable {d : ℕ}

/-- An integer row as a rational row. -/
def castVec (y : Fin d → ℤ) : Fin d → ℚ := fun i => y i

/-- **The representatives**: `z = (d + 1) k_0 + θ 𝓔` with `0 < θ_i ≤ 1`. -/
def repSet (E : Matrix (Fin d) (Fin d) ℤ) (k₀ : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {z | ∃ θ : Fin d → ℚ, (∀ i, 0 < θ i ∧ θ i ≤ 1) ∧
    castVec z = ((d : ℚ) + 1) • castVec k₀ + θ ᵥ* E.map (Int.cast : ℤ → ℚ)}

/-- Casting commutes with multiplication by an integer matrix. -/
theorem castVec_vecMul (y : Fin d → ℤ) (E : Matrix (Fin d) (Fin d) ℤ) :
    castVec (y ᵥ* E) = castVec y ᵥ* E.map (Int.cast : ℤ → ℚ) := by
  funext j
  simp [castVec, Matrix.vecMul, dotProduct]

/-- Casting is injective. -/
theorem castVec_injective : Function.Injective (castVec (d := d)) := fun y y' h =>
  funext fun i => by
    have := congrFun h i
    simp only [castVec] at this
    exact_mod_cast this

/-- The integer lattice `ℤ^d ⊆ ℚ^d`. -/
def intLattice (d : ℕ) : AddSubgroup (Fin d → ℚ) :=
  AddSubgroup.closure (Set.range (Pi.basisFun ℚ (Fin d)))

/-- The row lattice `ℤ^d 𝓔 ⊆ ℚ^d`. -/
def rowLattice (E : Matrix (Fin d) (Fin d) ℤ) : AddSubgroup (Fin d → ℚ) :=
  AddSubgroup.closure (Set.range fun i => E.map (Int.cast : ℤ → ℚ) i)

/-- The integer lattice consists of the integer rows. -/
theorem mem_intLattice {x : Fin d → ℚ} : x ∈ intLattice d ↔ ∃ y, x = castVec y := by
  rw [intLattice, AddSubgroup.mem_closure_range_iff_of_fintype]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, funext fun j => ?_⟩
    simp [castVec, Finset.sum_apply, Pi.single_apply]
  · rintro ⟨y, rfl⟩
    refine ⟨y, funext fun j => ?_⟩
    simp [castVec, Finset.sum_apply, Pi.single_apply]

/-- The row lattice consists of the rows `y 𝓔`, `y` integral. -/
theorem mem_rowLattice {E : Matrix (Fin d) (Fin d) ℤ} {x : Fin d → ℚ} :
    x ∈ rowLattice E ↔ ∃ y, x = castVec y ᵥ* E.map (Int.cast : ℤ → ℚ) := by
  rw [rowLattice, AddSubgroup.mem_closure_range_iff_of_fintype]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, funext fun j => ?_⟩
    simp [castVec, Finset.sum_apply, Matrix.vecMul, dotProduct, zsmul_eq_mul]
  · rintro ⟨y, rfl⟩
    refine ⟨y, funext fun j => ?_⟩
    simp [castVec, Finset.sum_apply, Matrix.vecMul, dotProduct, zsmul_eq_mul]

/-- `v 𝓔 = 0` forces `v = 0` for nonsingular `𝓔`. -/
theorem eq_zero_of_vecMul_eq_zero {E : Matrix (Fin d) (Fin d) ℚ} (hE : E.det ≠ 0)
    {v : Fin d → ℚ} (h : v ᵥ* E = 0) : v = 0 := by
  have : v = v ᵥ* E ᵥ* E⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hE),
      Matrix.vecMul_one]
  rw [this, h, Matrix.zero_vecMul]

variable (E : Matrix (Fin d) (Fin d) ℤ) (k₀ : Fin d → ℤ)

/-- The coset of the row lattice of `z − (d + 1) k_0`. -/
noncomputable def repClass (z : repSet E k₀) :
    intLattice d ⧸ (rowLattice E).addSubgroupOf (intLattice d) :=
  QuotientAddGroup.mk ⟨castVec z.1 - ((d : ℚ) + 1) • castVec k₀, mem_intLattice.2
    ⟨z.1 - ((d : ℤ) + 1) • k₀, funext fun i => by simp [castVec]⟩⟩

variable {E}

/-- Distinct representatives lie in distinct cosets. -/
theorem repClass_injective (hE : E.det ≠ 0) : Function.Injective (repClass E k₀) := by
  have hEQ : (E.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by rw [← Int.cast_det]; exact_mod_cast hE
  rintro ⟨z, θ, hθ, hz⟩ ⟨z', θ', hθ', hz'⟩ h
  rw [repClass, repClass, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  obtain ⟨y, hy⟩ := mem_rowLattice.1 h
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at hy
  have h0 : (θ' - θ - castVec y) ᵥ* E.map (Int.cast : ℤ → ℚ) = 0 := by
    rw [Matrix.sub_vecMul, Matrix.sub_vecMul, ← hy]
    rw [hz, hz'] at *
    abel
  have h1 := eq_zero_of_vecMul_eq_zero hEQ h0
  have hy0 : ∀ i, y i = 0 := fun i => by
    have e := congrFun h1 i
    simp only [Pi.sub_apply, Pi.zero_apply, castVec] at e
    have a1 := hθ i
    have a2 := hθ' i
    have l1 : ((y i : ℤ) : ℚ) < 1 := by linarith
    have l2 : (-1 : ℚ) < ((y i : ℤ) : ℚ) := by linarith
    have : y i < 1 := by exact_mod_cast l1
    have : -1 < y i := by exact_mod_cast l2
    omega
  have hθθ : θ' = θ := by
    funext i
    have e := congrFun h1 i
    simp only [Pi.sub_apply, Pi.zero_apply, castVec, hy0 i, Int.cast_zero, sub_zero] at e
    linarith
  have : castVec z = castVec z' := by rw [hz, hz', hθθ]
  exact Subtype.ext (castVec_injective this)

/-- Every coset has a representative. -/
theorem repClass_surjective (hE : E.det ≠ 0) : Function.Surjective (repClass E k₀) := by
  have hEQ : (E.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by rw [← Int.cast_det]; exact_mod_cast hE
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨y, rfl⟩ := mem_intLattice.1 hx
  set φ := castVec y ᵥ* (E.map (Int.cast : ℤ → ℚ))⁻¹
  set c : Fin d → ℤ := fun i => ⌈φ i⌉ - 1
  have hφ : φ ᵥ* E.map (Int.cast : ℤ → ℚ) = castVec y := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hEQ),
      Matrix.vecMul_one]
  set z : Fin d → ℤ := ((d : ℤ) + 1) • k₀ + y - c ᵥ* E
  have hz : castVec z = ((d : ℚ) + 1) • castVec k₀ +
      (φ - castVec c) ᵥ* E.map (Int.cast : ℤ → ℚ) := by
    rw [Matrix.sub_vecMul, hφ, ← castVec_vecMul]
    funext i
    simp [z, castVec]
    ring
  have hθ : ∀ i, 0 < (φ - castVec c) i ∧ (φ - castVec c) i ≤ 1 := fun i => by
    simp only [Pi.sub_apply, castVec, c, Int.cast_sub, Int.cast_one]
    have h1 := Int.ceil_lt_add_one (φ i)
    have h2 := Int.le_ceil (φ i)
    constructor <;> linarith
  refine ⟨⟨z, φ - castVec c, hθ, hz⟩, ?_⟩
  rw [repClass, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  refine mem_rowLattice.2 ⟨c, ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
  rw [← castVec_vecMul]
  funext i
  simp [z, castVec]
  ring

/-- **The count of representatives**: `|𝒵| = |det 𝓔|`. -/
theorem card_repSet (hE : E.det ≠ 0) : Nat.card (repSet E k₀) = E.det.natAbs := by
  have hEQ : (E.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by rw [← Int.cast_det]; exact_mod_cast hE
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hEQ
  let b₁ := basisOfLinearIndependentOfCardEqFinrank' (K := ℚ)
    (fun i => E.map (Int.cast : ℤ → ℚ) i) hli (by simp)
  have hle : rowLattice E ≤ intLattice d := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    exact mem_intLattice.2 ⟨E i, funext fun j => by simp [castVec]⟩
  have hidx := AddSubgroup.relIndex_eq_abs_det (rowLattice E) (intLattice d) hle b₁
    (Pi.basisFun ℚ (Fin d)) (by rw [rowLattice, coe_basisOfLinearIndependentOfCardEqFinrank'])
    rfl
  have hdet : (Pi.basisFun ℚ (Fin d)).det b₁ = (E.det : ℚ) := by
    rw [Module.Basis.det_apply, Int.cast_det, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply, b₁]
  have hcard : Nat.card (repSet E k₀) = (rowLattice E).relIndex (intLattice d) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index]
    exact Nat.card_congr (Equiv.ofBijective (repClass E k₀)
      ⟨repClass_injective k₀ hE, repClass_surjective k₀ hE⟩)
  rw [hcard]
  rw [hdet] at hidx
  have : ((rowLattice E).relIndex (intLattice d) : ℚ) = ((E.det.natAbs : ℕ) : ℚ) := by
    rw [hidx, Nat.cast_natAbs, Int.cast_abs]
  exact_mod_cast this

/-- The barycentric form `z/(d + 1) = (1 − ∑θ/(d + 1)) k_0 + ∑_i θ_i/(d + 1) (k_0 + 𝓔_i)`, with
weights `θ_i/(d + 1) > 0` and `1 − ∑θ/(d + 1) ≥ 1/(d + 1) > 0`. -/
theorem repSet_weights {z : Fin d → ℤ} (hz : z ∈ repSet E k₀) :
    ∃ θ : Fin d → ℚ, (∀ i, 0 < θ i ∧ θ i ≤ 1) ∧ 1 / ((d : ℚ) + 1) ≤ 1 - (∑ i, θ i) / (d + 1) ∧
      ∀ j, (z j : ℚ) / (d + 1) = (1 - (∑ i, θ i) / (d + 1)) * k₀ j +
        ∑ i, θ i / (d + 1) * (k₀ j + E i j) := by
  obtain ⟨θ, hθ, hzθ⟩ := hz
  have hd : (0 : ℚ) < d + 1 := by positivity
  refine ⟨θ, hθ, ?_, fun j => ?_⟩
  · have hs : ∑ i, θ i ≤ d := by
      calc ∑ i, θ i ≤ ∑ _i : Fin d, (1 : ℚ) := Finset.sum_le_sum fun i _ => (hθ i).2
        _ = d := by simp
    rw [div_le_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  · have e := congrFun hzθ j
    simp only [castVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
      Matrix.map_apply] at e
    have hs : ∑ i, θ i / ((d : ℚ) + 1) * (k₀ j + E i j) =
        (∑ i, θ i) * (((d : ℚ) + 1)⁻¹ * k₀ j) + (∑ i, θ i * E i j) * ((d : ℚ) + 1)⁻¹ := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, e]
    field_simp
    ring

/-- **The entry bound for representatives**: if the vertices `k_0` and `k_0 + 𝓔_i` lie in
`[0, M]^d`, every entry of a representative lies in `[0, (d + 1) M]`. -/
theorem repSet_bound {M : ℤ} (h₀ : ∀ j, 0 ≤ k₀ j ∧ k₀ j ≤ M)
    (h₁ : ∀ i j, 0 ≤ k₀ j + E i j ∧ k₀ j + E i j ≤ M) {z : Fin d → ℤ} (hz : z ∈ repSet E k₀)
    (j : Fin d) : 0 ≤ z j ∧ z j ≤ ((d : ℤ) + 1) * M := by
  obtain ⟨θ, hθ, hw, he⟩ := repSet_weights k₀ hz
  have hd : (0 : ℚ) < d + 1 := by positivity
  have hw0 : 0 ≤ 1 - (∑ i, θ i) / (d + 1) := le_trans (by positivity) hw
  have hsum : (1 - (∑ i, θ i) / (d + 1)) + ∑ i, θ i / (d + 1) = 1 := by
    have : ∑ i, θ i / ((d : ℚ) + 1) = (∑ i, θ i) * ((d : ℚ) + 1)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => div_eq_mul_inv _ _
    rw [this, div_eq_mul_inv]
    ring
  have hlo : (0 : ℚ) ≤ (z j : ℚ) / (d + 1) := by
    rw [he j]
    refine add_nonneg (mul_nonneg hw0 (by exact_mod_cast (h₀ j).1))
      (Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (hθ i).1.le hd.le) ?_)
    exact_mod_cast (h₁ i j).1
  have hhi : (z j : ℚ) / (d + 1) ≤ M := by
    rw [he j]
    calc (1 - (∑ i, θ i) / (d + 1)) * k₀ j + ∑ i, θ i / (d + 1) * (k₀ j + E i j)
        ≤ (1 - (∑ i, θ i) / (d + 1)) * M + ∑ i, θ i / (d + 1) * M := by
          refine add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast (h₀ j).2) hw0)
            (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
              (div_nonneg (hθ i).1.le hd.le))
          exact_mod_cast (h₁ i j).2
      _ = M := by rw [← Finset.sum_mul, ← add_mul, hsum, one_mul]
  constructor
  · have : (0 : ℚ) ≤ z j := by
      have := mul_nonneg hlo hd.le
      rwa [div_mul_cancel₀ _ hd.ne'] at this
    exact_mod_cast this
  · have : (z j : ℚ) ≤ ((d : ℚ) + 1) * M := by
      have := mul_le_mul_of_nonneg_left hhi hd.le
      rwa [mul_div_cancel₀ _ hd.ne'] at this
    exact_mod_cast this

end Counting
