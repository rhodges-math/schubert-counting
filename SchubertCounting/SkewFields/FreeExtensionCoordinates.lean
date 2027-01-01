module

public import SchubertCounting.SkewFields.FreeExtensionSpan

/-! # Coordinates for finite extensions of the ground field

The coefficient span of the constant basis is a division subring. Inverting
a nonzero element amounts to inverting its finite matrix of left multiplication
over the original division ring. The span contains the constants and both
groups of letters, so the coefficient expansion applies to the whole extension.
-/

@[expose] public section

namespace SkewFields

noncomputable section

namespace FreeExtension

variable {E ι : Type*} [DivisionRing E] [LinearOrder ι] [WellFoundedLT ι]

/-- A division subring containing the coefficients and all new letters contains every element. -/
theorem mem_subfield_of_coeffIncl_letter (T : Subfield (FreeExtension E ι))
    (hC : ∀ c, coeffIncl c ∈ T) (hL : ∀ i, letter i ∈ T) (x : FreeExtension E ι) : x ∈ T := by
  have hclosure : freeExtension E ι ≤ T.map seriesIncl := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨coeffIncl c, hC c, rfl⟩
    · exact ⟨letter i, hL i, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hclosure x.2
  exact (Subtype.ext hyx : y = x) ▸ hy

end FreeExtension

namespace TwoGroupField

open Matrix Module

variable {k K ι κ J : Type*} [Field k] [Field K] [Algebra k K]
  [LinearOrder ι] [WellFoundedLT ι] [LinearOrder κ] [WellFoundedLT κ] [Fintype J]
  (b : Basis J k K)

local notation "A" => TwoGroupField k ι κ
local notation "B" => TwoGroupField K ι κ
local notation "φ" => (extend (algebraMap k K) : A →+* B)
local notation "ψ" => (coeffSpan (ι := ι) (κ := κ) b : (J → A) →+ B)

private theorem coeffSpan_inv (x : J → A) (hx : ψ x ≠ 0) :
    ∃ y : J → A, ψ y = (ψ x : B)⁻¹ := by
  classical
  let M : Matrix J J A := fun i j => ∑ l, const (b.repr (b j * b l) i) * x l
  have hM (y : J → A) : ψ x * ψ y = ψ (M *ᵥ y) := by
    have hd : M *ᵥ y = ∑ j, fun i => M i j * y j := by
      funext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [hd, map_sum]
    conv_lhs => rw [coeffSpan_apply b y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← (const_central (b j) (ψ x)).eq, const_mul_coeffSpan,
      coeffSpan_mul_extend]
    congr 1
    funext i
    simp only [M, Finset.sum_apply]
  have hu : IsUnit M := (isUnit_iff_mulVec_eq_zero _).mpr fun y hy => by
    have h := hM y
    rw [hy, map_zero, mul_eq_zero] at h
    exact coeffSpan_injective b ((h.resolve_left hx).trans (map_zero _).symm)
  obtain ⟨u, hu⟩ := hu
  let v : J → A := fun i => const (b.repr 1 i)
  have hv : ψ v = (1 : B) := by
    rw [← const_eq_coeffSpan b 1, map_one]
  let y := (↑u⁻¹ : Matrix J J A) *ᵥ v
  have hy : ψ x * ψ y = 1 := by
    rw [hM]
    change ψ (M *ᵥ ((↑u⁻¹ : Matrix J J A) *ᵥ v)) = 1
    rw [← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, hv]
  exact ⟨y, eq_inv_of_mul_eq_one_right hy⟩

/-- The basis from the ground fields spans the entire two-group division-ring extension. -/
theorem coeffSpan_surjective : Function.Surjective (ψ : (J → A) →+ B) := by
  classical
  let T : Subfield B :=
    { carrier := Set.range (ψ)
      zero_mem' := ⟨0, map_zero _⟩
      one_mem' := ⟨_, (const_eq_coeffSpan b 1).symm.trans (map_one _)⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add _ _ _⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨-x, map_neg _ _⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨coeffProduct b x y, (coeffSpan_mul b x y).symm⟩
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        by_cases hx : (ψ x : B) = 0
        · exact ⟨0, by rw [hx, inv_zero, map_zero]⟩
        · exact coeffSpan_inv b x hx }
  have hconst (c : K) : (const c : B) ∈ T := ⟨_, (const_eq_coeffSpan b c).symm⟩
  have hExt (a : A) : φ a ∈ T := by
    refine ⟨fun j => const (b.repr 1 j) * a, ?_⟩
    rw [← coeffSpan_mul_extend, ← const_eq_coeffSpan b 1, map_one, one_mul]
  let coeffIn : FreeExtension K ι →+* B := FreeExtension.coeffIncl
  have hFirst (v : FreeExtension K ι) : coeffIn v ∈ T := by
    refine FreeExtension.mem_subfield_of_coeffIncl_letter (T.comap coeffIn) hconst ?_ v
    intro i
    change (firstLetter (k := K) i : B) ∈ T
    rw [← extend_firstLetter (algebraMap k K)]
    exact hExt _
  intro x
  refine FreeExtension.mem_subfield_of_coeffIncl_letter T hFirst ?_ x
  intro i
  change (secondLetter (k := K) i : B) ∈ T
  rw [← extend_secondLetter (algebraMap k K)]
  exact hExt _

/-- Coordinates in the extended constant basis. -/
def coordinates : B ≃+ (J → A) :=
  let e : (J → A) ≃+ B := AddEquiv.ofBijective ψ
    ⟨coeffSpan_injective (ι := ι) (κ := κ) b, coeffSpan_surjective (ι := ι) (κ := κ) b⟩
  e.symm

/-- The additive coordinates expand to the given series. -/
theorem coeffSpan_coordinates (x : B) : ψ (coordinates (ι := ι) (κ := κ) b x) = x :=
  (coordinates (ι := ι) (κ := κ) b).symm_apply_apply x

end TwoGroupField

end

end SkewFields
