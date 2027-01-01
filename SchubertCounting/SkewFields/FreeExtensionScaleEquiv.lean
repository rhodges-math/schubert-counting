module

public import SchubertCounting.SkewFields.FreeExtensionScale

/-!
# Inverting the rescaling of free letters

A homomorphism from a free extension is determined by the coefficients and
the letters. Scaling by inverse unit weights inverts the rescaling map.
-/

@[expose] public section

namespace SkewFields

noncomputable section

namespace FreeExtension

variable {E F k ι : Type*} [DivisionRing E] [DivisionRing F] [Field k]
  [LinearOrder ι] [WellFoundedLT ι]

/-- A homomorphism out of the free extension is determined by the constants and letters. -/
theorem hom_ext {f g : FreeExtension E ι →+* F}
    (hc : ∀ x : E, f (coeffIncl x) = g (coeffIncl x))
    (hl : ∀ i : ι, f (letter i) = g (letter i)) : f = g := by
  let T : Subfield (FreeExtension E ι) :=
    { carrier := {x | f x = g x}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change f a = g a at ha
        change f b = g b at hb
        change f (a + b) = g (a + b)
        rw [map_add, map_add, ha, hb]
      neg_mem' := by
        intro a ha
        change f a = g a at ha
        change f (-a) = g (-a)
        rw [map_neg, map_neg, ha]
      mul_mem' := by
        intro a b ha hb
        change f a = g a at ha
        change f b = g b at hb
        change f (a * b) = g (a * b)
        rw [map_mul, map_mul, ha, hb]
      inv_mem' := by
        intro a ha
        change f a = g a at ha
        change f a⁻¹ = g a⁻¹
        rw [map_inv₀, map_inv₀, ha] }
  have hT : freeExtension E ι ≤ T.map seriesIncl := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨coeffIncl x, hc x, rfl⟩
    · exact ⟨letter i, hl i, rfl⟩
  apply RingHom.ext
  intro x
  obtain ⟨y, hy, hey⟩ := hT x.2
  have he : y = x := Subtype.ext hey
  exact he ▸ hy

/-- A coefficient-ring isomorphism extends to the division rings of free letters. -/
def mapCoeffsEquiv (φ : E ≃+* F) : FreeExtension E ι ≃+* FreeExtension F ι :=
  RingEquiv.ofRingHom (mapCoeffs φ.toRingHom) (mapCoeffs φ.symm.toRingHom)
    (hom_ext (by simp) (by simp)) (hom_ext (by simp) (by simp))

/-- The isomorphism acts by the coefficient map in its forward direction. -/
@[simp] theorem mapCoeffsEquiv_apply (φ : E ≃+* F) (x : FreeExtension E ι) :
    mapCoeffsEquiv φ x = mapCoeffs φ.toRingHom x := rfl

/-- Rescaling twice by inverse choices of unit weights fixes the free extension. -/
theorem rescale_comp_inv (φ : k →+* E) (hφ : ∀ c x, Commute (φ c) x) (u : ι → kˣ) :
    (rescale φ hφ (fun i => (u i)⁻¹)).comp (rescale φ hφ u) = RingHom.id _ := by
  apply hom_ext
  · intro x
    simp only [RingHom.comp_apply, rescale_coeffIncl, RingHom.id_apply]
  · intro i
    simp only [RingHom.comp_apply, rescale_letter, map_mul, rescale_coeffIncl, RingHom.id_apply]
    rw [← mul_assoc, ← map_mul, ← map_mul, ← Units.val_mul]
    simp

/-- Rescaling by central unit weights is an automorphism of the free extension. -/
def rescaleEquiv (φ : k →+* E) (hφ : ∀ c x, Commute (φ c) x) (u : ι → kˣ) :
    FreeExtension E ι ≃+* FreeExtension E ι :=
  RingEquiv.ofRingHom (rescale φ hφ u) (rescale φ hφ (fun i => (u i)⁻¹))
    (by simpa only [inv_inv] using rescale_comp_inv φ hφ (fun i => (u i)⁻¹))
    (rescale_comp_inv φ hφ u)

/-- The forward automorphism sends each letter to its weighted letter. -/
@[simp] theorem rescaleEquiv_apply (φ : k →+* E) (hφ : ∀ c x, Commute (φ c) x)
    (u : ι → kˣ) (x : FreeExtension E ι) :
    rescaleEquiv φ hφ u x = rescale φ hφ u x := rfl

end FreeExtension

namespace TwoGroupField

variable {k ι κ : Type*} [Field k] [LinearOrder ι] [WellFoundedLT ι]
  [LinearOrder κ] [WellFoundedLT κ]

/-- Rescale the two families of letters independently by ground-field units. -/
def rescale (u : ι → kˣ) (v : κ → kˣ) : TwoGroupField k ι κ ≃+* TwoGroupField k ι κ :=
  let f : FreeExtension k ι ≃+* FreeExtension k ι :=
    FreeExtension.rescaleEquiv (RingHom.id k) (fun c x => mul_comm c x) u
  let g : TwoGroupField k ι κ ≃+* TwoGroupField k ι κ :=
    FreeExtension.rescaleEquiv (E := FreeExtension k ι) (ι := κ) (FreeExtension.coeffIncl (ι := ι))
      (fun c x => FreeExtension.coeffIncl_central (ι := ι) (E := k) c (fun a => mul_comm c a) x) v
  (FreeExtension.mapCoeffsEquiv f).trans g

/-- Rescaling fixes the ground field in the two-group division ring. -/
@[simp] theorem rescale_const (u : ι → kˣ) (v : κ → kˣ) (x : k) :
    rescale u v (const x) = const x := by
  change rescale u v (FreeExtension.coeffIncl (FreeExtension.coeffIncl x)) =
    FreeExtension.coeffIncl (FreeExtension.coeffIncl x)
  simp [rescale, FreeExtension.rescaleEquiv]
  exact congrArg (FreeExtension.coeffIncl (E := FreeExtension k ι) (ι := κ))
    (FreeExtension.rescale_coeffIncl (ι := ι) (RingHom.id k) (fun c y => mul_comm c y) u x)

/-- Rescaling multiplies a first-family letter by its first-family weight. -/
@[simp] theorem rescale_firstLetter (u : ι → kˣ) (v : κ → kˣ) (i : ι) :
    rescale u v (firstLetter i) = const (u i : k) * firstLetter i := by
  change rescale u v (FreeExtension.coeffIncl (FreeExtension.letter i)) =
    FreeExtension.coeffIncl (FreeExtension.coeffIncl (u i : k)) *
      FreeExtension.coeffIncl (FreeExtension.letter i)
  simp [rescale, FreeExtension.rescaleEquiv]
  have h := FreeExtension.rescale_letter (RingHom.id k) (fun c x => mul_comm c x) u i
  simpa only [map_mul, RingHom.id_apply] using
    congrArg (FreeExtension.coeffIncl (E := FreeExtension k ι) (ι := κ)) h

/-- Rescaling multiplies a second-family letter by its second-family weight. -/
@[simp] theorem rescale_secondLetter (u : ι → kˣ) (v : κ → kˣ) (i : κ) :
    rescale u v (secondLetter i) = const (v i : k) * secondLetter i := by
  change rescale u v (FreeExtension.letter i) =
    FreeExtension.coeffIncl (FreeExtension.coeffIncl (v i : k)) * FreeExtension.letter i
  simp [rescale, FreeExtension.rescaleEquiv]

end TwoGroupField

end

end SkewFields
