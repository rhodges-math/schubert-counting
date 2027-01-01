module

public import SchubertCounting.Paper.CountingCyclicTextAlgebra

/-! # The division algebra `𝒟_T` as a ring of its own

`realAlg k m T` is the division algebra `cycText k m T ⊆ Mat_h(K(T))` of Lemma 5.28, carrying
only its division ring structure, so that matrices with entries in it can be formed directly.

* `realIota`: the inclusion `𝒟_T → Mat_h(K(T))`, an injective ring homomorphism.
* `realCentral`: the center `F(T) → 𝒟_T`, `c ↦ c Id_h`; `realCentral_commute`: it is central.
* the `F(T)`-algebra structure `c • x = realCentral c * x` (`realAlg_smul`) agrees with
  that of `cycText` (`realAlgEquiv`), so `𝒟_T` is finite dimensional over `F(T)`.
-/

@[expose] public section

namespace Counting.GenReal

open Matrix CyclicText

noncomputable section

variable (k : Type) [Field k] (m : ℕ) (T : Type)

local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m T)
local notation "F" => CycFixed k m T

/-- The division algebra `𝒟_T` as a type with its division ring structure. -/
def realAlg : Type := ↥(cycText k m T)

/-- The division ring structure of `𝒟_T`: the ring operations of `cycText` with the inverse of
`cycText.instDivisionRing`. -/
instance : DivisionRing (realAlg k m T) :=
  { (inferInstance : Ring ↥(cycText k m T)), cycText.instDivisionRing k m T with }

/-- An element of `𝒟_T` from a matrix in `cycText`. -/
def realMk (X : Mat) (hX : X ∈ cycText k m T) : realAlg k m T := ⟨X, hX⟩

/-- **The inclusion `𝒟_T ⊆ Mat_h(K(T))`.** -/
def realIota : realAlg k m T →+* Mat where
  toFun x := (show ↥(cycText k m T) from x).1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `realIota` of the element given by `X ∈ 𝒟_T` is `X`. -/
theorem realIota_mk (X : Mat) (hX : X ∈ cycText k m T) : realIota k m T (realMk k m T X hX) = X :=
  rfl

/-- The inclusion `𝒟_T → Mat_h(K(T))` is injective. -/
theorem realIota_injective : Function.Injective (realIota k m T) :=
  fun _ _ h => Subtype.ext h

/-- The image of `realIota` lies in `cycText k m T`. -/
theorem realIota_mem (x : realAlg k m T) : realIota k m T x ∈ cycText k m T :=
  (show ↥(cycText k m T) from x).2

/-- Applying `realIota` entrywise to matrices over `𝒟_T` is multiplicative. -/
theorem realIota_map_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι (realAlg k m T)) :
    (A * B).map (realIota k m T) = A.map (realIota k m T) * B.map (realIota k m T) :=
  Matrix.map_mul

/-- The center `F(T) → 𝒟_T`, `c ↦ c Id_h`. -/
def realCentral : F →+* realAlg k m T where
  toFun c := realMk k m T (algebraMap F Mat c) ((cycText k m T).algebraMap_mem c)
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The central scalar `c ∈ F(T)` is the scalar matrix `c Id_h`. -/
theorem realIota_central (c : F) : realIota k m T (realCentral k m T c) = algebraMap F Mat c :=
  rfl

/-- Central scalars of `F(T)` commute with every element of `𝒟_T`. -/
theorem realCentral_commute (c : F) (x : realAlg k m T) :
    realCentral k m T c * x = x * realCentral k m T c :=
  Subtype.ext (Algebra.commutes c (show ↥(cycText k m T) from x).1)

/-- `𝒟_T` is an `F(T)`-algebra through its center. -/
instance : Algebra F (realAlg k m T) :=
  (realCentral k m T).toAlgebra' (realCentral_commute k m T)

/-- Scalar multiplication by `c ∈ F(T)` is multiplication by the central element `c`. -/
theorem realAlg_smul (c : F) (x : realAlg k m T) : c • x = realCentral k m T c * x := rfl

/-- The identity `cycText k m T ≅ 𝒟_T` is `F(T)`-linear. -/
def realAlgEquiv : ↥(cycText k m T) ≃ₗ[F] realAlg k m T where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' c x := Subtype.ext (by rw [Subalgebra.coe_smul, Algebra.smul_def]; rfl)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `realAlg k m T` is a finite module over `F`. -/
instance : Module.Finite F (realAlg k m T) := Module.Finite.equiv (realAlgEquiv k m T)

end

end Counting.GenReal
