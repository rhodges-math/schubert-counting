module

public import SchubertCounting.Paper.CountingCyclicTextConstants

/-! # The division algebra after a finite extension of the constants

For a finite extension `k'/k`, `𝒟'` is the algebra of Lemma 5.27 built over `k'`, with the same
matrices `D(a₁^i) S^j`, and `F' = (K')^σ = k'F`.

* `constD`: `𝒟 → 𝒟'`, entrywise `K → K'`; it carries the basis of `𝒟` to that of `𝒟'`.
* `constTensor_bijective`: extending scalars from `F` to `F'` gives `𝒟'`, i.e.
  `F' ⊗_F 𝒟 → 𝒟'` is an isomorphism.
-/

@[expose] public section

namespace Counting.CyclicText

open Matrix

variable (k k' : Type) [Field k] [Field k'] [Algebra k k'] (m : ℕ) (T : Type)

local notation "K" => CycField k m T
local notation "K'" => CycField k' m T
local notation "F" => CycFixed k m T
local notation "F'" => CycFixed k' m T
local notation "𝒟" => cycText k m T
local notation "𝒟'" => cycText k' m T
local notation "Mat'" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k' m T)

/-- `K → K'` commutes with `σ⁻¹`. -/
theorem constExt_cycInv (x : K) :
    constExt k k' m T (cycInv k m T x) = cycInv k' m T (constExt k k' m T x) := by
  have h := constExt_cycAut k k' m T ((cycAut k m T).symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  change constExt k k' m T ((cycAut k m T).symm x) = (cycAut k' m T).symm (constExt k k' m T x)
  rw [h, AlgEquiv.symm_apply_apply]

/-- `K → K'` commutes with the powers of `σ`. -/
theorem constExt_pow_apply (n : ℕ) (x : K) :
    constExt k k' m T ((cycAut k m T ^ n) x) = (cycAut k' m T ^ n) (constExt k k' m T x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, constExt_cycAut, ih, pow_succ',
      AlgEquiv.mul_apply]

/-- `K → K'` carries `S` to `S`. -/
theorem shiftS_map_constExt : (shiftS k m T).map (constExt k k' m T) = shiftS k' m T := by
  ext p q
  simp only [Matrix.map_apply, shiftS_apply]
  split_ifs <;> simp [constExt_bVar]

/-- `K → K'` carries `D(v)` to `D(v')` for the image `v'` of `v`. -/
theorem diagD_map_constExt (v : K) :
    (diagD k m T v).map (constExt k k' m T) = diagD k' m T (constExt k k' m T v) := by
  rw [diagD, diagonal_map (map_zero _), diagD]
  simp only [constExt_pow_apply]

/-- `K → K'`, entrywise, carries `𝒟` into `𝒟'`. -/
theorem map_constExt_mem {X : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hX : X ∈ 𝒟) :
    X.map (constExt k k' m T) ∈ 𝒟' := by
  have h := congrArg (fun Y => Y.map (constExt k k' m T)) ((mem_cycText k m T).mp hX)
  simp only [Matrix.map_mul, Matrix.map_map, shiftS_map_constExt] at h
  rw [mem_cycText, h, Matrix.map_map]
  congr 2
  funext x
  exact constExt_cycInv k k' m T x

/-- `𝒟 → 𝒟'`, entrywise `K → K'`. -/
noncomputable def constD : 𝒟 →+* 𝒟' where
  toFun X := ⟨X.1.map (constExt k k' m T), map_constExt_mem k k' m T X.2⟩
  map_one' := Subtype.ext (Matrix.map_one _ (map_zero _) (map_one _))
  map_mul' _ _ := Subtype.ext Matrix.map_mul
  map_zero' := Subtype.ext (Matrix.map_zero _ (map_zero _))
  map_add' _ _ := Subtype.ext (Matrix.map_add _ (map_add _) _ _)

/-- The map `𝒟 → 𝒟'` is entrywise `K → K'`. -/
theorem coe_constD (X : 𝒟) : (constD k k' m T X : Mat') = X.1.map (constExt k k' m T) := rfl

/-- The map `𝒟 → 𝒟'` carries the basis `D(a₁^i) S^j` of `𝒟` to that of `𝒟'`. -/
theorem constD_textBasis (ij : Fin (m + 1) × Fin (m + 1)) :
    constD k k' m T (cycTextBasis k m T ij) = cycTextBasis k' m T ij := by
  apply Subtype.ext
  rw [coe_constD, cycTextBasis_apply, cycTextBasis_apply, Matrix.map_mul, diagD_map_constExt,
    map_pow, constExt_aVar, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply,
    shiftS_map_constExt]

/-- `K → K'` carries `F` into `F'`. -/
theorem constExt_mem_fixed (c : F) : constExt k k' m T (c : K) ∈ F' := by
  rw [mem_cycFixed_iff, ← constExt_cycAut, cycAut_fixed]

/-- `F → F' = k'F`. -/
noncomputable def constF : F →+* F' :=
  ((constExt k k' m T).comp (CycFixed k m T).subtype).codRestrict _ (constExt_mem_fixed k k' m T)

/-- The map `𝒟 → 𝒟'` is compatible with the scalars `F → F'`. -/
theorem constD_algebraMap (c : F) :
    constD k k' m T (algebraMap F 𝒟 c) = algebraMap F' 𝒟' (constF k k' m T c) := by
  apply Subtype.ext
  rw [coe_constD]
  change (algebraMap F (Matrix (Fin (m + 1)) (Fin (m + 1)) K) c).map (constExt k k' m T) =
    algebraMap F' Mat' (constF k k' m T c)
  rw [algebraMap_eq_diagonal, algebraMap_eq_diagonal, diagonal_map (map_zero _)]
  rfl

/-- `F'` as an algebra over `F`. -/
noncomputable abbrev constFixedAlgebra : Algebra F F' := (constF k k' m T).toAlgebra

/-- `𝒟'` as an algebra over `F`, through `F'`. -/
noncomputable abbrev constTextAlgebra : Algebra F 𝒟' :=
  ((algebraMap F' 𝒟').comp (constF k k' m T)).toAlgebra' fun c x =>
    Algebra.commutes (constF k k' m T c) x

attribute [local instance low] constFixedAlgebra constTextAlgebra

/-- The scalars `F → F' → 𝒟'` form a scalar tower. -/
theorem constTower : IsScalarTower F F' 𝒟' := IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance low] constTower

/-- `𝒟 → 𝒟'` as a homomorphism of `F`-algebras. -/
noncomputable def constDAlg : 𝒟 →ₐ[F] 𝒟' :=
  { constD k k' m T with commutes' := constD_algebraMap k k' m T }

/-- Extending scalars from `F` to `F' = k'F` gives the division algebra built over `k'`: the map
`F' ⊗_F 𝒟 → 𝒟'`, `c ⊗ A ↦ cA`, is bijective. -/
theorem constTensor_bijective :
    Function.Bijective (baseChangeHom (S := F') (constDAlg k k' m T)) :=
  baseChangeHom_bijective _ (cycTextBasis k m T) (cycTextBasis k' m T) (constD_textBasis k k' m T)

attribute [local instance low] constAlgebra

end Counting.CyclicText
