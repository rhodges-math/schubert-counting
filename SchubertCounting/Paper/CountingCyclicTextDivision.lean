module

public import SchubertCounting.Paper.CountingCyclicTextMatrices
public import SchubertCounting.Paper.CountingRankRoundCycMem

/-! # `𝒟` has no zero divisors

Lemma 5.27 shows that `𝒟` has no zero divisors with the `b`-adic weight
`μ(∑_j D(v_j) S^j) = min_j (ord_b(v_j) + j/h)`, whose minimum is attained at a unique `j`. The
same weight argument is formalized for the cyclic algebra over Laurent series
(`isUnit_of_cycS`, with `h · ord_π + j` in place of `h · μ`). Here `K = k(a₁, …, a_h, b)` is
embedded in `L((π))`, `L = k(a₁, …, a_h)`, by `b ↦ π` (so that `ord_b` becomes `ord_π`), and
`𝒟` is carried into that cyclic algebra.

* `laurEmb`: the embedding `K → L((π))`; `laurEmb_cycInv`: it intertwines `σ^{-1}` with the
  rotation of `L` acting on coefficients.
* `isUnit_of_mem_cycText`: a nonzero element of `𝒟` is an invertible matrix, and
  `inv_mem_cycText`: its inverse lies in `𝒟`.
* `cycText.instDivisionRing`: `𝒟` is a division ring.
-/

@[expose] public section

namespace Counting.CyclicText

open Matrix SkewFields

variable (k : Type) [Field k] (m : ℕ) (T : Type)

local notation "K" => CycField k m T
local notation "L" => RationalVarField k (Fin (m + 1) ⊕ T)
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m T)
local notation "σ" => cycAut k m T

/-- Laurent series over a field form a field. -/
noncomputable abbrev laurField (E : Type) [Field E] : Field (Laur E) :=
  { (inferInstance : DivisionRing (Laur E)) with mul_comm := MNSeries.mul_comm_of_comm }

/-- `E[x] → E((π))`, `x ↦ π`. -/
noncomputable def polyPi (E : Type) [Field E] : Polynomial E →+* Laur E :=
  Polynomial.eval₂RingHom' MNSeries.C (piPow 1) fun u =>
    (show Commute (piPow 1) (MNSeries.C u) from piPow_comm 1 _).symm

private theorem piPow_one_pow' {E : Type} [Field E] (n : ℕ) :
    (piPow 1 : Laur E) ^ n = piPow n := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, piPow_zero]
  | succ n ih => rw [pow_succ, ih, piPow_mul, Nat.cast_succ]

/-- The coefficients of the image of `p` in `E((π))` are those of `p`. -/
theorem coeffL_polyPi {E : Type} [Field E] (p : Polynomial E) (n : ℕ) :
    coeffL (polyPi E p) n = p.coeff n := by
  rw [polyPi, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_eq_sum_range, coeffL_sum]
  simp only [piPow_one_pow', coeffL_C_mul, coeffL_piPow, Nat.cast_inj, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- `E[x] → E((π))` is injective. -/
theorem polyPi_injective (E : Type) [Field E] : Function.Injective (polyPi E) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext n
  rw [← coeffL_polyPi, hp, Polynomial.coeff_zero]
  rfl

/-- `k[b, a, T] → L[x] → L((π))`, `b ↦ π`. -/
noncomputable def polyEmb : MvPolynomial (CycVar m T) k →+* Laur L :=
  (polyPi L).comp ((Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin (m + 1) ⊕ T) k) L)).comp
    (MvPolynomial.optionEquivLeft k (Fin (m + 1) ⊕ T)).toRingEquiv.toRingHom)

/-- `k[b, a, T] → L((π))` is injective. -/
theorem polyEmb_injective : Function.Injective (polyEmb k m T) :=
  (polyPi_injective _).comp ((Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp
    (MvPolynomial.optionEquivLeft k (Fin (m + 1) ⊕ T)).injective)

/-- `k[b, a, T] → L((π))` sends constants to constants. -/
theorem polyEmb_C (r : k) :
    polyEmb k m T (MvPolynomial.C r) = MNSeries.C (algebraMap k L r) := by
  simp [polyEmb, polyPi, MvPolynomial.optionEquivLeft_C, MvPolynomial.algebraMap_eq,
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (m + 1) ⊕ T) k) L]

/-- `k[b, a, T] → L((π))` sends `b` to `π`. -/
theorem polyEmb_X_none : polyEmb k m T (MvPolynomial.X none) = piPow 1 := by
  simp [polyEmb, polyPi, MvPolynomial.optionEquivLeft_X_none]

/-- `k[b, a, T] → L((π))` sends `a_i` and `t ∈ T` to the constants `a_i` and `t`. -/
theorem polyEmb_X_some (s : Fin (m + 1) ⊕ T) : polyEmb k m T (MvPolynomial.X (some s)) =
    MNSeries.C (algebraMap (MvPolynomial (Fin (m + 1) ⊕ T) k) L (MvPolynomial.X s)) := by
  simp [polyEmb, polyPi, MvPolynomial.optionEquivLeft_X_some]

/-- The embedding `K → L((π))`: `b ↦ π`, `a_i ↦ a_i`, `t ↦ t`. -/
noncomputable def laurEmb : K →+* Laur L :=
  letI := laurField L
  IsFractionRing.lift (polyEmb_injective k m T)

/-- The embedding `K → L((π))` extends `k[b, a, T] → L((π))`. -/
theorem laurEmb_algebraMap (p : MvPolynomial (CycVar m T) k) :
    laurEmb k m T (algebraMap _ K p) = polyEmb k m T p := by
  let _ := laurField L
  exact IsFractionRing.lift_algebraMap _ _

/-- The embedding `K → L((π))` sends `b` to `π`. -/
theorem laurEmb_bVar : laurEmb k m T (bVar k m T) = piPow 1 := by
  rw [bVar, laurEmb_algebraMap, polyEmb_X_none]

/-- The rotation `a_i ↦ a_{i+1}` of `L`, fixing `T`. -/
noncomputable def laurRot : L ≃ₐ[k] L :=
  rationalVarPerm k _ (Equiv.sumCongr (finRotate (m + 1)) (Equiv.refl T))

/-- Its inverse, acting on the coefficients of `L((π))`. -/
noncomputable abbrev laurRho : L →+* L := (laurRot k m T).symm.toAlgHom.toRingHom

private theorem symm_X {ι : Type} (e : Equiv.Perm ι) (v : ι) :
    (rationalVarPerm k ι e).symm
        (algebraMap (MvPolynomial ι k) (RationalVarField k ι) (MvPolynomial.X v)) =
      algebraMap (MvPolynomial ι k) (RationalVarField k ι) (MvPolynomial.X (e.symm v)) := by
  rw [AlgEquiv.symm_apply_eq, rationalVarPerm_X, Equiv.apply_symm_apply]

/-- `σ⁻¹` permutes the indeterminates by the inverse rotation. -/
theorem cycInv_X (v : CycVar m T) :
    cycInv k m T (algebraMap (MvPolynomial (CycVar m T) k) K (MvPolynomial.X v)) =
      algebraMap (MvPolynomial (CycVar m T) k) K (MvPolynomial.X ((cycVarPerm m T).symm v)) :=
  symm_X k _ v

/-- The inverse rotation of `L` sends `a_i` to `a_{i-1}` and fixes `T`. -/
theorem laurRho_X (s : Fin (m + 1) ⊕ T) :
    laurRho k m T (algebraMap (MvPolynomial (Fin (m + 1) ⊕ T) k) L (MvPolynomial.X s)) =
      algebraMap (MvPolynomial (Fin (m + 1) ⊕ T) k) L
        (MvPolynomial.X ((Equiv.sumCongr (finRotate (m + 1)) (Equiv.refl T)).symm s)) :=
  symm_X k _ s

/-- `ι ∘ σ^{-1} = ρ ∘ ι`, `ρ` the inverse rotation acting on coefficients. -/
theorem laurEmb_cycInv :
    (laurEmb k m T).comp (cycInv k m T) = (cycMap (laurRho k m T)).comp (laurEmb k m T) := by
  have h : ((laurEmb k m T).comp (cycInv k m T)).comp (algebraMap (MvPolynomial (CycVar m T) k) K)
      = ((cycMap (laurRho k m T)).comp (laurEmb k m T)).comp
        (algebraMap (MvPolynomial (CycVar m T) k) K) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 : (algebraMap (MvPolynomial (CycVar m T) k) K) (MvPolynomial.C r) =
          algebraMap k K r := by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      have h2 : cycInv k m T (algebraMap k K r) = algebraMap k K r := (σ).symm.commutes r
      simp only [RingHom.comp_apply]
      rw [h1, h2, ← h1, laurEmb_algebraMap, polyEmb_C, cycMap_C]
      exact congrArg MNSeries.C ((laurRot k m T).symm.commutes r).symm
    · rintro (_ | i | t)
      · simp only [RingHom.comp_apply]
        rw [cycInv_X, laurEmb_algebraMap, laurEmb_algebraMap,
          show (cycVarPerm m T).symm none = none from rfl, polyEmb_X_none, cycMap_piPow]
      · simp only [RingHom.comp_apply]
        rw [cycInv_X, laurEmb_algebraMap, laurEmb_algebraMap,
          show (cycVarPerm m T).symm (some (Sum.inl i)) =
            some (Sum.inl ((finRotate (m + 1)).symm i)) from rfl,
          polyEmb_X_some, polyEmb_X_some, cycMap_C, laurRho_X]
        rfl
      · simp only [RingHom.comp_apply]
        rw [cycInv_X, laurEmb_algebraMap, laurEmb_algebraMap,
          show (cycVarPerm m T).symm (some (Sum.inr t)) = some (Sum.inr t) from rfl,
          polyEmb_X_some, cycMap_C, laurRho_X]
        rfl
  refine IsFractionRing.ringHom_ext (A := MvPolynomial (CycVar m T) k) fun p => ?_
  have hp := RingHom.congr_fun h p
  rwa [RingHom.comp_apply, RingHom.comp_apply] at hp

/-- The image of `S` in `Mat_h(L((π)))` is the cyclic matrix `Z` with `π` in the corner. -/
theorem shiftS_map : (shiftS k m T).map (laurEmb k m T) = cycZ L m := by
  ext p q
  simp only [Matrix.map_apply, shiftS_apply, cycZ]
  split_ifs <;> simp [laurEmb_bVar]

/-- `ι` carries `𝒟` into the cyclic algebra over `L((π))`. -/
theorem map_mem_cycS {X : Mat} (hX : X ∈ cycText k m T) :
    X.map (laurEmb k m T) ∈ cycS (laurRho k m T) (m := m) := by
  have h := congrArg (fun Y => Y.map (laurEmb k m T)) ((mem_cycText k m T).mp hX)
  simp only [Matrix.map_mul, shiftS_map, Matrix.map_map] at h
  change cycZ L m * _ = _ * cycZ L m
  rw [h, Matrix.map_map]
  congr 2
  funext x
  exact RingHom.congr_fun (laurEmb_cycInv k m T) x

/-- (Lemma 5.27.) A nonzero element of `𝒟` is an invertible matrix. -/
theorem isUnit_of_mem_cycText {X : Mat} (hX : X ∈ cycText k m T) (hX0 : X ≠ 0) :
    IsUnit X := by
  have hmap : X.map (laurEmb k m T) ≠ 0 := fun h => hX0 (by
    ext p q
    have h1 := congrFun (congrFun h p) q
    rw [Matrix.map_apply, Matrix.zero_apply, map_eq_zero] at h1
    exact h1)
  obtain ⟨u, hu⟩ := isUnit_of_cycS (laurRho k m T) (map_mem_cycS k m T hX) hmap
  refine (isUnit_iff_mulVec_eq_zero X).mpr fun v hv => ?_
  have h2 : X.map (laurEmb k m T) *ᵥ (laurEmb k m T ∘ v) = 0 := by
    funext p
    rw [← RingHom.map_mulVec, hv, Pi.zero_apply, map_zero, Pi.zero_apply]
  have h3 : laurEmb k m T ∘ v = 0 := by
    rw [← hu] at h2
    have h4 := congrArg
      (fun w => (↑(u⁻¹) : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) *ᵥ w) h2
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h4
    exact h4
  funext p
  exact (map_eq_zero _).mp (congrFun h3 p)

/-- (Lemma 5.27.) The inverse of an element of `𝒟` lies in `𝒟`. -/
theorem inv_mem_cycText {U V : Mat} (hU : U ∈ cycText k m T) (hVU : V * U = 1)
    (hUV : U * V = 1) : V ∈ cycText k m T := by
  have h : shiftS k m T * U = U.map (cycInv k m T) * shiftS k m T := hU
  rw [mem_cycText]
  have h1 : V.map (cycInv k m T) * U.map (cycInv k m T) = 1 := by
    rw [← Matrix.map_mul, hVU, Matrix.map_one _ (map_zero _) (map_one _)]
  calc shiftS k m T * V
      = V.map (cycInv k m T) * U.map (cycInv k m T) * shiftS k m T * V := by rw [h1, one_mul]
    _ = V.map (cycInv k m T) * (shiftS k m T * U * V) := by
        rw [mul_assoc _ _ (shiftS k m T), ← h]
        simp only [mul_assoc]
    _ = _ := by rw [mul_assoc, hUV, mul_one]

/-- (Lemma 5.27.) **`𝒟` is a division ring.** -/
noncomputable instance cycText.instDivisionRing : DivisionRing (cycText k m T) :=
  DivisionRing.ofIsUnitOrEqZero fun X => by
    by_cases h : X = 0
    · exact Or.inr h
    · left
      have hX0 : (X : Mat) ≠ 0 := fun h' => h (Subtype.ext h')
      obtain ⟨u, hu⟩ := isUnit_of_mem_cycText k m T X.2 hX0
      have hVU : (↑u⁻¹ : Mat) * (X : Mat) = 1 := by rw [← hu, Units.inv_mul]
      have hUV : (X : Mat) * (↑u⁻¹ : Mat) = 1 := by rw [← hu, Units.mul_inv]
      have hmem := inv_mem_cycText k m T X.2 hVU hUV
      exact ⟨⟨X, ⟨_, hmem⟩, Subtype.ext hUV, Subtype.ext hVU⟩, rfl⟩

end Counting.CyclicText
