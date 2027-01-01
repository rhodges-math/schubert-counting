module

public import SchubertCounting.Paper.CountingPreserveDetOrders

/-! # The auxiliary variable `Z` (the setting of §7.3)

The tuple of Construction 7.36 carries one more matrix `T_Z` than the active list; it is
reserved for the auxiliary variable `Z` of Proposition 7.48. A pencil `A` in the active
variables becomes a pencil `snocPencil A W` in the active variables and `Z`, with coefficient
`W` of `Z`; taking `W = 0`:

* the sum of the coefficient images of a right subspace is unchanged (`imgSum_snocPencil`);
* the evaluation at `(T, T_Z)` is the evaluation at `T` (`tensMat_snocPencil`);
* the generic evaluation is the image of the generic evaluation in the active variables under
  the inclusion `fracIncl` of division rings of central fractions (`sqGeneric_snocPencil`), so
  invertibility is unchanged.

Hence the conclusion of Proposition 7.40 for `(T, T_Z)` gives it for `T`
(`SquareTest.restrict`).
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields CentralMultivar FixedJoin

noncomputable section

variable {K R R₀ : Type*} [Field K] [DivisionRing R] [Algebra K R] [DivisionRing R₀]
  {m a n p s H : ℕ}

section Incl

variable (R) (m H)

/-- The entries of the first `m` generic matrices among those of `m + 1` generic matrices. -/
def varIncl : FoldedPassiveVar m H → FoldedPassiveVar (m + 1) H := fun v => (v.1.castSucc, v.2)

/-- The inclusion of generic entries is injective. -/
theorem varIncl_injective : Function.Injective (varIncl m H) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  simp only [varIncl, Prod.mk.injEq] at h
  rw [Fin.castSucc_inj.mp h.1, h.2]

/-- The inclusion of central polynomial rings induced by `varIncl`. -/
def polyIncl : Polys R (FoldedPassiveVar m H) →+* Polys R (FoldedPassiveVar (m + 1) H) :=
  AddMonoidAlgebra.mapDomainRingHom R (Finsupp.mapDomain.addMonoidHom (varIncl m H))

/-- The inclusion of central polynomial rings is injective. -/
theorem polyIncl_injective : Function.Injective (polyIncl R m H) :=
  AddMonoidAlgebra.mapDomain_injective (Finsupp.mapDomain_injective (varIncl_injective m H))

/-- The inclusion `𝔅(𝖦) ⊆ 𝔅(𝖦, Z)` of division rings of central fractions. -/
def fracIncl : Frac R (FoldedPassiveVar m H) →+* Frac R (FoldedPassiveVar (m + 1) H) :=
  lift (ofPoly.comp (polyIncl R m H)) fun _ hp => isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff (ofPoly.comp (polyIncl R m H))
      (ofPoly_injective.comp (polyIncl_injective R m H))).mpr hp)

variable {R m H}

/-- The inclusion of central fractions fixes the constants. -/
theorem fracIncl_const (x : R) :
    fracIncl R m H (foldedFractionConst x) = foldedFractionConst x := by
  change fracIncl R m H (ofPoly (AddMonoidAlgebra.single 0 x)) =
    ofPoly (AddMonoidAlgebra.single 0 x)
  rw [fracIncl, lift_ofPoly, RingHom.comp_apply]
  congr 1
  simp [polyIncl]

/-- The inclusion of central fractions fixes the constants, as ring maps. -/
theorem fracIncl_comp_const :
    (fracIncl R m H).comp foldedFractionConst = foldedFractionConst :=
  RingHom.ext fracIncl_const

/-- The inclusion sends the first `m` generic matrices to the first `m` of `m + 1`. -/
theorem fracIncl_tuple (j : Option (Fin m)) (x y : Fin H) :
    fracIncl R m H (scalarCentralTuple R m H j x y) =
      scalarCentralTuple R (m + 1) H (j.map Fin.castSucc) x y := by
  cases j with
  | none =>
    by_cases hxy : x = y <;> simp [scalarCentralTuple, optLetter, hxy]
  | some i =>
    change fracIncl R m H (ofPoly (AddMonoidAlgebra.single (Finsupp.single (i, x, y) 1) (1 : R))) =
      ofPoly (AddMonoidAlgebra.single (Finsupp.single (i.castSucc, x, y) 1) (1 : R))
    rw [fracIncl, lift_ofPoly, RingHom.comp_apply]
    congr 1
    simp [polyIncl, varIncl]

end Incl

section Snoc

variable {X : Type*}

/-- The pencil in the active variables and `Z` with coefficient `W` of `Z`. -/
def snocPencil (A : Option (Fin m) → Matrix (Fin a) (Fin a) X) (W : Matrix (Fin a) (Fin a) X) :
    Option (Fin (m + 1)) → Matrix (Fin a) (Fin a) X :=
  fun j => j.elim (A none) (Fin.lastCases W fun i => A (some i))

/-- The constant coefficient of the extended pencil. -/
@[simp] theorem snocPencil_none (A : Option (Fin m) → Matrix (Fin a) (Fin a) X) (W) :
    snocPencil A W none = A none := rfl

/-- The coefficients of the first `m` variables of the extended pencil. -/
@[simp] theorem snocPencil_castSucc (A : Option (Fin m) → Matrix (Fin a) (Fin a) X) (W)
    (i : Fin m) : snocPencil A W (some i.castSucc) = A (some i) := by
  simp [snocPencil]

/-- The coefficient of the last variable `Z` of the extended pencil. -/
@[simp] theorem snocPencil_last (A : Option (Fin m) → Matrix (Fin a) (Fin a) X) (W) :
    snocPencil A W (some (Fin.last m)) = W := by
  simp [snocPencil]

/-- Basis changes act on the coefficients of `snocPencil` termwise. -/
theorem snocPencil_change [Ring X] (A : Option (Fin m) → Matrix (Fin a) (Fin a) X) (W)
    (P Q : Matrix (Fin a) (Fin a) X) :
    (fun j => P * snocPencil A W j * Q) = snocPencil (fun i => P * A i * Q) (P * W * Q) := by
  funext j
  rcases j with _ | j
  · rfl
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp

end Snoc

/-- A zero coefficient of `Z`: the central tensor evaluation only sees the active letters. -/
theorem tensor_snocPencil_zero {E S : Type*} [DivisionRing E] [DivisionRing S] (φ : E →+* S)
    {k : ℕ} (C : Option (Fin m) → Matrix (Fin a) (Fin a) E)
    (Y : Option (Fin (m + 1)) → Matrix (Fin k) (Fin k) S) :
    divisionPencilTensor φ (snocPencil C 0) Y =
      divisionPencilTensor φ C (fun j => Y (j.map Fin.castSucc)) := by
  refine Matrix.ext fun x y => ?_
  simp [divisionPencilTensor, Fintype.sum_option, Fin.sum_univ_castSucc]

/-- With zero coefficient of `Z`, the evaluation at `(S, S_Z)` is the evaluation at `S`. -/
theorem tensMat_snocPencil {E : Type*} [DivisionRing E] [Algebra K E]
    (C : Option (Fin m) → Matrix (Fin a) (Fin a) E) (Y : Fin (m + 1) → Matrix (Fin p) (Fin p) K) :
    tensMat (snocPencil C 0) (optLetter Y) = tensMat C (optLetter fun i => Y i.castSucc) := by
  refine Matrix.ext fun x y => ?_
  simp [tensMat, Fintype.sum_option, Fin.sum_univ_castSucc, optLetter]

/-- With zero coefficient of `Z`, the generic evaluation is the image of the generic
evaluation in the active variables. -/
theorem sqGeneric_snocPencil (C : Option (Fin m) → Matrix (Fin a) (Fin a) R) :
    sqGeneric (snocPencil C 0) H = (sqGeneric C H).map (fracIncl R m H) := by
  rw [sqGeneric, tensor_snocPencil_zero]
  refine Matrix.ext fun x y => ?_
  simp only [sqGeneric, divisionPencilTensor, Matrix.map_apply, map_sum, map_mul,
    fracIncl_const, fracIncl_tuple]

private theorem mapL_mapL {A B C : Type*} [DivisionRing A] [DivisionRing B] [DivisionRing C]
    (f : B →+* C) (g : A →+* B) (x : Laur A) : mapL f (mapL g x) = mapL (f.comp g) x :=
  laur_ext fun j => by simp only [coeffL_mapL, RingHom.comp_apply]

/-- With zero coefficient of `Z`, `A(𝖦, Z)` is the image of `A(𝖦)`. -/
theorem genEval_snocPencil (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) :
    genEval (snocPencil A 0) H = (genEval A H).map (mapL (fracIncl R m H)) := by
  rw [genEval, letterTensorLaur, tensor_snocPencil_zero]
  refine Matrix.ext fun x y => ?_
  simp only [genEval, letterTensorLaur, divisionPencilTensor, Matrix.map_apply, map_sum, map_mul,
    mapL_mapL, fracIncl_comp_const, mapL_C, fracIncl_tuple]

/-- A zero coefficient of `Z` does not change the sum of the coefficient images. -/
theorem imgSum_snocPencil {E : Type*} [DivisionRing E]
    (C : Option (Fin m) → Matrix (Fin a) (Fin a) E)
    (U : Submodule Eᵐᵒᵖ (Fin a → E)) : imgSum (snocPencil C 0) U = imgSum C U := by
  unfold imgSum
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rcases j with _ | j
    · exact le_iSup_of_le (f := fun j => U.map (mulVecRight (C j))) none le_rfl
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · rintro _ ⟨v, -, rfl⟩
        simp [mulVecRight_apply]
      · simpa using le_iSup_of_le (f := fun j => U.map (mulVecRight (C j))) (some i) le_rfl
  · refine iSup_le fun j => ?_
    rcases j with _ | i
    · exact le_iSup_of_le (f := fun j => U.map (mulVecRight (snocPencil C 0 j))) none le_rfl
    · have h := le_iSup_of_le (f := fun j => U.map (mulVecRight (snocPencil C 0 j)))
        (some i.castSucc) le_rfl
      simpa using h

/-- **Restriction to the active variables.** The conclusion of Proposition 7.40 for the tuple
`(T, T_Z)` gives it for `T`, by taking the coefficient of `Z` to be zero. -/
theorem SquareTest.restrict {e₀ : R →+* R₀} {T : Fin m → Matrix (Fin n) (Fin n) K}
    {TZ : Matrix (Fin n) (Fin n) K}
    (hT : SquareTest e₀ (Fin.snoc (α := fun _ => Matrix (Fin n) (Fin n) K) T TZ) s H) :
    SquareTest e₀ T s H := by
  intro a ha A
  have h := hT a ha (snocPencil A 0)
  have hT' : (fun i : Fin m => (Fin.snoc (α := fun _ => Matrix (Fin n) (Fin n) K) T TZ)
      i.castSucc) = T := funext fun i => Fin.snoc_castSucc (α := fun _ => _) _ _ _
  have hmap : (fun i => (snocPencil A 0 i).map e₀) = snocPencil (fun i => (A i).map e₀) 0 := by
    funext j
    rcases j with _ | j
    · rfl
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp
  obtain ⟨h1, h2⟩ := h
  rw [sqGeneric_snocPencil, tensMat_snocPencil, hT'] at h1
  rw [tensMat_snocPencil, hT'] at h2
  have hu := SkewFields.isUnit_map_iff (fracIncl R m H) (sqGeneric A H)
  refine ⟨hu.symm.trans h1, h2.trans (forall_congr' fun U => ?_)⟩
  rw [hmap, imgSum_snocPencil]

end

end Counting.Preserve
