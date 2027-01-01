module

public import SchubertCounting.Paper.CountingRankRoundCycMem
public import Mathlib.FieldTheory.Finite.Extension

/-!
# The cyclic division algebra used for the split transfer

The existing cyclic division ring is used with a finite constant extension
and the Laurent wrap parameter. A matrix in this ring is determined by its
first column. Its other entries are the cyclic conjugates of that column,
with one wrap factor on the wrapped entries.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Cyclic

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {m : ℕ}

/-- The coefficient endomorphism defining the cyclic algebra is inverse
to the chosen cyclic generator. -/
def scalarCyclicRho (σ : L ≃ₐ[k] L) : L →+* L := σ⁻¹.toRingHom

/-- The wrapped cyclic matrix with prescribed first column. -/
noncomputable def cyclicLaurMatrix (σ : L ≃ₐ[k] L) (c : Fin (m + 1) → Laur L) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L) :=
  fun p q => cycMap (σ ^ (q : ℕ)).toRingHom (c (p - q)) *
    (if p < q then piPow 1 else 1)

private theorem mapCoeffHom_piPow {D E : Type*} [DivisionRing D] [DivisionRing E]
    (φ : D →+* E) (j : ℤ) :
    MNSeries.mapCoeffHom φ (piPow j : Laur D) = (piPow j : Laur E) := by
  apply laur_ext
  intro q
  change φ (coeffL (piPow j : Laur D) q) = _
  rw [coeffL_piPow, coeffL_piPow]
  split_ifs <;> simp

private theorem scalarCyclicWrap (p q : Fin (m + 1)) :
    ((if p = 0 then piPow 1 else 1) * (if p - 1 < q then piPow 1 else 1) : Laur L) =
      (if p < q + 1 then piPow 1 else 1) * (if q = Fin.last m then piPow 1 else 1) := by
  let φ : Laur L →+* Laur (SkewD L 0) := MNSeries.mapCoeffHom (constD L 0)
  apply φ.injective
  change MNSeries.mapCoeffHom (constD L 0) _ = MNSeries.mapCoeffHom (constD L 0) _
  simpa only [map_mul, apply_ite (MNSeries.mapCoeffHom (constD L 0)), map_one, mapCoeffHom_piPow]
    using cycZ_factor (L := L) (r := 0) p q

private theorem cyclicPow_step (σ : L ≃ₐ[k] L) (hσ : σ ^ (m + 1) = 1)
    (q : Fin (m + 1)) :
    σ⁻¹ * σ ^ ((q + 1 : Fin (m + 1)) : ℕ) = σ ^ (q : ℕ) := by
  rw [Fin.val_add_one]
  split_ifs with hq
  · rw [hq, Fin.val_last, pow_zero, mul_one]
    exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hσ])).symm
  · rw [pow_succ', inv_mul_cancel_left]

private theorem cyclicMap_step (σ : L ≃ₐ[k] L) (hσ : σ ^ (m + 1) = 1)
    (q : Fin (m + 1)) (c : Laur L) :
    cycMap (scalarCyclicRho σ) (cycMap (σ ^ ((q + 1 : Fin (m + 1)) : ℕ)).toRingHom c) =
      cycMap (σ ^ (q : ℕ)).toRingHom c := by
  apply laur_ext
  intro i
  exact congrArg (fun τ : L ≃ₐ[k] L => τ (coeffL c i)) (cyclicPow_step σ hσ q)

/-- The wrapped cyclic coordinates give elements of the cyclic division ring. -/
theorem cyclicLaurMatrix_mem (σ : L ≃ₐ[k] L) (hσ : σ ^ (m + 1) = 1)
    (c : Fin (m + 1) → Laur L) : cyclicLaurMatrix σ c ∈ cycS (scalarCyclicRho σ) := by
  show cycZ L m * cyclicLaurMatrix σ c =
    (cyclicLaurMatrix σ c).map (cycMap (scalarCyclicRho σ)) * cycZ L m
  apply Matrix.ext
  intro p q
  rw [cycZ_mul_apply, mul_cycZ_apply, Matrix.map_apply]
  simp only [cyclicLaurMatrix, map_mul, apply_ite (cycMap _), cycMap_piPow, map_one,
    cyclicMap_step σ hσ]
  have hidx : p - (q + 1) = p - 1 - q := by rw [sub_add_eq_sub_sub, sub_right_comm]
  rw [hidx, ← mul_assoc, ite_piPow_comm, mul_assoc, mul_assoc, scalarCyclicWrap (L := L)]

/-- The first column of the cyclic matrix is the coefficient vector. -/
@[simp] theorem cyclicLaurMatrix_first_col (σ : L ≃ₐ[k] L) (c : Fin (m + 1) → Laur L)
    (p : Fin (m + 1)) : cyclicLaurMatrix σ c p 0 = c p := by
  have hp : ¬p < (0 : Fin (m + 1)) := not_lt_of_ge (Fin.zero_le p)
  rw [cyclicLaurMatrix, Fin.val_zero, pow_zero, sub_zero, ite_eq_right hp, mul_one]
  apply laur_ext
  intro i
  rfl

/-- The first column determines a member of the cyclic division ring. -/
theorem scalarCyclic_ext (σ : L ≃ₐ[k] L)
    {X Y : cycS (scalarCyclicRho σ) (m := m)}
    (h : ∀ p, (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) p 0 =
      (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) p 0) :
    X = Y := by
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply Matrix.ext
  intro p q
  have he := cycWt_diag (scalarCyclicRho σ) (X - Y).property
    (p := p - q) (q := 0) (p' := p) (q' := q) (by rw [sub_zero])
  apply he.1.mpr
  change (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) (p - q) 0 -
    (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) (p - q) 0 = 0
  rw [h, sub_self]

/-- Every element of the cyclic division ring is the wrapped cyclic matrix
of its first column. -/
theorem scalarCyclic_eq_cyclicLaurMatrix (σ : L ≃ₐ[k] L) (hσ : σ ^ (m + 1) = 1)
    (X : cycS (scalarCyclicRho σ) (m := m)) :
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) =
      cyclicLaurMatrix σ (fun p => (↑X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) p 0) := by
  let c (p : Fin (m + 1)) := (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) p 0
  let Y : cycS (scalarCyclicRho σ) (m := m) :=
    ⟨cyclicLaurMatrix σ c, cyclicLaurMatrix_mem σ hσ c⟩
  have he : X = Y := by
    apply scalarCyclic_ext σ
    intro p
    exact (cyclicLaurMatrix_first_col σ c p).symm
  exact congrArg Subtype.val he

end Cyclic

section FiniteField

variable (k : Type*) [Field k] [Finite k] [CharP k 2] (m : ℕ)

/-- The finite constant extension of degree `m + 1`. -/
abbrev binaryCyclicConstant := FiniteField.Extension k 2 (m + 1)

/-- The cyclic generator of the finite constant extension. -/
noncomputable def binaryCyclicFrob : binaryCyclicConstant k m ≃ₐ[k] binaryCyclicConstant k m :=
  FiniteField.Extension.frob k 2 (m + 1)

/-- The cyclic division ring over the finite constant extension. -/
noncomputable abbrev binaryCyclicDivision :=
  cycS (scalarCyclicRho (binaryCyclicFrob k m)) (m := m)

/-- The injective splitting representation over the Laurent constant field. -/
noncomputable def binaryCyclicSplit : binaryCyclicDivision k m →+*
    Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur (binaryCyclicConstant k m)) :=
  Subring.subtype _

end FiniteField

end Counting
