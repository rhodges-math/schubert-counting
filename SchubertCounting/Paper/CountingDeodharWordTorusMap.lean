module

public import SchubertCounting.Paper.CountingDeodharWordFactors
public import SchubertCounting.Paper.CountingDeodharOpenPoints

/-! # The torus morphism for any reduced word -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA FlagVarieties SchubertIntersections Matrix

noncomputable section

universe u
variable {n : ℕ} {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "cs" => permutationCoxeterSystem n

/-- The ordinary Borel factor of the normalized first frame. -/
def richardsonPointUpper (a z : Equiv.Perm (Fin n)) (p : RichardsonCellRing k a z →ₐ[k] A) :
    Mat A :=
  richardsonPointFrame a z p * permBlock a.symm

/-- The upper frame times `P_a` is the frame of the point. -/
theorem richardsonPointUpper_mul_perm (a z : Equiv.Perm (Fin n))
    (p : RichardsonCellRing k a z →ₐ[k] A) :
    richardsonPointUpper a z p * permBlock a = richardsonPointFrame a z p := by
  rw [richardsonPointUpper, Matrix.mul_assoc, permBlock_mul, ← Equiv.Perm.inv_def, inv_mul_cancel,
    permBlock_one, Matrix.mul_one]

/-- The upper frame of a point is invertible upper triangular. -/
theorem richardsonPointUpper_inUpperBorel (a z : Equiv.Perm (Fin n))
    (p : RichardsonCellRing k a z →ₐ[k] A) :
    InUpperBorel (richardsonPointUpper a z p) := by
  let x := (richardsonCellAlgebraPoints a z p).val ∘ Sum.inl
  change InUpperBorel (cellMatrix a x * permBlock a.symm)
  rw [cellMatrix_eq_upper_perm, ← show (permBlock a : Mat A) = a.symm.toPEquiv.toMatrix from rfl,
    Matrix.mul_assoc, permBlock_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, permBlock_one,
        Matrix.mul_one]
  exact ⟨cellUpper_isUpperTriangular a x, fun i => by rw [cellUpper_diag]; exact isUnit_one⟩

/-- The upper frame commutes with base change. -/
theorem richardsonPointUpper_map (a z : Equiv.Perm (Fin n)) (p : RichardsonCellRing k a z →ₐ[k] A)
    (f : A →ₐ[k] B) :
    (richardsonPointUpper a z p).map f.toRingHom = richardsonPointUpper a z (f.comp p) := by
  rw [richardsonPointUpper, richardsonPointUpper, Matrix.map_mul, richardsonPointFrame_map,
      permBlock_map_hom]

/-- The Deodhar matrix of a word commutes with ring homomorphisms. -/
theorem deodharWordMatrix_map (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n))
    (f : A →+* B) (q : ℕ → A) :
    (deodharWordMatrix word z q).map f = deodharWordMatrix word z (f ∘ q) :=
  factorProd_map_hom f _ _ q

/-- The Deodhar matrix of a word depends only on the parameters `q_i` with `i` less than the
number of omissions. -/
theorem deodharWordMatrix_congr {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}
    (hred : (cs).IsReduced word) (hz : (cs).BruhatLE z ((cs).wordProd word)) {q r : ℕ → A}
    (h : ∀ i < (backwardScan word z).2.count false, q i = r i) :
    deodharWordMatrix word z q = deodharWordMatrix word z r := by
  have he (f : ℕ → A) := scan_permBlock_mul_factorProd (Q := A) word z f
  simp only [backwardScan_fst_eq_one hred hz, permBlock_one, Matrix.one_mul] at he
  unfold deodharWordMatrix
  rw [he q, he r, shearList_congr _ _ _ h]

/-- The number of omissions of the scan of a reduced word is the number of Deodhar parameters. -/
theorem deodharWord_omissionCount_eq {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}
    (hred : (cs).IsReduced word) (hz : (cs).BruhatLE z ((cs).wordProd word)) :
    (backwardScan word z).2.count false = paramCount ((cs).wordProd word) z :=
  (count_false_scan hred hz).trans (paramCount_eq hz).symm

variable (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n))
local notation "a" => CoxeterSystem.wordProd (permutationCoxeterSystem n) word
local notation "L" => DeodharTorusRing k a z
local notation "C" => RichardsonCellRing k a z

/-- The universal torus point of a reduced word gives a point of the Richardson cell whose first
flag is the flag of the word matrix. -/
theorem exists_deodharWordUniversalPoint (hred : (cs).IsReduced word)
    (hz : (cs).BruhatLE z a) :
    ∃ q : RichardsonCellIndex a z → L, (richardsonCellRelative a z q).IsUpperTriangular ∧
      matrixFlag (richardsonCellFirst a z q) (richardsonCellFirst_det_isUnit a z q) =
        matrixFlag (deodharWordMatrix word z (deodharTorusParams a z (AlgHom.id k L)))
          (deodharWordMatrix_det_isUnit hred hz (deodharTorusParams a z (AlgHom.id k L))) :=
  let q := deodharTorusParams a z (AlgHom.id k L)
  exists_richardsonCellPoint_of_frame a z (deodharWordMatrix word z q)
    (deodharWordMatrix_det_isUnit hred hz q)
    (deodharWordMatrix_inRichardson hred hz q (deodharTorusParams_isUnit a z (AlgHom.id k L)))

/-- The pullback of regular functions induced by the specified reduced word's torus chart. -/
def deodharWordTorusComorphism (hred : (cs).IsReduced word) (hz : (cs).BruhatLE z a) : C →ₐ[k] L :=
  let h := exists_deodharWordUniversalPoint (k := k) word z hred hz
  (richardsonCellAlgebraPoints a z).symm ⟨h.choose, h.choose_spec.1⟩

/-- The morphism represents the factor chart on every algebra point of the torus. -/
theorem deodharWordTorusComorphism_flag (hred : (cs).IsReduced word) (hz : (cs).BruhatLE z a)
    (f : L →ₐ[k] A) :
    let H := richardsonPointFrame a z (f.comp (deodharWordTorusComorphism word z hred hz))
    matrixFlag H
      (richardsonPointFrame_det_isUnit a z (f.comp (deodharWordTorusComorphism word z hred hz))) =
      matrixFlag (deodharWordMatrix word z (deodharTorusParams a z f))
        (deodharWordMatrix_det_isUnit hred hz (deodharTorusParams a z f)) := by
  let ρ : C →ₐ[k] L := deodharWordTorusComorphism word z hred hz
  let h := exists_deodharWordUniversalPoint (k := k) word z hred hz
  let e := richardsonCellAlgebraPoints (k := k) (A := L) a z
  have hρ : (e ρ).val = h.choose :=
      congrArg Subtype.val (e.apply_symm_apply ⟨h.choose, h.choose_spec.1⟩)
  have hFrame : richardsonPointFrame a z ρ = richardsonCellFirst a z h.choose :=
    congrArg (richardsonCellFirst a z) hρ
  have hU :=
      (matrixFlag_congr' hFrame (hg := richardsonPointFrame_det_isUnit a z ρ)).trans h.choose_spec.2
  have hMap := matrixFlag_eq_map_ringHom f.toRingHom _ _ hU
  have hFirst := richardsonPointFrame_map a z ρ f
  have hTorus :
      (deodharWordMatrix word z (deodharTorusParams a z (AlgHom.id k L))).map f.toRingHom =
        deodharWordMatrix word z (deodharTorusParams a z f) := by
    rw [deodharWordMatrix_map]
    change deodharWordMatrix word z (f ∘ deodharTorusParams a z (AlgHom.id k L)) = _
    rw [← deodharTorusParams_comp, AlgHom.comp_id]
  exact (matrixFlag_congr' hFirst).symm.trans (hMap.trans (matrixFlag_congr' hTorus))

end

end Counting
