module

public import SchubertCounting.Paper.CountingFPSkewRep

/-!
# Canonical arithmetic on codes

The elimination over `𝔻_K` calls three operations on full canonical forms: the canonical
form of a given representation, the product and the inverse.
`Counting.SkewFP.CanonOps F G D` collects string functions for them, over the
coded field `F` with `G z` generators, at the code width of dimension `D z`, that are
polynomial-time and compute canonical forms of the series in question whenever their Hankel ranks
are at most `D z` (so that the results fit the codes). The order is the Magnus order at the given
integer costs.

From these, the difference (the canonical form of the direct sum,
`Counting.SkewFP.CanonOps.subS`) and the canonical forms of the entries of an affine pencil
(`Counting.SkewFP.CanonOps.affS`) are polynomial-time on codes, with the representations of
`Counting.SkewFP.diffRepS` and `Counting.SkewFP.affRepS`.
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity Matrix

/-- The word coefficients of a series over the coded field at the input `z`. -/
noncomputable abbrev wco (F : FieldCode) (z : List Bool) (g : ℕ) {a : Fin g → ℤ}
    (x : SeriesField (F.K z) (Fin g) a) : List (Fin g × Bool) → F.K z :=
  (CentralCoeffs.free (F.K z) a).wordCoeff x

/-- **Polynomial-time canonical arithmetic on codes**: the canonical form of a representation,
the product and the inverse, each correct whenever the Hankel rank of the result is at most
`D z`. -/
structure CanonOps (F : FieldCode) (G D : List Bool → ℕ)
    (A : (z : List Bool) → Fin (G z) → ℤ := fun _ _ => 0) where
  /-- The canonical form of a representation given by its code at width `2 D`. -/
  formS : List Bool → List Bool → List Bool
  /-- The product. -/
  mulS : List Bool → List Bool → List Bool → List Bool
  /-- The inverse. -/
  invS : List Bool → List Bool → List Bool
  /-- `formS` is polynomial-time. -/
  formS_FP : ∀ {Z X : List Bool → List Bool}, Z ∈ FP → X ∈ FP →
    (fun q => formS (Z q) (X q)) ∈ FP
  /-- `mulS` is polynomial-time. -/
  mulS_FP : ∀ {Z X Y : List Bool → List Bool}, Z ∈ FP → X ∈ FP → Y ∈ FP →
    (fun q => mulS (Z q) (X q) (Y q)) ∈ FP
  /-- `invS` is polynomial-time. -/
  invS_FP : ∀ {Z X : List Bool → List Bool}, Z ∈ FP → X ∈ FP →
    (fun q => invS (Z q) (X q)) ∈ FP
  /-- `formS` computes a full canonical form. -/
  formS_spec : ∀ (z : List Bool) {d : ℕ} (Rp : LinRep (F.K z) (Fin (G z) × Bool) (Fin d))
    (x : SeriesField (F.K z) (Fin (G z)) (A z)), d ≤ 2 * D z → wco F z (G z) x = Rp.eval →
    hankelRank (wco F z (G z) x) ≤ D z →
    ∃ X, IsCanonOf (A z) X x ∧
      formS z (repCode F z (G z) (2 * D z) Rp) = canonCode F z (G z) (D z) X
  /-- `mulS` computes the full canonical form of the product. -/
  mulS_spec : ∀ (z : List Bool) (X₁ X₂ : CanonData (Fin (G z) × Bool) (F.K z))
    (x₁ x₂ : SeriesField (F.K z) (Fin (G z)) (A z)), IsCanonOf (A z) X₁ x₁ → IsCanonOf (A z) X₂ x₂ →
    X₁.dim ≤ D z → X₂.dim ≤ D z → hankelRank (wco F z (G z) (x₁ * x₂)) ≤ D z →
    ∃ X, IsCanonOf (A z) X (x₁ * x₂) ∧ mulS z (canonCode F z (G z) (D z) X₁)
      (canonCode F z (G z) (D z) X₂) = canonCode F z (G z) (D z) X
  /-- `invS` computes the full canonical form of the inverse. -/
  invS_spec : ∀ (z : List Bool) (X₁ : CanonData (Fin (G z) × Bool) (F.K z))
    (x : SeriesField (F.K z) (Fin (G z)) (A z)), IsCanonOf (A z) X₁ x → x ≠ 0 → X₁.dim ≤ D z →
    hankelRank (wco F z (G z) x⁻¹) ≤ D z →
    ∃ X, IsCanonOf (A z) X x⁻¹ ∧ invS z (canonCode F z (G z) (D z) X₁) = canonCode F z (G z) (D z) X

variable {F : FieldCode} {G D : List Bool → ℕ}

/-! ### Polynomial time of the builders -/

/-- The difference representation on codes is polynomial-time. -/
theorem diffRepS_FP {Z S₁ S₂ : List Bool → List Bool} {Gg Dd : List Bool → ℕ} (hZ : Z ∈ FP)
    (hS₁ : S₁ ∈ FP) (hS₂ : S₂ ∈ FP) (hG : UnaryFn Gg) (hD : UnaryFn Dd) :
    (fun q => diffRepS F (Z q) (Gg q) (Dd q) (S₁ q) (S₂ q)) ∈ FP := by
  have hZ' : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hS₁' : (fun y => S₁ (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hS₁
  have hS₂' : (fun y => S₂ (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hS₂
  have hG' := hG.comp pairFst_mem_FP
  have hD' := hD.comp pairFst_mem_FP
  have hu₁' := (uval_unary hS₁).comp pairFst_mem_FP
  have hu₂' := (uval_unary hS₂).comp pairFst_mem_FP
  have ht := UnaryFn.idx
  have hzero : (fun y => F.zero (Z (pairFst y))) ∈ FP := mem_FP_comp hZ' F.zero_FP
  have hR : UnaryFn fun q => 2 * Dd q := (UnaryFn.const 2).mul hD
  have hR' : UnaryFn fun y => 2 * Dd (pairFst y) := (UnaryFn.const 2).mul hD'
  have hRR' : UnaryFn fun y => 2 * Dd (pairFst y) * (2 * Dd (pairFst y)) := hR'.mul hR'
  have hDD' : UnaryFn fun y => Dd (pairFst y) * Dd (pairFst y) := hD'.mul hD'
  have hl := ht.div hRR'
  have hv := ht.mod hRR'
  have hi := hv.div hR'
  have hj := hv.mod hR'
  have htr₁ := transOff_unary (F := F) hZ' hG' hD'
  have htm := termOff_unary (F := F) hZ' hG' hD'
  have hst := startOff_unary hG' hD'
  unfold diffRepS
  refine Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (ucode_FP ((hR.add (UnaryFn.const 1))) ((uval_unary hS₁).add (uval_unary hS₂)))
    (flatMap_range_mem_FP' hR ?_)) (flatMap_range_mem_FP'
      ((((UnaryFn.const 2).mul hG).mul (hR.mul hR))) ?_)) (flatMap_range_mem_FP' hR ?_)
  · exact FPPred.ite_mem_FP (FPPred.lt ht hu₁') (entAt_FP hZ' hS₁' hst ht)
      (FPPred.ite_mem_FP (FPPred.lt ht (hu₁'.add hu₂')) (entAt_FP hZ' hS₂' hst (ht.sub hu₁'))
        hzero)
  · unfold diffTransEnt
    exact FPPred.ite_mem_FP ((FPPred.lt hi hu₁').and (FPPred.lt hj hu₁'))
      (entAt_FP hZ' hS₁' htr₁ ((hl.mul hDD').add ((hi.mul hD').add hj)))
      (FPPred.ite_mem_FP ((FPPred.le hu₁' hi).and ((FPPred.lt hi (hu₁'.add hu₂')).and
        ((FPPred.le hu₁' hj).and (FPPred.lt hj (hu₁'.add hu₂')))))
        (entAt_FP hZ' hS₂' htr₁ ((hl.mul hDD').add (((hi.sub hu₁').mul hD').add
          (hj.sub hu₁')))) hzero)
  · exact FPPred.ite_mem_FP (FPPred.lt ht hu₁') (entAt_FP hZ' hS₁' htm ht)
      (FPPred.ite_mem_FP (FPPred.lt ht (hu₁'.add hu₂'))
        (F.sub_FP hZ' hzero (entAt_FP hZ' hS₂' htm (ht.sub hu₁'))) hzero)

/-- The affine representation on codes is polynomial-time. -/
theorem affRepS_FP {Z C₀ : List Bool → List Bool} {CS : List Bool → ℕ → List Bool}
    {Gg R : List Bool → ℕ} (hZ : Z ∈ FP) (hC₀ : C₀ ∈ FP)
    (hCS : (fun y => CS (pairFst y) (pairSnd y).length) ∈ FP) (hG : UnaryFn Gg)
    (hR : UnaryFn R) :
    (fun q => affRepS F (Z q) (Gg q) (R q) (C₀ q) (CS q)) ∈ FP := by
  have hZ' : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hR' := hR.comp pairFst_mem_FP
  have ht := UnaryFn.idx
  have hzero : (fun y => F.zero (Z (pairFst y))) ∈ FP := mem_FP_comp hZ' F.zero_FP
  have hone : (fun y => F.one (Z (pairFst y))) ∈ FP := mem_FP_comp hZ' F.one_FP
  have hRR' : UnaryFn fun y => R (pairFst y) * R (pairFst y) := hR'.mul hR'
  have hcs : (fun y => CS (pairFst y) ((pairSnd y).length / (R (pairFst y) * R (pairFst y))))
      ∈ FP := by
    have hp := mem_FP_pair pairFst_mem_FP ((ht.div hRR').replicate_mem_FP true)
    refine mem_FP_of_eq (mem_FP_comp hp hCS) fun y => ?_
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  unfold affRepS
  refine Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (ucode_FP (hR.add (UnaryFn.const 1)) (UnaryFn.const 2))
    (flatMap_range_mem_FP' hR ?_)) (flatMap_range_mem_FP'
      ((((UnaryFn.const 2).mul hG).mul (hR.mul hR))) ?_)) (flatMap_range_mem_FP' hR ?_)
  · exact FPPred.ite_mem_FP (FPPred.eq ht (UnaryFn.const 0)) hone hzero
  · exact FPPred.ite_mem_FP (FPPred.eq (ht.mod hRR') (UnaryFn.const 1)) hcs hzero
  · exact FPPred.ite_mem_FP (FPPred.eq ht (UnaryFn.const 0)) (mem_FP_comp pairFst_mem_FP hC₀)
      (FPPred.ite_mem_FP (FPPred.eq ht (UnaryFn.const 1)) hone hzero)

/-! ### Differences and affine entries -/

namespace CanonOps

variable {A : (z : List Bool) → Fin (G z) → ℤ} (O : CanonOps F G D A)

/-- **The difference on codes**: the canonical form of the difference
representation. -/
def subS (z s₁ s₂ : List Bool) : List Bool := O.formS z (diffRepS F z (G z) (D z) s₁ s₂)

/-- **The canonical form of an affine entry on codes**. -/
def affS (z c₀ : List Bool) (cs : ℕ → List Bool) : List Bool :=
  O.formS z (affRepS F z (G z) (2 * D z) c₀ cs)

/-- The difference on codes is polynomial-time. -/
theorem subS_FP (hG : UnaryFn G) (hD : UnaryFn D) {Z X Y : List Bool → List Bool}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) : (fun q => O.subS (Z q) (X q) (Y q)) ∈ FP :=
  O.formS_FP hZ (diffRepS_FP hZ hX hY (hG.comp hZ) (hD.comp hZ))

/-- The canonical form of an affine entry on codes is polynomial-time. -/
theorem affS_FP (hG : UnaryFn G) (hD : UnaryFn D) {Z C₀ : List Bool → List Bool}
    {CS : List Bool → ℕ → List Bool} (hZ : Z ∈ FP) (hC₀ : C₀ ∈ FP)
    (hCS : (fun y => CS (pairFst y) (pairSnd y).length) ∈ FP) :
    (fun q => O.affS (Z q) (C₀ q) (CS q)) ∈ FP :=
  O.formS_FP hZ (affRepS_FP hZ hC₀ hCS (hG.comp hZ) ((UnaryFn.const 2).mul (hD.comp hZ)))

/-- **The difference on codes computes the canonical form of the difference.** -/
theorem subS_spec (z : List Bool) {X₁ X₂ : CanonData (Fin (G z) × Bool) (F.K z)}
    {x₁ x₂ : SeriesField (F.K z) (Fin (G z)) (A z)} (h₁ : IsCanonOf (A z) X₁ x₁)
    (h₂ : IsCanonOf (A z) X₂ x₂) (hd₁ : X₁.dim ≤ D z) (hd₂ : X₂.dim ≤ D z)
    (hr : hankelRank (wco F z (G z) (x₁ - x₂)) ≤ D z) :
    ∃ X, IsCanonOf (A z) X (x₁ - x₂) ∧ O.subS z (canonCode F z (G z) (D z) X₁)
      (canonCode F z (G z) (D z) X₂) = canonCode F z (G z) (D z) X := by
  rw [subS, diffRepS_eq X₁ X₂ hd₁ hd₂]
  exact O.formS_spec z (diffRep X₁ X₂) (x₁ - x₂) (by omega)
    (wordCoeff_diff_rep (A z) h₁.eval h₂.eval) hr

/-- **The canonical form of an affine entry on codes** is a canonical form of
`c₀ + ∑_ℓ c_ℓ [ℓ]`, for `D z ≥ 2`. -/
theorem affS_spec (z : List Bool) (hD2 : 2 ≤ D z) (c₀ : F.K z) (c : Fin (G z) × Bool → F.K z)
    {cs : ℕ → List Bool} (hcs : ∀ l (h : l < 2 * G z), cs l = F.enc z (c (letOf l h))) :
    ∃ X, IsCanonOf (A z) X (affSeries (A z) c₀ c) ∧
      O.affS z (F.enc z c₀) cs = canonCode F z (G z) (D z) X := by
  rw [affS, affRepS_eq (by omega) c₀ c hcs]
  refine O.formS_spec z (affRep c₀ c) _ (by omega) (wordCoeff_affSeries c₀ c) ?_
  rw [wco, wordCoeff_affSeries]
  refine (LinRep.hankelRank_eval_le (affRep c₀ c)).trans ?_
  simp only [Fintype.card_fin]
  exact_mod_cast hD2

end CanonOps

end SkewFP

end Counting
