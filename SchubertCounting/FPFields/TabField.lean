module

public import SchubertCounting.FPFields.TabCode

/-!
# Forced tables and inverses

The forced table `FPFields.ftab` at the input `z` is polynomial-time (`FPFields.forceTab_FP`),
and the inverse on codes (`FPFields.tinv`) through a forced table that codes the structure
constants of a basis computes the inverse (`FPFields.tinv_eltEnc`).
-/

@[expose] public section

namespace FPFields

open Complexity LinearProgramming FPLinearAlgebra Finset

/-- The forced table at the input `z`. -/
def ftab (P Nn : List Bool → ℕ) (T : List Bool → List Bool) (z : List Bool) : List Bool :=
  forceTab (P z) (Nn z) (T z)

/-- **Forcing tables is polynomial-time.** -/
theorem forceTab_FP {P Nn : List Bool → ℕ} {T : List Bool → List Bool} (hP : UnaryFn P)
    (hN : UnaryFn Nn) (hT : T ∈ FP) : (fun q => ftab P Nn T q) ∈ FP := by
  have hp1 := hP.comp pairFst_mem_FP
  have n1 := hN.comp pairFst_mem_FP
  have hi := (UnaryFn.idx.div n1).div n1
  have hj := (UnaryFn.idx.div n1).mod n1
  have hk := UnaryFn.idx.mod n1
  have hE := (((UnaryFn.const 1).sub hi).mul ((UnaryFn.const 1).sub ((hj.sub hk).add
    (hk.sub hj)))).add (((UnaryFn.const 1).sub ((UnaryFn.const 1).sub hi)).mul
      (tv_unary hp1 n1 (mem_FP_comp pairFst_mem_FP hT) hi hj hk))
  refine mem_FP_of_eq (flatMap_range_mem_FP' (e := fun q s => ucode (P q)
    (fEnt (P q) (Nn q) (T q) (s / Nn q / Nn q) (s / Nn q % Nn q) (s % Nn q) % P q))
    ((hN.mul hN).mul hN) (ucode_FP hp1 (hE.mod hp1))) fun q => ?_
  simp only [ftab, forceTab, tabEnc, fEnt, ZMod.val_natCast]

variable (P Nn : List Bool → ℕ) (T : List Bool → List Bool) [hF : ∀ z, Fact (P z).Prime]

/-- **The inverse on codes computes the inverse.** -/
theorem tinv_eltEnc (hP : UnaryFn P) (z : List Bool) {R : Type*} [Field R]
    [Algebra (ZMod (P z)) R] (B : Module.Basis (Fin (Nn z)) (ZMod (P z)) R) (h1 : bv B 0 = 1)
    (htab : ftab P Nn T z = tabEnc (P z) (Nn z) (tabOf B)) (a : R) :
    tinv P Nn (ftab P Nn T) hP z (eltEnc (P z) B a) = eltEnc (P z) B a⁻¹ := by
  classical
  set F := zmodCode P hP fun z => (hF z).out
  have hN := pos_of_bv h1
  have : NeZero (P z) := ⟨(hF z).out.ne_zero⟩
  by_cases ha : a = 0
  · subst ha
    simp only [tinv, isZeroS_eltEnc, decide_true, ↓reduceIte, inv_zero, zeroVecS_eltEnc B]
  let A : ℕ → ℕ → ZMod (P z) := fun l j => crd B (a * bv B j) l
  let y : ℕ → ZMod (P z) := fun l => if l = 0 then 1 else 0
  have hA : tmat (P z) (Nn z) (ftab P Nn T z) (eltEnc (P z) B a) = F.matEnc z A (Nn z) (Nn z) := by
    rw [htab, tmat_enc]; rfl
  have hy : oneVecS (P z) (Nn z) = F.vecEnc z y (Nn z) := by
    refine List.flatMap_congr fun l _ => ?_
    show _ = ucode (P z) (y l).val
    simp only [y]
    split_ifs
    · rw [ZMod.val_one_eq_one_mod]
    · rw [ZMod.val_zero]
  have hsol : Solves (K := ZMod (P z)) A (Nn z) (Nn z) (fun j => crd B a⁻¹ j) y :=
    fun l hl => solves_inv B hN h1 (mul_inv_cancel₀ ha) l hl
  have hfree : pivAt (gjRun (Nn z) (Nn z + 1) (augMat (K := ZMod (P z)) A y (Nn z))) (Nn z + 1)
      (rowStart (gjRun (Nn z) (Nn z + 1) (augMat (K := ZMod (P z)) A y (Nn z))) (Nn z)
        (Nn z + 1)) (Nn z) = rowStart (gjRun (Nn z) (Nn z + 1)
          (augMat (K := ZMod (P z)) A y (Nn z))) (Nn z) (Nn z + 1) := by
    by_contra hne
    exact not_solves_of_piv _ _ _ _ hne _ hsol
  have hx := solves_of_free _ _ _ _ hfree
  set x := solveVec (gjRun (Nn z) (Nn z + 1) (augMat (K := ZMod (P z)) A y (Nn z))) (Nn z)
    (rowStart (gjRun (Nn z) (Nn z + 1) (augMat (K := ZMod (P z)) A y (Nn z))) (Nn z) (Nn z + 1))
  have hinv : ∑ j ∈ range (Nn z), x j • bv B j = a⁻¹ :=
    eq_inv_of_mul_eq_one_right (mul_sum_eq_one B hN h1 a fun l hl => hx l hl)
  simp only [tinv, isZeroS_eltEnc, decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
  rw [hA, hy, F.solveS_enc A y, List.singleton_append, List.drop_succ_cons, List.drop_zero]
  refine List.flatMap_congr fun l hl => ?_
  rw [← hinv, crd_sum_smul B x (List.mem_range.mp hl)]
  rfl

end FPFields
