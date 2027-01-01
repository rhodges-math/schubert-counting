module

public import SchubertCounting.FPFields.KummerRootStr
public import SchubertCounting.FPFields.AdjoinStr

/-!
# Adjoining a primitive root of unity on codes

Factor the sum of powers `1 + X + … + X^(l-1)`. The quotient table for the monic factor
describes a field containing a primitive `l`-th root of unity.
-/

@[expose] public section

namespace FPFields

open Complexity Finset FPLinearAlgebra LinearProgramming Polynomial

/-- The coefficient code of the sum of powers, with one extra slot. -/
def cycS (F : FieldCode) (z : List Bool) (l : ℕ) : List Bool :=
  (List.range (l + 1)).flatMap fun i => if i < l then F.one z else F.zero z

/-- The sum of powers is computed on codes. -/
theorem cycS_enc (F : FieldCode) (z : List Bool) (l : ℕ) :
    cycS F z l = polyEnc F z (cycPoly (F.K z) l) (l + 1) := by
  refine List.flatMap_congr fun i _ => ?_
  change (if i < l then F.one z else F.zero z) = F.enc z ((cycPoly (F.K z) l).coeff i)
  rw [cycPoly, finsetSum_coeff]
  simp [coeff_X_pow, F.one_eq, F.zero_eq, apply_ite (F.enc z)]

/-- The sum-of-powers code is polynomial-time. -/
theorem cycS_FP {F : FieldCode} {Z : List Bool → List Bool} {L : List Bool → ℕ}
    (hZ : Z ∈ FP) (hL : UnaryFn L) : (fun q => cycS F (Z q) (L q)) ∈ FP :=
  flatMap_range_mem_FP' (hL.add (UnaryFn.const 1)) (FPPred.ite_mem_FP
    (FPPred.lt UnaryFn.idx (hL.comp pairFst_mem_FP))
    (F.one_FP' (mem_FP_comp pairFst_mem_FP hZ)) (F.zero_FP' (mem_FP_comp pairFst_mem_FP hZ)))

variable (F : FieldCode) (P D : List Bool → ℕ) (T : List Bool → List Bool)
  (hP : UnaryFn P) [hF : ∀ z, Fact (P z).Prime]

/-- A factor of the sum of powers on codes. -/
noncomputable def cycFacS (z : List Bool) (l : ℕ) : List Bool :=
  facRun F P D T hP z l (cycS F z l)

/-- The degree of the factor at a valid input, clamped to at least one. -/
noncomputable def cycFacDeg (z : List Bool) (l : ℕ) : ℕ :=
  max 1 (degS F z (l + 1) (cycFacS F P D T hP z l))

/-- The factor code with only its occupied coefficient slots. -/
noncomputable def cycFacCode (z : List Bool) (l : ℕ) : List Bool :=
  (cycFacS F P D T hP z l).take ((cycFacDeg F P D T hP z l + 1) * F.w z)

/-- The table of the extension containing the primitive root of unity. -/
noncomputable def cycTable (z : List Bool) (l : ℕ) : List Bool :=
  adjoinTable F z (P z) (D z) (cycFacDeg F P D T hP z l) (T z) (cycFacCode F P D T hP z l)

/-- The code of the residue class of the variable in the cyclotomic quotient. -/
noncomputable def cycRootS (z : List Bool) (l : ℕ) : List Bool :=
  powModS F z (cycFacDeg F P D T hP z l) 1 (cycFacCode F P D T hP z l)

section Complexity

variable {F P D T hP} {Z : List Bool → List Bool} {L : List Bool → ℕ}
  (hD : UnaryFn D) (hT : T ∈ FP) (hZ : Z ∈ FP) (hL : UnaryFn L)
include hD hT hZ hL

/-- Factoring the sum of powers is polynomial-time. -/
theorem cycFacS_FP : (fun q => cycFacS F P D T hP (Z q) (L q)) ∈ FP :=
  facRun_FP hD hT hZ (cycS_FP (F := F) hZ hL) hL

/-- The factor degree is polynomial-time. -/
theorem cycFacDeg_unary : UnaryFn fun q => cycFacDeg F P D T hP (Z q) (L q) :=
  (UnaryFn.const 1).max (degS_unary hZ (cycFacS_FP hD hT hZ hL) (hL.add (UnaryFn.const 1)))

/-- The factor code with its own width is polynomial-time. -/
theorem cycFacCode_FP : (fun q => cycFacCode F P D T hP (Z q) (L q)) ∈ FP :=
  take_mem_FP (cycFacS_FP hD hT hZ hL)
    (((cycFacDeg_unary hD hT hZ hL).add (UnaryFn.const 1)).mul (F.w_unary.comp hZ))

/-- The cyclotomic quotient table is polynomial-time. -/
theorem cycTable_FP : (fun q => cycTable F P D T hP (Z q) (L q)) ∈ FP :=
  adjoinTable_FP hZ (hP.comp hZ) (hD.comp hZ) (cycFacDeg_unary hD hT hZ hL)
    (mem_FP_comp hZ hT) (cycFacCode_FP hD hT hZ hL)

/-- The code of the primitive root in the quotient is polynomial-time. -/
theorem cycRootS_FP : (fun q => cycRootS F P D T hP (Z q) (L q)) ∈ FP :=
  powModS_FP hZ (cycFacCode_FP hD hT hZ hL) (cycFacDeg_unary hD hT hZ hL) (UnaryFn.const 1)

end Complexity

variable {F P D T hP} {z : List Bool} [Algebra (ZMod (P z)) (F.K z)]
  (b : Module.Basis (Fin (D z)) (ZMod (P z)) (F.K z)) (h1 : bv b 0 = 1)
  (henc : ∀ a, F.enc z a = eltEnc (P z) b a) (ht : T z = tabEnc (P z) (D z) (tabOf b))
  {l : ℕ} (hl : l.Prime) (hl0 : (l : F.K z) ≠ 0)

include h1 henc ht hl hl0 in
/-- The factor of the sum of powers is monic and irreducible, of degree less than `l`. -/
theorem cycFac_spec :
    ∃ f : (F.K z)[X], f.Monic ∧ Irreducible f ∧ f ∣ cycPoly (F.K z) l ∧
      f.natDegree = cycFacDeg F P D T hP z l ∧ f.natDegree < l ∧
      cycFacCode F P D T hP z l = polyEnc F z f (cycFacDeg F P D T hP z l + 1) := by
  have hd := cycPoly_natDegree (K := F.K z) hl.ne_zero
  have hm := cycPoly_monic (K := F.K z) hl.ne_zero
  obtain ⟨f, hfm, hfi, hfd, hg⟩ := facRun_spec (F := F) (P := P) (Dd := D) (TK := T)
    (hP := hP) (N := l) (f := cycPoly (F.K z) l) z b henc ht h1 hm
    (by rw [hd]; exact Nat.sub_pos_of_lt hl.one_lt) (by rw [hd]; omega)
    (cycPoly_squarefree hl0)
  have hlt := natDegree_le_of_dvd hfd hm.ne_zero
  rw [hd] at hlt
  have hp := hfi.natDegree_pos
  have he : cycFacS F P D T hP z l = polyEnc F z f (l + 1) := by rw [cycFacS, cycS_enc, hg]
  have hed : cycFacDeg F P D T hP z l = f.natDegree := by
    rw [cycFacDeg, he, degS_polyEnc _ (by omega), max_eq_right hp]
  refine ⟨f, hfm, hfi, hfd, hed.symm, by omega, ?_⟩
  rw [cycFacCode, he, take_polyEnc _ (by omega)]

end FPFields
