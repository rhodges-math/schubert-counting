module

public import SchubertCounting.Paper.CountingFPCanonCancel

/-!
# Matrix entry arithmetic on field codes

A matrix product entry is a field dot product over a unary bounded range. Using the same
entry computation for each factor gives the products in the simultaneous return recursion.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- An array of field codes with a polynomial-time entry function. -/
def EntriesFP (A : List Bool → ℕ → ℕ → List Bool) : Prop :=
  ∀ {C : List Bool → List Bool} {I J : List Bool → ℕ}, C ∈ FP → UnaryFn I → UnaryFn J →
    (fun q => A (C q) (I q) (J q)) ∈ FP

/-- A matrix product entry on codes. -/
def matMulAtS (F : FieldCode) (z : List Bool) (n : ℕ) (A B : ℕ → ℕ → List Bool)
    (i j : ℕ) : List Bool :=
  F.sumC z (fun k => F.mul z (A i k) (B k j)) n

/-- A product entry is the encoded entry of the matrix product. -/
theorem matMulAtS_enc {F : FieldCode} {z : List Bool} {m n o : ℕ}
    {A B : ℕ → ℕ → List Bool} (U : Matrix (Fin m) (Fin n) (F.K z))
    (V : Matrix (Fin n) (Fin o) (F.K z)) (i : Fin m) (j : Fin o)
    (hA : ∀ k : Fin n, A i k = F.enc z (U i k))
    (hB : ∀ k : Fin n, B k j = F.enc z (V k j)) :
    matMulAtS F z n A B i j = F.enc z ((U * V) i j) := by
  rw [matMulAtS, Matrix.mul_apply]
  exact sumC_fin F z fun k => by rw [hA k, hB k, F.mul_enc]

/-- Compositionally polynomial-time matrix entries are closed under product. -/
theorem EntriesFP.mul {F : FieldCode} {Z : List Bool → List Bool} {N : List Bool → ℕ}
    {A B : List Bool → ℕ → ℕ → List Bool} (hA : EntriesFP A) (hB : EntriesFP B)
    (hZ : Z ∈ FP) (hN : UnaryFn N) :
    EntriesFP fun q => matMulAtS F (Z q) (N q) (A q) (B q) := by
  intro C I J hC hI hJ
  have hC' := mem_FP_comp pairFst_mem_FP hC
  have hZ' := mem_FP_comp hC hZ
  have hZ₂ : (fun q => Z (C (pairFst q))) ∈ FP := mem_FP_comp hC' hZ
  exact F.sumC_FP (g := fun q k => F.mul (Z (C q)) (A (C q) (I q) k) (B (C q) k (J q)))
    hZ' (hN.comp hC) (F.mul_FP hZ₂ (hA hC' (hI.comp pairFst_mem_FP) UnaryFn.idx)
      (hB hC' UnaryFn.idx (hJ.comp pairFst_mem_FP)))

/-- The diagonal indicator written in the field code. -/
def diagEntryS (F : FieldCode) (z : List Bool) (i j : ℕ) : List Bool :=
  if i = j then F.one z else F.zero z

/-- The diagonal indicator codes the identity entry. -/
theorem diagEntryS_enc {F : FieldCode} {z : List Bool} {n : ℕ} (i j : Fin n) :
    diagEntryS F z i j = F.enc z ((1 : Matrix (Fin n) (Fin n) (F.K z)) i j) := by
  by_cases h : i = j
  · subst j
    rw [diagEntryS, ite_eq_left rfl, F.one_eq, Matrix.one_apply_eq]
  · rw [diagEntryS, ite_eq_right (fun he => h (Fin.ext he)), F.zero_eq, Matrix.one_apply_ne h]

/-- Writing the diagonal indicator is polynomial-time. -/
theorem diagEntryS_FP {F : FieldCode} {Z : List Bool → List Bool} {I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => diagEntryS F (Z q) (I q) (J q)) ∈ FP :=
  FPPred.ite_mem_FP (FPPred.eq hI hJ) (F.one_FP' hZ) (F.zero_FP' hZ)

end CanonFP
end Counting
