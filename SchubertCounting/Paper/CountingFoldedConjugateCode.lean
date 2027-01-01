module

public import SchubertCounting.Paper.CountingFoldedMatrixCode
public import SchubertCounting.Paper.CountingFoldedRectCode
public import SchubertCounting.Paper.CountingFoldedPadded

/-! # Coded padding, fixed conjugation, and the wrap -/

@[expose] public section

namespace Counting

open Complexity LinearProgramming FPLinearAlgebra Matrix

variable (F : FieldCode)

/-- Pad a coded rectangular test with zero columns. -/
def foldedPaddedCode (z γ : List Bool) (b h f : ℕ) : List Bool :=
  foldedMatrixCode h h fun i j =>
    if j < b then foldedRectEntryCode F z γ b h f i j else F.zero z

/-- Coded padding agrees with zero padding of the mathematical rectangle. -/
theorem foldedPaddedCode_enc (z : List Bool) (γ : F.K z) {b h l : ℕ}
    (hγ : b + (l + 1) * h ≤ orderOf γ) (f : Fin l) :
    foldedPaddedCode F z (F.enc z γ) b h f =
      F.matEnc z (CanonFP.padRect (foldedPadded (foldedRectFamily (b := b) (h := h) γ f))) h h := by
  apply foldedMatrixCode_enc
  intro i j
  by_cases hj : j.val < b
  · have he := foldedRectEntryCode_enc F z γ hγ f i ⟨j.val, hj⟩
    simpa only [foldedPadded, Matrix.of_apply, dite_eq_left hj, ite_eq_left hj] using he
  · simp [foldedPadded, hj, F.zero_eq]

/-- The padded interpolation test is polynomial-time on field codes. -/
theorem foldedPaddedCode_FP {Z G : List Bool → List Bool} {B H I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hG : G ∈ FP) (hB : UnaryFn B) (hH : UnaryFn H) (hI : UnaryFn I) :
    (fun q => foldedPaddedCode F (Z q) (G q) (B q) (H q) (I q)) ∈ FP := by
  apply foldedMatrixCode_FP hH hH
  intro C I' J hC hI' hJ
  have hZ' := mem_FP_comp hC hZ
  have hB' := hB.comp hC
  exact FPPred.ite_mem_FP (FPPred.lt hJ hB')
    (foldedRectEntryCode_FP F hZ' (mem_FP_comp hC hG) hB' (hH.comp hC) (hI.comp hC) hI' hJ)
    (F.zero_FP' hZ')

/-- Conjugate one coded square by a common coded matrix. -/
def foldedConjugateCode (z P A : List Bool) (n : ℕ) : List Bool :=
  let left := CanonFP.matMulAtS F z n (F.ent z P n) (F.ent z A n)
  foldedMatrixCode n n (CanonFP.matMulAtS F z n left (foldedInverseEntryCode F z P n))

/-- The code uses the indicated conjugation whenever the common matrix is invertible. -/
theorem foldedConjugateCode_enc {z : List Bool} {n : ℕ}
    (P A : Matrix (Fin n) (Fin n) (F.K z)) (hP : IsUnit P) :
    foldedConjugateCode F z (F.matEnc z (CanonFP.padRect P) n n)
      (F.matEnc z (CanonFP.padRect A) n n) n =
      F.matEnc z (CanonFP.padRect (P * A * Ring.inverse P)) n n := by
  apply foldedMatrixCode_enc
  intro i j
  apply CanonFP.matMulAtS_enc (P * A) (Ring.inverse P) i j
  · intro k
    apply CanonFP.matMulAtS_enc P A i k
    · intro q
      rw [FieldCode.ent_matEnc i.isLt q.isLt]
      simp [CanonFP.padRect, i.isLt, q.isLt]
    · intro q
      rw [FieldCode.ent_matEnc q.isLt k.isLt]
      simp [CanonFP.padRect, q.isLt, k.isLt]
  · intro k
    exact foldedInverseEntryCode_enc F P hP k j

/-- Conjugation uses a polynomial-time inverse solve and two matrix products. -/
theorem foldedConjugateCode_FP {Z P A : List Bool → List Bool} {N : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : P ∈ FP) (hA : A ∈ FP) (hN : UnaryFn N) :
    (fun q => foldedConjugateCode F (Z q) (P q) (A q) (N q)) ∈ FP := by
  have hp : CanonFP.EntriesFP (fun q => F.ent (Z q) (P q) (N q)) :=
    by
      intro C I J hC hI hJ
      exact F.ent_FP (mem_FP_comp hC hZ) (mem_FP_comp hC hP) (hN.comp hC) hI hJ
  have ha : CanonFP.EntriesFP (fun q => F.ent (Z q) (A q) (N q)) :=
    by
      intro C I J hC hI hJ
      exact F.ent_FP (mem_FP_comp hC hZ) (mem_FP_comp hC hA) (hN.comp hC) hI hJ
  have hi : CanonFP.EntriesFP (fun q => foldedInverseEntryCode F (Z q) (P q) (N q)) :=
    by
      intro C I J hC hI hJ
      exact foldedInverseEntryCode_FP F (mem_FP_comp hC hZ) (mem_FP_comp hC hP) (hN.comp hC) hI hJ
  let AP q := CanonFP.matMulAtS F (Z q) (N q)
    (F.ent (Z q) (P q) (N q)) (F.ent (Z q) (A q) (N q))
  have hpA : CanonFP.EntriesFP AP :=
    CanonFP.EntriesFP.mul (F := F) (A := fun q => F.ent (Z q) (P q) (N q))
      (B := fun q => F.ent (Z q) (A q) (N q)) hp ha hZ hN
  exact foldedMatrixCode_FP hN hN
    (CanonFP.EntriesFP.mul (F := F) (A := AP)
      (B := fun q => foldedInverseEntryCode F (Z q) (P q) (N q)) hpA hi hZ hN)

/-- Replace wrap one by the coded wrap scalar on entries above the cyclic cut. -/
def foldedWrapCode (z A β : List Bool) (n : ℕ) : List Bool :=
  foldedMatrixCode n n fun i j =>
    if i < j then F.mul z (F.ent z A n i j) β else F.ent z A n i j

/-- The wrap code agrees with multiplying exactly the entries above the cut. -/
theorem foldedWrapCode_enc {z : List Bool} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (F.K z)) (β : F.K z) :
    foldedWrapCode F z (F.matEnc z (CanonFP.padRect A) n n) (F.enc z β) n =
      F.matEnc z (CanonFP.padRect (Matrix.of fun i j => A i j * (if i < j then β else 1))) n n := by
  apply foldedMatrixCode_enc
  intro i j
  have he : F.ent z (F.matEnc z (CanonFP.padRect A) n n) n i.val j.val = F.enc z (A i j) := by
    rw [FieldCode.ent_matEnc i.isLt j.isLt]
    simp [CanonFP.padRect, i.isLt, j.isLt]
  change (if i.val < j.val then F.mul z (F.ent z _ n i.val j.val) (F.enc z β)
    else F.ent z _ n i.val j.val) = _
  rw [he]
  by_cases h : i < j
  · simp [h, show i.val < j.val from h, F.mul_enc]
  · simp [h, show ¬ i.val < j.val from h]

/-- The wrap uses only comparison and coded field multiplication. -/
theorem foldedWrapCode_FP {Z A B : List Bool → List Bool} {N : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : A ∈ FP) (hB : B ∈ FP) (hN : UnaryFn N) :
    (fun q => foldedWrapCode F (Z q) (A q) (B q) (N q)) ∈ FP := by
  apply foldedMatrixCode_FP hN hN
  intro C I J hC hI hJ
  have hZ' := mem_FP_comp hC hZ
  have he := F.ent_FP hZ' (mem_FP_comp hC hA) (hN.comp hC) hI hJ
  exact FPPred.ite_mem_FP (FPPred.lt hI hJ) (F.mul_FP hZ' he (mem_FP_comp hC hB)) he

end Counting
