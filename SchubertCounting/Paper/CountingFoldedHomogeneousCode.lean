module

public import SchubertCounting.Paper.CountingFoldedConjugateCode
public import SchubertCounting.Paper.CountingFPRoundGal
public import SchubertCounting.Paper.CountingFPNormRankCode

/-! # Building the coded homogeneous tuple from the fixed field data -/

@[expose] public section

namespace Counting

open Complexity LinearProgramming FPLinearAlgebra Matrix

variable (F : FieldCode)

/-- The coded Vandermonde on the conjugates of the generator. -/
def foldedVandermondeCode (z α : List Bool) (frob : List Bool → List Bool) (n : ℕ) : List Bool :=
  LeadingCode.vandS F z n <|
    (List.range n).flatMap fun i => FPNormRank.roundFrobIter F z frob i α

/-- The Vandermonde code uses the successive powers of the given automorphism. -/
theorem foldedVandermondeCode_enc {k : Type*} [Field k] {z : List Bool}
    [Algebra k (F.K z)] (σ : F.K z ≃ₐ[k] F.K z) (α : F.K z)
    (frob : List Bool → List Bool) (hFrob : ∀ x, frob (F.enc z x) = F.enc z (σ x))
    (n : ℕ) :
    foldedVandermondeCode F z (F.enc z α) frob n =
      F.matEnc z (CanonFP.padRect (Matrix.vandermonde fun i : Fin n => (σ ^ i.val) α)) n n := by
  have hx : (List.range n).flatMap (fun i => FPNormRank.roundFrobIter F z frob i (F.enc z α)) =
      F.vecEnc z (fun i => (σ ^ i) α) n :=
    List.flatMap_congr fun i _ => FPNormRank.roundFrobIter_enc σ frob hFrob i α
  rw [foldedVandermondeCode, hx, LeadingCode.vandS_enc]
  refine List.flatMap_congr fun t ht => ?_
  have ht' : t < n * n := List.mem_range.mp ht
  have hi : t / n < n := Nat.div_lt_of_lt_mul ht'
  have hj : t % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero fun he => by simp [he] at ht')
  simp [CanonFP.padRect, hi, hj, Matrix.vandermonde_apply]

/-- The Vandermonde code is polynomial-time with polynomial-time Frobenius. -/
theorem foldedVandermondeCode_FP {Z A : List Bool → List Bool} {N : List Bool → ℕ}
    {Frob : List Bool → List Bool → List Bool} (hZ : Z ∈ FP) (hA : A ∈ FP) (hN : UnaryFn N)
    (hFrob : ∀ {C X : List Bool → List Bool}, C ∈ FP → X ∈ FP →
      (fun q => Frob (C q) (X q)) ∈ FP) :
    (fun q => foldedVandermondeCode F (Z q) (A q) (Frob (Z q)) (N q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hVec : (fun q => (List.range (N q)).flatMap
      (fun i => FPNormRank.roundFrobIter F (Z q) (Frob (Z q)) i (A q))) ∈ FP :=
    flatMap_range_mem_FP' hN (FPNormRank.roundFrobIter_FP hFrob hZ' hZ'
      (mem_FP_comp pairFst_mem_FP hA) UnaryFn.idx)
  exact LeadingCode.vandS_FP F hZ hVec hN

/-- A homogeneous matrix assembled by padding, conjugating, and inserting the wrap. -/
def foldedHomogeneousMatrixCode (z γ P β : List Bool) (b n f : ℕ) : List Bool :=
  foldedWrapCode F z (foldedConjugateCode F z P (foldedPaddedCode F z γ b n f) n) β n

/-- Row-major code of the entire homogeneous substitution. -/
def foldedHomogeneousCode (z γ α β : List Bool) (frob : List Bool → List Bool)
    (b n l : ℕ) : List Bool :=
  let P := foldedVandermondeCode F z α frob n
  (List.range (l * (n * n))).flatMap fun v =>
    F.ent z (foldedHomogeneousMatrixCode F z γ P β b n (v / (n * n))) n
      (v % (n * n) / n) (v % (n * n) % n)

/-- The homogeneous tuple is assembled in polynomial bit time. -/
theorem foldedHomogeneousCode_FP {Z G A B : List Bool → List Bool} {U N L : List Bool → ℕ}
    {Frob : List Bool → List Bool → List Bool}
    (hZ : Z ∈ FP) (hG : G ∈ FP) (hA : A ∈ FP) (hB : B ∈ FP)
    (hU : UnaryFn U) (hN : UnaryFn N) (hL : UnaryFn L)
    (hFrob : ∀ {C X : List Bool → List Bool}, C ∈ FP → X ∈ FP →
      (fun q => Frob (C q) (X q)) ∈ FP) :
    (fun q => foldedHomogeneousCode F (Z q) (G q) (A q) (B q) (Frob (Z q)) (U q) (N q) (L q))
      ∈ FP := by
  have hP := foldedVandermondeCode_FP F hZ hA hN hFrob
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hN' := hN.lift
  have hS := hN.mul hN
  have hRect := foldedPaddedCode_FP F hZ' (mem_FP_comp pairFst_mem_FP hG) hU.lift hN'
    (UnaryFn.idx.div hS.lift)
  have hQ := foldedConjugateCode_FP F hZ' (mem_FP_comp pairFst_mem_FP hP) hRect hN'
  have hWrapped := foldedWrapCode_FP F hZ' hQ (mem_FP_comp pairFst_mem_FP hB) hN'
  exact flatMap_range_mem_FP' (hL.mul hS)
    (F.ent_FP hZ' hWrapped hN' ((UnaryFn.idx.mod hS.lift).div hN')
      ((UnaryFn.idx.mod hS.lift).mod hN'))

/-- The field-valued expression computed by the homogeneous tuple code. -/
noncomputable def foldedRawHomogeneous {k : Type*} [Field k] {z : List Bool}
    [Algebra k (F.K z)] {b n l : ℕ} (σ : F.K z ≃ₐ[k] F.K z)
    (γ α β : F.K z) : Fin l → Matrix (Fin n) (Fin n) (F.K z) := fun f =>
  let P := Matrix.vandermonde fun i : Fin n => (σ ^ i.val) α
  let Q := P * foldedPadded (foldedRectFamily (b := b) γ f) * Ring.inverse P
  Matrix.of fun i j => Q i j * (if i < j then β else 1)

/-- Each stage of the coded homogeneous tuple agrees with its field-valued expression. -/
theorem foldedHomogeneousCode_enc {k : Type*} [Field k] {z : List Bool}
    [Algebra k (F.K z)] {b n l : ℕ} (σ : F.K z ≃ₐ[k] F.K z) (γ α β : F.K z)
    (frob : List Bool → List Bool) (hFrob : ∀ x, frob (F.enc z x) = F.enc z (σ x))
    (hγ : b + (l + 1) * n ≤ orderOf γ)
    (hα : Function.Injective (fun i : Fin n => (σ ^ i.val) α)) :
    foldedHomogeneousCode F z (F.enc z γ) (F.enc z α) (F.enc z β) frob b n l =
      FPNormRank.subCode F z l n (foldedRawHomogeneous F (b := b) σ γ α β) := by
  let P := Matrix.vandermonde fun i : Fin n => (σ ^ i.val) α
  have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr <|
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hα)
  unfold foldedHomogeneousCode FPNormRank.subCode
  refine List.flatMap_congr fun v hv => ?_
  have hv' := List.mem_range.mp hv
  have hf : v / (n * n) < l := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hv')
  have hn : 0 < n := Nat.pos_of_ne_zero fun he => by simp [he] at hv'
  have hi : v % (n * n) / n < n := Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hn hn))
  have hj : v % (n * n) % n < n := Nat.mod_lt _ hn
  let f : Fin l := ⟨v / (n * n), hf⟩
  rw [foldedVandermondeCode_enc F σ α frob hFrob, foldedHomogeneousMatrixCode,
    foldedPaddedCode_enc F z γ hγ f, foldedConjugateCode_enc F _ _ hP, foldedWrapCode_enc F _ β,
    FieldCode.ent_matEnc hi hj, FPNormRank.yAt, dite_eq_left ⟨hf, hi, hj⟩]
  simp [CanonFP.padRect, hi, Nat.mod_lt v hn, foldedRawHomogeneous, f, P]

end Counting
