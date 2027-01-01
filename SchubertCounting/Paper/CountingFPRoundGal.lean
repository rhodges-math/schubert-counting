module

public import SchubertCounting.FPLinearAlgebra.GaussJordanFP
public import SchubertCounting.Paper.CountingRankRoundSpan

/-!
# The matrix of conjugates for rounding

The entries of the cyclic-diagonal change of coordinates are successive Frobenius images of
the chosen basis vectors. This code works with any coded cyclic extension and basis.
-/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LinearProgramming

/-- Apply the coded Frobenius `i` times at the fixed field width. -/
def roundFrobIter (F : FieldCode) (z : List Bool) (frob : List Bool → List Bool)
    (i : ℕ) (x : List Bool) : List Bool :=
  loopN (fun _ a => fitTo (F.w z) (frob a)) i (fitTo (F.w z) x)

section Gal

variable {K : Type*} [Field K] {F : FieldCode} {z : List Bool} [Algebra K (F.K z)]
  (σ : F.K z ≃ₐ[K] F.K z) (frob : List Bool → List Bool)
  (hfrob : ∀ a, frob (F.enc z a) = F.enc z (σ a))

include hfrob in
/-- Iterated coded Frobenius agrees with the corresponding power of the automorphism. -/
theorem roundFrobIter_enc (i : ℕ) (x : F.K z) :
    roundFrobIter F z frob i (F.enc z x) = F.enc z ((σ ^ i) x) := by
  induction i with
  | zero => simp [roundFrobIter, fitTo_of_length (F.length_enc _ _)]
  | succ i ih =>
    unfold roundFrobIter at ih ⊢
    rw [loopN_succ, ih, hfrob, fitTo_of_length (F.length_enc _ _), pow_succ']
    rfl

/-- A conjugate of a basis vector, extended by zero outside the basis. -/
noncomputable def roundGalAt {m : ℕ} (b : Module.Basis (Fin (m + 1)) K (F.K z)) (i j : ℕ) : F.K z :=
  if hj : j < m + 1 then (σ ^ i) (b ⟨j, hj⟩) else 0

end Gal

/-- Row-major code of the matrix of conjugates. -/
def roundGalS (F : FieldCode) (z : List Bool) (h : ℕ) (basis : ℕ → List Bool)
    (frob : List Bool → List Bool) : List Bool :=
  (List.range (h * h)).flatMap fun t => roundFrobIter F z frob (t / h) (basis (t % h))

/-- The code lists the entries of the matrix of conjugates. -/
theorem roundGalS_matEnc {K : Type*} [Field K] {F : FieldCode} {z : List Bool}
    [Algebra K (F.K z)] {m : ℕ} (σ : F.K z ≃ₐ[K] F.K z)
    (b : Module.Basis (Fin (m + 1)) K (F.K z)) (basis : ℕ → List Bool)
    (frob : List Bool → List Bool) (hBasis : ∀ j : Fin (m + 1), basis j = F.enc z (b j))
    (hFrob : ∀ a, frob (F.enc z a) = F.enc z (σ a)) :
    roundGalS F z (m + 1) basis frob = F.matEnc z (roundGalAt σ b) (m + 1) (m + 1) := by
  unfold roundGalS FieldCode.matEnc
  refine List.flatMap_congr fun t _ => ?_
  have hj := Nat.mod_lt t (Nat.succ_pos m)
  rw [roundGalAt, dite_eq_left hj, ← roundFrobIter_enc σ frob hFrob, ← hBasis ⟨_, hj⟩]

section Time

variable {F : FieldCode} {Frob : List Bool → List Bool → List Bool}
  (hFrob : ∀ {Z X : List Bool → List Bool}, Z ∈ FP → X ∈ FP →
    (fun q => Frob (Z q) (X q)) ∈ FP)

include hFrob in
/-- Iterating Frobenius a polynomial-time unary number of times is polynomial-time. -/
theorem roundFrobIter_FP {Z Q X : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hQ : Q ∈ FP) (hX : X ∈ FP) (hI : UnaryFn I) :
    (fun q => roundFrobIter F (Z q) (Frob (Q q)) (I q) (X q)) ∈ FP := by
  let step := fun q (_ : ℕ) a => fitTo (F.w (Z q)) (Frob (Q q) a)
  have hw := F.w_unary.comp hZ
  have hQ' := mem_FP_comp ctx₂_mem_FP hQ
  change (fun q => loopN (step q) (I q) (fitTo (F.w (Z q)) (X q))) ∈ FP
  exact loopN_mem_FP (fitTo_mem_FP (hw.comp ctx₂_mem_FP)
    (hFrob hQ' (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)))
    (fitTo_mem_FP hw hX) hI hw (fun _ _ _ _ => length_fitTo ..) (fun _ => length_fitTo ..)

include hFrob in
/-- Building the matrix of conjugates is polynomial-time. -/
theorem roundGalS_FP {Basis : List Bool → ℕ → List Bool} {Z Q : List Bool → List Bool}
    {H : List Bool → ℕ} (hZ : Z ∈ FP) (hQ : Q ∈ FP) (hH : UnaryFn H)
    (hBasis : ∀ {Z' : List Bool → List Bool} {J : List Bool → ℕ},
      Z' ∈ FP → UnaryFn J → (fun q => Basis (Z' q) (J q)) ∈ FP) :
    (fun q => roundGalS F (Z q) (H q) (Basis (Q q)) (Frob (Q q))) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hQ' := mem_FP_comp pairFst_mem_FP hQ
  have hH' := hH.comp pairFst_mem_FP
  exact flatMap_range_mem_FP' (hH.mul hH)
    (roundFrobIter_FP (F := F) hFrob hZ' hQ' (hBasis hQ' (UnaryFn.idx.mod hH'))
      (UnaryFn.idx.div hH'))

end Time

end Counting.FPNormRank
