module

public import SchubertCounting.Paper.CountingFPOptWindowInteriorEq
public import SchubertCounting.Paper.CountingFPCanonMatrix
public import SchubertCounting.Paper.CountingFPNormRankSys

/-!
# Interior tests on canonical window entries

The zero test on a canonical free-field code detects the zero skew-field element.
The reduced-basis interior test can therefore be applied directly to the normalized
coefficient matrices.
-/

@[expose] public section

namespace Counting.OptFP

open CanonFP Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP FPNormRank

variable (F : FieldCode)

/-- Use canonical zero tests on the entries of the computed reduced basis. -/
def windowInteriorCanonS (z : List Bool) (ent : ℕ → ℕ → List Bool) (rows : ℕ → ℕ)
    (g w s l k : ℕ) : Bool :=
  windowInteriorS rows (fun i j => canonZeroS F z g w (ent i j)) s l k

/-- The canonical-code interior test is polynomial-time. -/
theorem windowInteriorCanonS_FP {Z : List Bool → List Bool}
    {Ent : List Bool → ℕ → ℕ → List Bool} {Rows : List Bool → ℕ → ℕ}
    {G W S L K : List Bool → ℕ} (hZ : Z ∈ FP) (hEnt : EntriesFP Ent)
    (hG : UnaryFn G) (hW : UnaryFn W) (hS : UnaryFn S) (hL : UnaryFn L) (hK : UnaryFn K)
    (hRows : ∀ {C : List Bool → List Bool} {J : List Bool → ℕ}, C ∈ FP →
      UnaryFn J → UnaryFn fun w => Rows (C w) (J w)) :
    (fun w => [windowInteriorCanonS F (Z w) (Ent w) (Rows w)
      (G w) (W w) (S w) (L w) (K w)]) ∈ FP :=
  windowInteriorS_FP hS hL hK hRows (fun hC hI hJ =>
    FPPred.of_flag (canonZeroS_FP (mem_FP_comp hC hZ) (hEnt hC hI hJ) (hG.comp hC) (hW.comp hC)))

/-- A reduced basis given entrywise in canonical form passes the test exactly when its
inverse-image lattice is interior. -/
theorem windowInteriorCanonS_iff {z : List Bool} {g w s l k : ℕ} (hl : 0 < l)
    (B : Matrix (Fin s × Fin (2 * l)) (Fin k) (SkewD (F.K z) g))
    (rows : Fin k → Fin s × Fin (2 * l)) (hId : B.submatrix rows id = 1)
    (ent : ℕ → ℕ → List Bool) (r : ℕ → ℕ)
    (hr : ∀ j : Fin k, r j = (finProdFinEquiv (rows j)).val)
    (hEnt : ∀ (a : Fin s × Fin (2 * l)) (j : Fin k), ∃ X, X.dim ≤ w ∧
      IsCanonOf 0 X (skewInc _ _ (B a j)) ∧
      ent (finProdFinEquiv a).val j = canonCode F z g w X) :
    windowInteriorCanonS F z ent r g w s l k = true ↔
      IsInterior l (winPre l (LinearMap.range (mulVecRight B))) := by
  apply windowInteriorS_iff hl B rows hId r _ hr
  intro a j
  obtain ⟨X, hX, hSpec, hCode⟩ := hEnt a j
  rw [hCode, canonZeroS_eq X hX, canonIsZero_iff hSpec]
  exact map_eq_zero_iff _ (skewInc _ _).injective

end Counting.OptFP

