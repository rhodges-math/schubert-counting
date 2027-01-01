module

public import SchubertCounting.Paper.CountingFoldedFieldTable
public import SchubertCounting.Paper.CountingLetterRankRegularCode

/-! # Coding restriction of scalars for a tower of tables -/

@[expose] public section

namespace Counting

open Complexity FPFields FPLinearAlgebra LinearProgramming Matrix

namespace FoldedFieldTable

variable (A B : FoldedFieldTable)

/-- One coded entry of the ordinary regular representation. -/
noncomputable def regularEntry (z ys : List Bool) (h d f i j : ℕ) : List Bool :=
  towerCoeffS 2 (A.dim z) (i % d) <|
    B.code.mul z (FPNormRank.ryS B.code z ys h f (i / d) (j / d))
      (unitS 2 (B.dim z) (j % d * A.dim z))

/-- Write the regular representation of all the matrices over the base field. -/
noncomputable def regularTuple (z ys : List Bool) (e h d : ℕ) : List Bool :=
  let s := h * d
  (List.range (e * (s * s))).flatMap fun v =>
    A.regularEntry B z ys h d (v / (s * s)) (v % (s * s) / s) (v % (s * s) % s)

private theorem regularEntry_FP {Z Y : List Bool → List Bool} {N D L I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hY : Y ∈ FP) (hN : UnaryFn N) (hD : UnaryFn D) (hL : UnaryFn L)
    (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => A.regularEntry B (Z q) (Y q) (N q) (D q) (L q) (I q) (J q)) ∈ FP :=
  towerCoeffS_FP (UnaryFn.const 2) (A.dim_unary.comp hZ) (hI.mod hD)
    (B.code.mul_FP hZ (FPNormRank.ryS_FP (F := B.code) hZ hY hN hL (hI.div hD) (hJ.div hD))
      (unitS_FP (UnaryFn.const 2) (B.dim_unary.comp hZ) ((hJ.mod hD).mul (A.dim_unary.comp hZ))))

/-- Restriction of scalars for the tuple takes polynomial time. -/
theorem regularTuple_FP {Z Y : List Bool → List Bool} {L N D : List Bool → ℕ}
    (hZ : Z ∈ FP) (hY : Y ∈ FP) (hL : UnaryFn L) (hN : UnaryFn N) (hD : UnaryFn D) :
    (fun q => A.regularTuple B (Z q) (Y q) (L q) (N q) (D q)) ∈ FP := by
  have hs := hN.mul hD
  have hss := hs.mul hs
  exact flatMap_range_mem_FP' (hL.mul hss)
    (A.regularEntry_FP B (mem_FP_comp pairFst_mem_FP hZ)
      (mem_FP_comp pairFst_mem_FP hY) hN.lift hD.lift (UnaryFn.idx.div hss.lift)
      ((UnaryFn.idx.mod hss.lift).div hs.lift) ((UnaryFn.idx.mod hss.lift).mod hs.lift))

private theorem relativeBasis_blocks {K L : Type*} [Field K] [Field L]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) L] {D M d : ℕ}
    {b : Module.Basis (Fin D) (ZMod 2) K} {c : Module.Basis (Fin M) (ZMod 2) L}
    (e : CoordEmbedding b c) (he : e.HasBasisBlocks) (hD : 0 < D) (hM : M = d * D) :
    letI : Algebra K L := e.hom.toRingHom.toAlgebra
    ∃ B : Module.Basis (Fin d) K L,
      (∀ j : Fin d, unitS 2 M (j.val * D) = eltEnc 2 c (B j)) ∧
      ∀ (x : L) (j : Fin d), towerCoeffS 2 D j.val (eltEnc 2 c x) = eltEnc 2 b (B.repr x j) := by
  subst M
  let _ : Algebra K L := e.hom.toRingHom.toAlgebra
  obtain ⟨B, hB⟩ := e.exists_basis_of_blocks he hD (n := d) rfl
  refine ⟨B, fun j => ?_, e.towerCoeffS_enc he hD B hB⟩
  rw [hB]
  exact unitS_eq c (Nat.mul_lt_mul_of_pos_right j.isLt hD)

/-- The code of the tower determines a relative basis with executable coordinates. -/
theorem relativeBasis_code {z : List Bool} {d : ℕ} (ha : A.Valid z) (hb : B.Valid z)
    (e : CoordEmbedding (A.absoluteBasis ha) (B.absoluteBasis hb))
    (he : e.HasBasisBlocks) (hDim : B.dim z = d * A.dim z) :
    letI : Algebra (A.code.K z) (B.code.K z) := e.hom.toRingHom.toAlgebra
    ∃ b : Module.Basis (Fin d) (A.code.K z) (B.code.K z),
      (∀ j : Fin d, unitS 2 (B.dim z) (j.val * A.dim z) = B.code.enc z (b j)) ∧
      ∀ x (j : Fin d), towerCoeffS 2 (A.dim z) j.val (B.code.enc z x) =
        A.code.enc z (b.repr x j) := by
  let _ : Algebra (A.code.K z) (B.code.K z) := e.hom.toRingHom.toAlgebra
  obtain ⟨b, hb1, hb2⟩ := relativeBasis_blocks e he (A.dim_pos z) hDim
  exact ⟨b, fun j => (hb1 j).trans (B.enc_of_valid hb _).symm, fun x j =>
    by simpa only [A.enc_of_valid ha, B.enc_of_valid hb] using hb2 x j⟩

/-- The computed tuple is the regular representation in the coded relative basis. -/
theorem regularTuple_enc {z : List Bool} {d l h : ℕ} [Algebra (A.code.K z) (B.code.K z)]
    (b : Module.Basis (Fin d) (A.code.K z) (B.code.K z))
    (hBasis : ∀ j : Fin d, unitS 2 (B.dim z) (j.val * A.dim z) = B.code.enc z (b j))
    (hCoeff : ∀ x (j : Fin d), towerCoeffS 2 (A.dim z) j.val (B.code.enc z x) =
      A.code.enc z (b.repr x j)) (Y : Fin l → Matrix (Fin h) (Fin h) (B.code.K z)) :
    A.regularTuple B z (FPNormRank.subCode B.code z l h Y) l h d =
      FPNormRank.subCode A.code z l (h * d) (fun i => regularSubMatrix b (Y i)) := by
  unfold regularTuple FPNormRank.subCode
  refine List.flatMap_congr fun v hv => ?_
  let s := h * d
  let f := v / (s * s)
  let i := v % (s * s) / s
  let j := v % (s * s) % s
  have hv' := List.mem_range.mp hv
  have hf : f < l := SkewFP.div_lt_of_lt_mul' hv'
  have hi : i < s := SkewFP.div_lt_of_lt_mul' (SkewFP.mod_lt_of_lt_mul' hv')
  have hj : j < s := SkewFP.mod_lt_of_lt_mul' (SkewFP.mod_lt_of_lt_mul' hv')
  have hi₁ : i / d < h := SkewFP.div_lt_of_lt_mul' hi
  have hj₁ : j / d < h := SkewFP.div_lt_of_lt_mul' hj
  have hi₂ : i % d < d := SkewFP.mod_lt_of_lt_mul' hi
  have hj₂ : j % d < d := SkewFP.mod_lt_of_lt_mul' hj
  change A.regularEntry B z (FPNormRank.subCode B.code z l h Y) h d f i j =
    A.code.enc z (FPNormRank.yAt (fun p => regularSubMatrix b (Y p)) f i j)
  rw [regularEntry, FPNormRank.ryS_subCode Y hf hi₁ hj₁,
    FPNormRank.yAt, dite_eq_left ⟨hf, hi₁, hj₁⟩, hBasis ⟨j % d, hj₂⟩,
    B.code.mul_enc, hCoeff _ ⟨i % d, hi₂⟩, FPNormRank.yAt, dite_eq_left ⟨hf, hi, hj⟩]
  rfl

end FoldedFieldTable
end Counting
