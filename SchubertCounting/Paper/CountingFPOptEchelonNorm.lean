module

public import SchubertCounting.Paper.CountingFPNormRankSys
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# A bordered system for the reduced column basis

Let the original basis be the output `C Q⁻¹ B`. Adjoin the selected output equations
`C_I y = x` to `Q y - B u = 0` and keep `C y` as the output. The Schur complement is
the minor `C_I Q⁻¹ B`. Consequently the new output is the original basis multiplied on
the right by the inverse of its selected minor.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix SkewFields

variable {K : Type*} [Field K] {g m p q : ℕ}

/-- Add the selected output equations to the original system. -/
def echelonNormBlocks (sys : LinSystem K (Fin g) (Fin m) (Fin q) (Fin p))
    (rows : Fin q → Fin p) : LinSystem K (Fin g) (Fin m ⊕ Fin q) (Fin q) (Fin p) where
  Q₀ := fromBlocks sys.Q₀ (-sys.B) (sys.C.submatrix rows id) 0
  Qℓ := fun l => fromBlocks (sys.Qℓ l) 0 0 0
  B := fromRows 0 1
  C := fromCols sys.C 0

/-- The bordered basis system with states numbered in block order. -/
def echelonNormSys (sys : LinSystem K (Fin g) (Fin m) (Fin q) (Fin p))
    (rows : Fin q → Fin p) : LinSystem K (Fin g) (Fin (m + q)) (Fin q) (Fin p) :=
  FPNormRank.reixSys (echelonNormBlocks sys rows) finSumFinEquiv.symm (Equiv.refl _) (Equiv.refl _)

variable (sys : LinSystem K (Fin g) (Fin m) (Fin q) (Fin p)) (rows : Fin q → Fin p)
  (a : Fin g → ℤ)

private theorem echelonNormBlocks_square :
    (echelonNormBlocks sys rows).square a =
      fromBlocks (sys.square a) (-sys.inMat a) ((sys.outMat a).submatrix rows id) 0 := by
  let chosen : LinSystem K (Fin g) (Fin m) (Fin q) (Fin q) :=
    { sys with C := sys.C.submatrix rows id }
  exact chosen.affMat_bord a

private theorem echelonNormBlocks_in :
    (echelonNormBlocks sys rows).inMat a =
      fromRows (0 : Matrix (Fin m) (Fin q) _) (1 : Matrix (Fin q) (Fin q) _) := by
  ext (i | i) j <;> simp [echelonNormBlocks, LinSystem.inMat, Matrix.one_apply]

private theorem echelonNormBlocks_out :
    (echelonNormBlocks sys rows).outMat a = fromCols (sys.outMat a) 0 := by
  ext i (j | j) <;> simp [echelonNormBlocks, LinSystem.outMat]

/-- An invertible Schur complement gives an invertible bordered square over a division ring. -/
theorem isUnit_echelonBorder {E : Type*} [DivisionRing E]
    {Q Qi : Matrix (Fin m) (Fin m) E} (B : Matrix (Fin m) (Fin q) E)
    (C : Matrix (Fin q) (Fin m) E) (hQ : Qi * Q = 1)
    (hM : IsUnit (C * Qi * B)) :
    IsUnit (fromBlocks Q (-B) C (0 : Matrix (Fin q) (Fin q) E)) := by
  refine (isUnit_iff_mulVec_eq_zero _).2 fun x hx => ?_
  rw [fromBlocks_mulVec] at hx
  have htop : Q *ᵥ (x ∘ Sum.inl) + (-B) *ᵥ (x ∘ Sum.inr) = 0 :=
    funext fun i => congrFun hx (Sum.inl i)
  have hbot : C *ᵥ (x ∘ Sum.inl) + (0 : Matrix (Fin q) (Fin q) E) *ᵥ (x ∘ Sum.inr) = 0 :=
    funext fun i => congrFun hx (Sum.inr i)
  rw [neg_mulVec, ← sub_eq_add_neg] at htop
  rw [zero_mulVec, add_zero] at hbot
  have he : x ∘ Sum.inl = Qi *ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
    have h := congrArg (fun y => Qi *ᵥ y) (sub_eq_zero.mp htop)
    rwa [mulVec_mulVec, hQ, one_mulVec] at h
  have hz : (C * Qi * B) *ᵥ (x ∘ Sum.inr) = 0 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← he, hbot]
  have hinr := (isUnit_iff_mulVec_eq_zero _).1 hM _ hz
  have hinl : x ∘ Sum.inl = 0 := by rw [he, hinr, mulVec_zero, mulVec_zero]
  funext i
  cases i with
  | inl i => exact congrFun hinl i
  | inr i => exact congrFun hinr i

private theorem echelonNormBlocks_isUnit
    {Qi : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)}
    (hQ : Qi * sys.square a = 1)
    (hM : IsUnit ((sys.outMat a * Qi * sys.inMat a).submatrix rows id)) :
    IsUnit ((echelonNormBlocks sys rows).square a) := by
  rw [echelonNormBlocks_square]
  exact isUnit_echelonBorder (sys.inMat a) ((sys.outMat a).submatrix rows id) hQ hM

private theorem echelonNormBlocks_output
    {Qi : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)}
    {Mi : Matrix (Fin q) (Fin q) (SeriesField K (Fin g) a)}
    (hQ : sys.square a * Qi = 1) (hM : (sys.outMat a * Qi * sys.inMat a).submatrix rows id * Mi = 1)
    {Ri : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) (SeriesField K (Fin g) a)}
    (hRi : Ri * (echelonNormBlocks sys rows).square a = 1) :
    (echelonNormBlocks sys rows).outMat a * Ri * (echelonNormBlocks sys rows).inMat a =
      sys.outMat a * Qi * sys.inMat a * Mi := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  let v := Mi *ᵥ x
  let w := Qi *ᵥ (sys.inMat a *ᵥ v)
  have htop : sys.square a *ᵥ w = sys.inMat a *ᵥ v := by
    change sys.square a *ᵥ (Qi *ᵥ (sys.inMat a *ᵥ v)) = sys.inMat a *ᵥ v
    rw [mulVec_mulVec, hQ, one_mulVec]
  have hbot : (sys.outMat a).submatrix rows id *ᵥ w = x := by
    change (sys.outMat a).submatrix rows id *ᵥ
      (Qi *ᵥ (sys.inMat a *ᵥ (Mi *ᵥ x))) = x
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
    have hh : (sys.outMat a).submatrix rows id * Qi * sys.inMat a * Mi = 1 := hM
    rw [hh, one_mulVec]
  have heq : (echelonNormBlocks sys rows).square a *ᵥ Sum.elim w v =
      (echelonNormBlocks sys rows).inMat a *ᵥ x := by
    rw [echelonNormBlocks_square, echelonNormBlocks_in, fromBlocks_mulVec, fromRows_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, htop, hbot, neg_mulVec, add_neg_cancel,
      zero_mulVec, one_mulVec, add_zero]
  have hs : Ri *ᵥ ((echelonNormBlocks sys rows).inMat a *ᵥ x) = Sum.elim w v := by
    rw [← heq, mulVec_mulVec, hRi, one_mulVec]
  simp only [← mulVec_mulVec, hs, echelonNormBlocks_out, fromCols_mulVec_sumElim,
    zero_mulVec, add_zero, w, v]

/-- The numbered bordered system has an invertible square and outputs the normalized basis. -/
theorem echelonNormSys_realizes
    {Qi : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)}
    (h₁ : sys.square a * Qi = 1) (h₂ : Qi * sys.square a = 1)
    {Mi : Matrix (Fin q) (Fin q) (SeriesField K (Fin g) a)}
    (hM₁ : (sys.outMat a * Qi * sys.inMat a).submatrix rows id * Mi = 1)
    (hM₂ : Mi * (sys.outMat a * Qi * sys.inMat a).submatrix rows id = 1) :
    ∃ Ri : Matrix (Fin (m + q)) (Fin (m + q)) (SeriesField K (Fin g) a),
      (echelonNormSys sys rows).square a * Ri = 1 ∧ Ri * (echelonNormSys sys rows).square a = 1 ∧
      (echelonNormSys sys rows).outMat a * Ri * (echelonNormSys sys rows).inMat a =
        sys.outMat a * Qi * sys.inMat a * Mi := by
  have hu : IsUnit ((sys.outMat a * Qi * sys.inMat a).submatrix rows id) :=
    ⟨⟨_, Mi, hM₁, hM₂⟩, rfl⟩
  obtain ⟨U, hU⟩ := echelonNormBlocks_isUnit sys rows a h₂ hu
  let Ri : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) (SeriesField K (Fin g) a) := ↑U⁻¹
  have hleft : (echelonNormBlocks sys rows).square a * Ri = 1 := by
    rw [← hU]; exact Units.mul_inv U
  have hright : Ri * (echelonNormBlocks sys rows).square a = 1 := by
    rw [← hU]; exact Units.inv_mul U
  have hout := echelonNormBlocks_output sys rows a h₁ hM₁ hright
  refine ⟨Ri.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, ?_, ?_⟩
  · rw [echelonNormSys, FPNormRank.square_reixSys, submatrix_mul_equiv, hleft, submatrix_one_equiv]
  · rw [echelonNormSys, FPNormRank.square_reixSys, submatrix_mul_equiv, hright, submatrix_one_equiv]
  · rw [echelonNormSys, FPNormRank.outMat_reixSys, FPNormRank.inMat_reixSys, submatrix_mul_equiv,
      submatrix_mul_equiv, hout]
    rfl

end Counting.OptFP
