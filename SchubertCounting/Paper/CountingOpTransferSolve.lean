module

public import SchubertCounting.Paper.CountingOpTransferStat
public import SchubertCounting.Paper.CountingOpTransferLinear

/-! # The solution over the division algebra `D` (proof of Proposition 5.36)

Let `D ⊆ Mat_h(Ω)` be the division algebra of Proposition 5.31 for `q` and `Z = (H_i, T_a)`.
Replace each Deodhar parameter `q_i` by `q_i (1 + H_i) ∈ D` (`xD`, `yD`); viewing the entries of
`L_F`, `L_G` as `h × h` blocks gives `L_F^#`, `L_G^#` (`solMat_map`).

* `exists_sol`: if `𝓜_𝒜` is invertible, some `S` has `(L_F S L_G⁻¹)_a = T_a` for every
  anchor `a` (`exists_supported_solution`); `sol_image`: for it, `(L_F S L_G⁻¹)_p = G_p`,
  `G = Ψ^(h)_𝒜(q, 𝐗, 𝐘, T)`, at every lower triangular position `p`.
-/

@[expose] public section

namespace Counting.OpTransfer

open MvPolynomial Matrix Spec GaussSeries GenReal CyclicText Incidence

noncomputable section

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (m : ℕ) (K : Type) [Field K]

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ
local notation "pv" => paramCount α ζ
local notation "pu" => paramCount α′ ζ
local notation "GV" => GVar m (Fin (numParams α α′ ζ)) (ZIdx u v w)
local notation "D" => realAlg K m (GVar m (Fin (numParams α α′ ζ)) (ZIdx u v w))
local notation "iD" => realIota K m (GVar m (Fin (numParams α α′ ζ)) (ZIdx u v w))
local notation "rE" => realEmb K m (Fin (numParams α α′ ζ)) (ZIdx u v w)

/-- `K(q) → K(q, Z)` sends `q_j` to `q_j`. -/
theorem qIncl_X {σq ρ : Type} (j : σq) :
    qIncl K m σq ρ (algebraMap (MvPolynomial σq K) _ (X j)) = genQv K m σq ρ j := by
  rw [qIncl, IsFractionRing.lift_algebraMap]
  simp [genQv]

/-- `q_i Id_h ∈ D`. -/
def qD (i : Fin d) : D :=
  realMk K m GV (Matrix.scalar _ (rE (genQv K m (Fin d) (ZIdx u v w) i))) (by
    rw [← qIncl_X]; exact scalar_mem_realAlg K m _ _ _)

/-- `Z_i ∈ D`. -/
def zD (i : ZIdx u v w) : D :=
  realMk K m GV _ (realZ K m (Fin d) (ZIdx u v w) i).2

/-- The parameter `x_i (1 + H_i) ∈ D`. -/
def xD (i : Fin pv) : D :=
  qD u v w m K (Fin.castAdd pu i) * (1 + zD u v w m K (Sum.inl (Fin.castAdd pu i)))

/-- The parameter `y_j (1 + H_{ℓ(v)+j}) ∈ D`. -/
def yD (j : Fin pu) : D :=
  qD u v w m K (Fin.natAdd pv j) * (1 + zD u v w m K (Sum.inl (Fin.natAdd pv j)))

/-- The solution `g = L_F S L_G⁻¹` over `D`. -/
def solMat (S : AllowedPos ζ → D) : Matrix (Fin n) (Fin n) D :=
  shearX α ζ (extendParams (xD u v w m K)) * supportedMatrix S *
    shearXInv α′ ζ (extendParams (yD u v w m K))

/-- The image of `zD i` in `Mat_h(Ω)` is the image of `Z_i`. -/
theorem iD_zD (i : ZIdx u v w) :
    iD (zD u v w m K i) = (genZ K m (Fin d) (ZIdx u v w) i).map rE :=
  (genZ_map K m _ _ i).symm

/-- The image of `xD i` in `Mat_h(Ω)` is `q_i X_i`. -/
theorem iD_xD (i : Fin pv) :
    iD (xD u v w m K i) =
      rE (genQv K m (Fin d) (ZIdx u v w) (Fin.castAdd pu i)) • (eX u v w m K i).map rE := by
  rw [xD, map_mul, map_add, map_one, iD_zD, eX, Matrix.map_add _ (map_add _),
    Matrix.map_one _ (map_zero _) (map_one _), smul_eq_diagonal_mul]
  rfl

/-- The image of `yD j` in `Mat_h(Ω)` is `q_j Y_jᵀ`. -/
theorem iD_yD (j : Fin pu) :
    iD (yD u v w m K j) =
      rE (genQv K m (Fin d) (ZIdx u v w) (Fin.natAdd pv j)) • ((eY u v w m K j).map rE)ᵀ := by
  rw [yD, map_mul, map_add, map_one, iD_zD, eY, transpose_map, transpose_transpose,
    Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), smul_eq_diagonal_mul]
  rfl

/-- Supported matrices commute with an entrywise ring homomorphism. -/
theorem supportedMatrix_map' {R R' : Type*} [Ring R] [Ring R'] (φ : R →+* R')
    (s : AllowedPos ζ → R) : (supportedMatrix s).map φ = supportedMatrix (φ ∘ s) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, supportedMatrix, supportedMatrix, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

/-- The image of `solMat S` in `Mat_h(Ω)` is the operator output at the images. -/
theorem solMat_map (S : AllowedPos ζ → D) :
    (solMat u v w m K S).map (iD) =
      opOutput α α′ ζ (rE ∘ genQv K m (Fin d) (ZIdx u v w)) (fun i => (eX u v w m K i).map rE)
        (fun j => (eY u v w m K j).map rE) (iD ∘ S) := by
  have hL : iD ∘ extendParams (xD u v w m K) =
      leftParams α ζ (rE ∘ genQv K m (Fin d) (ZIdx u v w))
        (fun i => (eX u v w m K i).map rE) := by
    funext j
    simp only [Function.comp_apply, leftParams, extendParams, xPart]
    by_cases hj : j < pv
    · have hjd : j < d := lt_of_lt_of_le hj (Nat.le_add_right _ _)
      rw [dite_eq_left hj, dite_eq_left ⟨hjd, hj⟩, dite_eq_left hj, iD_xD]
      rfl
    · rw [dite_eq_right hj, dite_eq_right (fun h => hj h.2), dite_eq_right hj, map_one, one_smul]
  have hR : iD ∘ extendParams (yD u v w m K) =
      rightParams α α′ ζ (rE ∘ genQv K m (Fin d) (ZIdx u v w))
        (fun j => (eY u v w m K j).map rE) := by
    funext j
    simp only [Function.comp_apply, rightParams, extendParams, yPart]
    by_cases hj : j < pu
    · have hjd : pv + j < d := Nat.add_lt_add_left hj _
      rw [dite_eq_left hj, dite_eq_left hjd, dite_eq_left hj, iD_yD]
      rfl
    · have hjd : ¬ pv + j < d := fun h => hj (Nat.lt_of_add_lt_add_left h)
      rw [dite_eq_right hj, dite_eq_right hjd, dite_eq_right hj, map_one, transpose_one, one_smul]
  rw [solMat, opOutput, realIota_map_mul, realIota_map_mul, opLeft, opRightInv, shearX, shearXInv,
    shearList_map, shearListInv_map, supportedMatrix_map', hL, hR]
  rfl

variable {u v w m K} in
/-- Invertibility of `𝓜_𝒜` over `K(q, Z)` gives invertibility over `Ω`. -/
theorem unit_omega {L : Label n d}
    (hA : IsUnit (opAnchor α α′ ζ L (genQv K m (Fin d) (ZIdx u v w)) (eX u v w m K)
      (eY u v w m K))) :
    IsUnit (opAnchor α α′ ζ L (rE ∘ genQv K m (Fin d) (ZIdx u v w))
      (fun i => (eX u v w m K i).map rE) (fun j => (eY u v w m K j).map rE)) :=
  (isUnit_opAnchor_map_iff rE _ _ _ _ _ _ _).mpr hA

/-- Some `S` supported on `I` has `(L_F S L_G⁻¹)_a = T_a` for every anchor `a`: the map
`S ↦ ((L_F S L_G⁻¹)_a)_{a ∈ 𝒜}` is linear over the center of `D`, and it is injective since
`𝓜_𝒜` is invertible over `Ω`. -/
theorem exists_sol (L : Label n d)
    (hA : IsUnit (opAnchor α α′ ζ L (genQv K m (Fin d) (ZIdx u v w)) (eX u v w m K)
      (eY u v w m K))) :
    ∃ S : AllowedPos ζ → D, ∀ f, solMat u v w m K S (anchorRows ζ L f).row
      (anchorRows ζ L f).col = zD u v w m K (Sum.inr f) := by
  refine exists_supported_solution ζ K m GV _ _ (fun f => ((anchorRows ζ L f).row,
    (anchorRows ζ L f).col)) (fun S hS => ?_) _
  have hdet := (isUnit_iff_isUnit_det _).mp (unit_omega hA)
  have hv : opAnchor α α′ ζ L (rE ∘ genQv K m (Fin d) (ZIdx u v w))
      (fun i => (eX u v w m K i).map rE) (fun j => (eY u v w m K j).map rE) *ᵥ
        vecBlocks (iD ∘ S) = 0 := by
    funext x
    obtain ⟨f, i, j⟩ := x
    rw [opAnchor_mulVec, ← solMat_map, Matrix.map_apply]
    have h0 : solMat u v w m K S (anchorRows ζ L f).row (anchorRows ζ L f).col = 0 := hS f
    rw [h0, map_zero]
    rfl
  have hvb : vecBlocks (iD ∘ S) = 0 := by
    rw [← one_mulVec (vecBlocks _), ← nonsing_inv_mul _ hdet, ← mulVec_mulVec, hv,
      mulVec_zero]
  funext f
  apply realIota_injective
  rw [Pi.zero_apply, map_zero]
  ext i j
  exact congrFun hvb (f, (i, j))

/-- For such `S`, `(L_F S L_G⁻¹)_p = G_p` at every lower triangular position `p`. -/
theorem sol_image (L : Label n d)
    (hA : IsUnit (opAnchor α α′ ζ L (genQv K m (Fin d) (ZIdx u v w)) (eX u v w m K)
      (eY u v w m K)))
    (S : AllowedPos ζ → D) (hS : ∀ f, solMat u v w m K S (anchorRows ζ L f).row
      (anchorRows ζ L f).col = zD u v w m K (Sum.inr f)) (p : LowerPos n) :
    iD (solMat u v w m K S p.row p.col) = (psiE u v w m K L p).map rE := by
  have hfree := opFree_unique α α′ ζ L (rE ∘ genQv K m (Fin d) (ZIdx u v w))
    (fun i => (eX u v w m K i).map rE) (fun j => (eY u v w m K j).map rE)
    (fun a => (eT u v w m K a).map rE) (unit_omega hA) (iD ∘ S) fun f => by
      rw [← solMat_map, Matrix.map_apply, hS f, iD_zD]
      rfl
  rw [psiE, opPsi_map, opPsi, ← hfree, ← solMat_map]
  rfl

end

end Counting.OpTransfer
