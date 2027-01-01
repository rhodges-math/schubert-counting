module

public import SchubertCounting.FPFields.TowerFrobenius

/-! # Reading the relative coordinates of a coded field tower -/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming

noncomputable section

private theorem towerIndex_lt {D n i j : ℕ} (hi : i < D) (hj : j < n) :
    j * D + i < n * D := calc
  _ < j * D + D := Nat.add_lt_add_left hi _
  _ = (j + 1) * D := (Nat.succ_mul ..).symm
  _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)

section Coordinates

variable {p D n : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L]
  [Algebra (ZMod p) K] [Algebra (ZMod p) L]
  {b : Module.Basis (Fin D) (ZMod p) K} {c : Module.Basis (Fin (n * D)) (ZMod p) L}

/-- The absolute coordinates of a tower element are the blocks of the absolute coordinates
of its relative basis coefficients. -/
theorem CoordEmbedding.crd_basisBlocks (e : CoordEmbedding b c) (he : e.HasBasisBlocks)
    (hD : 0 < D) :
    letI : Algebra K L := e.hom.toRingHom.toAlgebra
    ∀ (B : Module.Basis (Fin n) K L), (∀ j, B j = bv c (j.val * D)) →
      ∀ (x : L) (j : Fin n) (i : Fin D),
        crd c x (j.val * D + i.val) = crd b (B.repr x j) i.val := by
  let : Algebra K L := e.hom.toRingHom.toAlgebra
  let : IsScalarTower (ZMod p) K L :=
    IsScalarTower.of_algebraMap_eq fun a => (e.hom.commutes a).symm
  intro B hB x j i
  have hb : (b.smulTower B).reindex (towIdx D n) = c := by
    apply DFunLike.coe_injective
    funext t
    have hi : t.val % D < D := Nat.mod_lt _ hD
    have hj : t.val / D < n := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using t.isLt)
    have ht : t.val / D * D + t.val % D = t.val := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
    have hV := he (t.val / D) (t.val % D) hi (ht.symm ▸ t.isLt)
    rw [ht] at hV
    rw [Module.Basis.reindex_apply, towIdx_symm t.isLt, Module.Basis.smulTower_apply, hB]
    change e.hom (b ⟨t.val % D, hi⟩) * bv c (t.val / D * D) = c t
    simpa only [bv, dite_eq_left hi, dite_eq_left t.isLt] using hV
  have hpos : j.val * D + i.val < n * D := towerIndex_lt i.isLt j.isLt
  have hidx : (towIdx D n).symm ⟨j.val * D + i.val, hpos⟩ = (i, j) := by
    apply (towIdx D n).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by simpa only [Nat.mul_comm, Nat.add_comm] using (towIdx_val (i, j)).symm)
  unfold crd
  rw [dite_eq_left hpos, dite_eq_left i.isLt]
  calc
    c.repr x ⟨j.val * D + i.val, hpos⟩ =
        ((b.smulTower B).reindex (towIdx D n)).repr x ⟨j.val * D + i.val, hpos⟩ :=
      congrArg (fun B' : Module.Basis (Fin (n * D)) (ZMod p) L =>
        B'.repr x ⟨j.val * D + i.val, hpos⟩) hb.symm
    _ = _ := by rw [Module.Basis.repr_reindex_apply, hidx, Module.Basis.smulTower_repr]

/-- Read one relative coefficient from an absolute-coordinate tower code. -/
def towerCoeffS (p D j : ℕ) (x : List Bool) : List Bool :=
  (List.range D).flatMap fun i => blockOf p x (j * D + i)

/-- Reading one relative coefficient is polynomial-time. -/
theorem towerCoeffS_FP {P N J : List Bool → ℕ} {X : List Bool → List Bool}
    (hP : UnaryFn P) (hN : UnaryFn N) (hJ : UnaryFn J) (hX : X ∈ FP) :
    (fun z => towerCoeffS (P z) (N z) (J z) (X z)) ∈ FP := by
  exact flatMap_range_mem_FP' hN
    (blockOf_mem_FP hP.lift (mem_FP_comp pairFst_mem_FP hX)
      ((hJ.lift.mul hN.lift).add UnaryFn.index))

/-- The extracted block is the base-field code of the relative coordinate. -/
theorem CoordEmbedding.towerCoeffS_enc (e : CoordEmbedding b c) (he : e.HasBasisBlocks)
    (hD : 0 < D) :
    letI : Algebra K L := e.hom.toRingHom.toAlgebra
    ∀ (B : Module.Basis (Fin n) K L), (∀ j, B j = bv c (j.val * D)) →
      ∀ (x : L) (j : Fin n),
        towerCoeffS p D j.val (eltEnc p c x) = eltEnc p b (B.repr x j) := by
  let : Algebra K L := e.hom.toRingHom.toAlgebra
  intro B hB x j
  unfold towerCoeffS
  conv_rhs => unfold eltEnc
  refine List.flatMap_congr fun i hi => ?_
  have hiD : i < D := List.mem_range.mp hi
  have hpos : j.val * D + i < n * D := towerIndex_lt hiD j.isLt
  rw [eltEnc, blockOf_flatMap (fun _ => length_ucode (ZMod.val_lt _).le) _ _ hpos,
    e.crd_basisBlocks he hD B hB x j ⟨i, hiD⟩]

end Coordinates

section Tower

variable (P D H : List Bool → ℕ) (T : List Bool → List Bool)
  (hP : UnaryFn P) (hDp : ∀ z, 0 < D z) (hD : UnaryFn D) (hH : UnaryFn H)
  [hF : ∀ z, Fact (P z).Prime] (hT : T ∈ FP)

local notation "B₀" => robCode P D T hDp hP hD hT
local notation "B₁" => towerField P D H T hP hDp hD hH hT

/-- A valid tower table supplies a relative basis whose vectors and coordinates are both
available in the block encoding. -/
theorem towerExtension_coordinateCode (z : List Bool) (hv : ValidTab (P z) (D z) (T z)) :
    ∃ alg : Algebra ((B₀).K z) ((B₁).K z),
      letI := alg
      ∃ b : Module.Basis (Fin (max 1 (H z))) ((B₀).K z) ((B₁).K z),
        (∀ j, towerBasisS P D H z j.val = (B₁).enc z (b j)) ∧
        (∀ x j, towerCoeffS (P z) (D z) j.val ((B₁).enc z x) =
          (B₀).enc z (b.repr x j)) ∧
        ∀ a, liftCoords (P z) (D z) (max 1 (H z) * D z) ((B₀).enc z a) =
          (B₁).enc z (algebraMap ((B₀).K z) ((B₁).K z) a) := by
  let b : Module.Basis (Fin (D z)) (ZMod (P z)) ((B₀).K z) := robBasis hv
  have hb : bv b 0 = 1 := robBasis_one hv
  have htb := robBasis_tab hv
  let m := fun q => max 1 (H q) * D q
  let t := towerTable P D H T hP hDp hD hH
  have hcV : ValidTab (P z) (m z) (t z) := towerTable_valid P D H T hP hDp hD hH z hv
  let c : Module.Basis (Fin (m z)) (ZMod (P z)) ((B₁).K z) :=
    robBasis (P := P) (Nn := m) (T := t) (z := z) hcV
  have hc1 : bv c 0 = 1 := robBasis_one (P := P) (Nn := m) (T := t) (z := z) hcV
  have htc : t z = tabEnc (P z) (m z) (tabOf c) :=
    robBasis_tab (P := P) (Nn := m) (T := t) (z := z) hcV
  obtain ⟨c₀, e₀, he₀, hc0, htab0⟩ := towerTable_blocks P D H T hP hDp hD hH z b hb htb
  let ht₁ := htab0.symm.trans htc
  let e₁ := CoordEmbedding.ofTable hc0 hc1 ht₁
  have he₁ : e₁.HasBasisBlocks := CoordEmbedding.ofTable_hasBasisBlocks hc0 hc1 ht₁
  have hd : 0 < max 1 (H z) := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hle : D z ≤ m z := Nat.le_mul_of_pos_left _ hd
  let e := e₀.comp e₁ hle
  have he : e.HasBasisBlocks := e₀.comp_hasBasisBlocks e₁ he₀ he₁ hd rfl hle
  let alg : Algebra ((B₀).K z) ((B₁).K z) := e.hom.toRingHom.toAlgebra
  let _ := alg
  obtain ⟨B, hB⟩ := e.exists_basis_of_blocks he (hDp z) (n := max 1 (H z)) rfl
  have hcEnc (a : (B₁).K z) : (B₁).enc z a = eltEnc (P z) c a :=
    robEnc_of_valid (P := P) (Nn := m) (T := t) (z := z) hcV a
  have hbEnc (a : (B₀).K z) : (B₀).enc z a = eltEnc (P z) b a := robEnc_of_valid hv a
  refine ⟨alg, B, ?_, ?_, ?_⟩
  · intro j
    have hj : j.val * D z < m z := Nat.mul_lt_mul_of_pos_right j.isLt (hDp z)
    rw [hcEnc, hB]
    exact unitS_eq c hj
  · intro x j
    rw [hcEnc, hbEnc]
    exact e.towerCoeffS_enc he (hDp z) B hB x j
  · intro a
    rw [hbEnc, hcEnc]
    exact liftCoords_enc e hle a

end Tower

end

end FPFields
