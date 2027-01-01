module

public import SchubertCounting.FPFields.FieldTower

/-!
# Frobenius and coordinate transfer in a field tower

The Frobenius over the base field applies the prime-field Frobenius once for each base
coordinate. Its order is the extension degree. Extending and recovering base elements
append zero coordinates and read the initial coordinates, respectively.
-/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming

variable (P D H : List Bool → ℕ) (T : List Bool → List Bool)
  (hP : UnaryFn P) (hDp : ∀ z, 0 < D z) (hD : UnaryFn D) (hH : UnaryFn H)
  [hF : ∀ z, Fact (P z).Prime]

/-- The code operation for the Frobenius of the tower over its base. -/
noncomputable def towerFrobS (z : List Bool) (a : List Bool) : List Bool :=
  tfrob (P z) (max 1 (H z) * D z) (towerTable P D H T hP hDp hD hH z) a (D z)

/-- The tower Frobenius on codes is polynomial-time. -/
theorem towerFrobS_FP (hT : T ∈ FP) {Z X : List Bool → List Bool} (hZ : Z ∈ FP) (hX : X ∈ FP) :
    (fun q => towerFrobS P D H T hP hDp hD hH (Z q) (X q)) ∈ FP :=
  tfrob_FP (hP.comp hZ) ((((UnaryFn.const 1).max hH).mul hD).comp hZ) (fun _ => (hF _).out.pos)
    (mem_FP_comp hZ (towerTable_FP P D H T hP hDp hD hH hT)) hX (hD.comp hZ)

omit hF in
/-- The basis vector with index `j` in the tower over its base, in tower coordinates. -/
def towerBasisS (z : List Bool) (j : ℕ) : List Bool :=
  unitS (P z) (max 1 (H z) * D z) (j * D z)

omit hF in
include hP hD hH in
/-- Writing a relative basis vector of the tower is polynomial-time. -/
theorem towerBasisS_FP {Z : List Bool → List Bool} {J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hJ : UnaryFn J) :
    (fun q => towerBasisS P D H (Z q) (J q)) ∈ FP :=
  unitS_FP (hP.comp hZ) ((((UnaryFn.const 1).max hH).mul hD).comp hZ) (hJ.mul (hD.comp hZ))

variable (hT : T ∈ FP)

local notation "B₀" => robCode P D T hDp hP hD hT
local notation "F₁" => towerField P D H T hP hDp hD hH hT

/-- The field tower with a coded relative basis, its Frobenius and coordinate transfers. -/
theorem towerExtension_with_basis (z : List Bool) (hv : ValidTab (P z) (D z) (T z)) :
    ∃ (c : Module.Basis (Fin (max 1 (H z) * D z)) (ZMod (P z)) ((F₁).K z))
      (e : CoordEmbedding (robBasis hv) c),
      letI : Algebra ((B₀).K z) ((F₁).K z) := e.hom.toRingHom.toAlgebra
      ∃ (σ : (F₁).K z ≃ₐ[(B₀).K z] (F₁).K z)
        (B : Module.Basis (Fin (max 1 (H z))) ((B₀).K z) ((F₁).K z)),
        (∀ j, towerBasisS P D H z j.val = (F₁).enc z (B j)) ∧ orderOf σ = max 1 (H z) ∧
        (∀ a, towerFrobS P D H T hP hDp hD hH z ((F₁).enc z a) = (F₁).enc z (σ a)) ∧
        (∀ a, liftCoords (P z) (D z) (max 1 (H z) * D z) ((B₀).enc z a) =
          (F₁).enc z (e.hom a)) ∧
        ∀ a, σ a = a → ∃ b, e.hom b = a ∧
          ((F₁).enc z a).take (D z * P z) = (B₀).enc z b := by
  let b : Module.Basis (Fin (D z)) (ZMod (P z)) ((B₀).K z) := robBasis hv
  have hb : bv b 0 = 1 := robBasis_one hv
  have htb := robBasis_tab hv
  let m := fun q => max 1 (H q) * D q
  let t := towerTable P D H T hP hDp hD hH
  have hcV : ValidTab (P z) (m z) (t z) := towerTable_valid P D H T hP hDp hD hH z hv
  let c : Module.Basis (Fin (m z)) (ZMod (P z)) ((F₁).K z) :=
    robBasis (P := P) (Nn := m) (T := t) (z := z) hcV
  have hc1 : bv c 0 = 1 := robBasis_one (P := P) (Nn := m) (T := t) (z := z) hcV
  have htc : t z = tabEnc (P z) (m z) (tabOf c) :=
    robBasis_tab (P := P) (Nn := m) (T := t) (z := z) hcV
  obtain ⟨c₀, e₀, he₀, hc0, htab0⟩ := towerTable_blocks P D H T hP hDp hD hH z b hb htb
  let ht₁ := htab0.symm.trans htc
  let e₁ := CoordEmbedding.ofTable hc0 hc1 ht₁
  have he₁ : e₁.HasBasisBlocks := CoordEmbedding.ofTable_hasBasisBlocks hc0 hc1 ht₁
  have hle : D z ≤ m z :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  let e := e₀.comp e₁ hle
  have he : e.HasBasisBlocks := e₀.comp_hasBasisBlocks e₁ he₀ he₁
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) rfl hle
  let : Algebra ((B₀).K z) ((F₁).K z) := e.hom.toRingHom.toAlgebra
  obtain ⟨B, hB⟩ := e.exists_basis_of_blocks he (hDp z) (n := max 1 (H z)) rfl
  let := Fintype.ofEquiv _ b.equivFun.toEquiv.symm
  let := Fintype.ofEquiv _ c.equivFun.toEquiv.symm
  have : Module.Finite ((B₀).K z) ((F₁).K z) := Module.Finite.of_finite
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic ((B₀).K z) ((F₁).K z)
  have hcard := card_eq_pow_basis b
  have hfrob (a : (F₁).K z) : σ a = a ^ (P z) ^ D z := by
    change a ^ Fintype.card ((B₀).K z) = _
    rw [hcard]
  have henc (a : (F₁).K z) : (F₁).enc z a = eltEnc (P z) c a :=
    robEnc_of_valid (P := P) (Nn := m) (T := t) (z := z) hcV a
  have henc₀ (a : (B₀).K z) : (B₀).enc z a = eltEnc (P z) b a := robEnc_of_valid hv a
  have hlift (a : (B₀).K z) :
      liftCoords (P z) (D z) (m z) ((B₀).enc z a) = (F₁).enc z (e.hom a) := by
    exact (congrArg (liftCoords (P z) (D z) (m z)) (henc₀ a)).trans
      ((liftCoords_enc e hle a).trans (henc (e.hom a)).symm)
  refine ⟨c, e, σ, B, ?_, ?_, ?_, hlift, ?_⟩
  · intro j
    have hj : j.val * D z < m z := Nat.mul_lt_mul_of_pos_right j.isLt (hDp z)
    calc
      _ = eltEnc (P z) c (bv c (j.val * D z)) := unitS_eq c hj
      _ = eltEnc (P z) c (B j) := congrArg (eltEnc (P z) c) (hB j).symm
      _ = _ := (henc (B j)).symm
  · have hord : orderOf σ = Module.finrank ((B₀).K z) ((F₁).K z) :=
      FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic ((B₀).K z) ((F₁).K z)
    exact hord.trans (e.finrank (hDp z) rfl)
  · intro a
    have hs : towerFrobS P D H T hP hDp hD hH z (eltEnc (P z) c a) =
        eltEnc (P z) c (σ a) := by
      change tfrob (P z) (m z) (t z) (eltEnc (P z) c a) (D z) = _
      rw [htc, hfrob]
      exact tfrob_enc c (pos_of_bv hc1) hc1 a (D z)
    exact (congrArg (towerFrobS P D H T hP hDp hD hH z) (henc a)).trans
      (hs.trans (henc (σ a)).symm)
  · intro a ha
    have ha' : a ^ Fintype.card ((B₀).K z) = a := ha
    obtain ⟨b', hb'⟩ := exists_algebraMap_of_pow_card ha'
    change e.hom b' = a at hb'
    refine ⟨b', hb', ?_⟩
    exact (congrArg (·.take (D z * P z))
      ((congrArg ((F₁).enc z) hb'.symm).trans (hlift b').symm)).trans
        (take_liftCoords ((B₀).length_enc z b'))

end FPFields
