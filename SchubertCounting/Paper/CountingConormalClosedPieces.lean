import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Closed affine pieces that agree on overlaps define a global closed subscheme -/

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

variable {X : Scheme.{u}} (U : X.OpenCover) [Finite U.I₀]
variable {Z : U.I₀ → Scheme.{u}} (iZ : ∀ i, Z i ⟶ U.X i)
variable [∀ i, IsClosedImmersion (iZ i)]

/-- The ideal vanishing on all the closed pieces mapped into the ambient scheme. -/
def closedPiecesIdeal : X.IdealSheafData :=
  ⨅ i, (iZ i ≫ U.f i).ker

private theorem idealSheaf_comap_iInf_of_open {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] {J : Type*} [Finite J] (I : J → X.IdealSheafData) :
    (⨅ j, I j).comap f = ⨅ j, (I j).comap f := by
  apply Scheme.IdealSheafData.ext
  funext V
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.ideal_iInf,
    iInf_apply, Ideal.comap_iInf]

omit [Finite U.I₀] [∀ i, IsClosedImmersion (iZ i)] in
private theorem ker_ambient_piece_pullback (i j : U.I₀) [QuasiCompact (iZ j ≫ U.f j)] :
    (pullback.fst (U.f i) (iZ j ≫ U.f j)).ker = (iZ j ≫ U.f j).ker.comap (U.f i) := by
  apply Scheme.IdealSheafData.ext
  funext V
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _
    (IsPullback.of_hasPullback _ _) V

omit [∀ i, IsClosedImmersion (iZ i)] in
/-- When the other pieces restricted to a chart factor through its prescribed closed
subscheme, the ideal agrees there with that closed subscheme's defining ideal. -/
theorem closedPiecesIdeal_comap (hQc : ∀ i, QuasiCompact (iZ i ≫ U.f i))
    (hAgree : ∀ i j, ∃ t : pullback (U.f i) (iZ j ≫ U.f j) ⟶ Z i,
      t ≫ iZ i = pullback.fst (U.f i) (iZ j ≫ U.f j)) (i : U.I₀) :
    (closedPiecesIdeal U iZ).comap (U.f i) = (iZ i).ker := by
  apply le_antisymm
  · have h := Scheme.IdealSheafData.comap_mono (U.f i)
      (iInf_le (fun j => (iZ j ≫ U.f j).ker) i)
    exact h.trans
        (by rw [← Scheme.IdealSheafData.map_ker]; exact Scheme.IdealSheafData.comap_map_le _ _)
  · rw [closedPiecesIdeal, idealSheaf_comap_iInf_of_open, le_iInf_iff]
    intro j
    let : QuasiCompact (iZ j ≫ U.f j) := hQc j
    obtain ⟨t, ht⟩ := hAgree i j
    rw [← ker_ambient_piece_pullback U iZ i j, ← ht]
    exact t.le_ker_comp (iZ i)

/-- The map of a closed piece into the closed subscheme defined by their common ideal. -/
def closedPiecesChart (i : U.I₀) : Z i ⟶ (closedPiecesIdeal U iZ).subscheme :=
  IsClosedImmersion.lift (closedPiecesIdeal U iZ).subschemeι (iZ i ≫ U.f i) (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact iInf_le _ i)

omit [Finite U.I₀] [∀ i, IsClosedImmersion (iZ i)] in
/-- A closed piece followed by the closed subscheme of the pieces is the piece in the ambient
scheme. -/
@[reassoc]
theorem closedPiecesChart_ι (i : U.I₀) :
    closedPiecesChart U iZ i ≫ (closedPiecesIdeal U iZ).subschemeι = iZ i ≫ U.f i :=
  IsClosedImmersion.lift_fac _ _ _

/-- If the pieces agree on overlaps, each piece is the pullback of the closed subscheme along its
chart. -/
theorem closedPiecesChart_isPullback (hQc : ∀ i, QuasiCompact (iZ i ≫ U.f i))
    (hAgree : ∀ i j, ∃ t : pullback (U.f i) (iZ j ≫ U.f j) ⟶ Z i,
      t ≫ iZ i = pullback.fst (U.f i) (iZ j ≫ U.f j)) (i : U.I₀) :
    IsPullback (iZ i) (closedPiecesChart U iZ i) (U.f i) (closedPiecesIdeal U iZ).subschemeι :=
  isPullback_of_isClosedImmersion (iZ i) (closedPiecesIdeal U iZ).subschemeι _
    (U.f i) (closedPiecesChart_ι U iZ i).symm (by
      rw [Scheme.IdealSheafData.ker_subschemeι, closedPiecesIdeal_comap U iZ hQc hAgree])

/-- If the pieces agree on overlaps, every point of the closed subscheme lies in some piece. -/
theorem exists_mem_closedPiecesChart (hQc : ∀ i, QuasiCompact (iZ i ≫ U.f i))
    (hAgree : ∀ i j, ∃ t : pullback (U.f i) (iZ j ≫ U.f j) ⟶ Z i,
      t ≫ iZ i = pullback.fst (U.f i) (iZ j ≫ U.f j))
    (z : (closedPiecesIdeal U iZ).subscheme) :
    ∃ i, z ∈ Set.range (closedPiecesChart U iZ i) := by
  obtain ⟨i, y, hy⟩ := U.exists_eq ((closedPiecesIdeal U iZ).subschemeι z)
  let e := (closedPiecesChart_isPullback U iZ hQc hAgree i).isoPullback
  obtain ⟨q, _, hq⟩ := Scheme.Pullback.exists_preimage_pullback y z hy
  exact ⟨i, e.inv q, by simpa [← Scheme.Hom.comp_apply, e] using hq⟩

end

end Counting
