module

public import SchubertCounting.Paper.CountingDeodharPivotOpen
public import SchubertCounting.Paper.CountingDeodharPivotFixed

/-! # The characteristic-free retraction onto the open Richardson stratum -/

@[expose] public section

namespace Counting

open AlgebraicGeometry FlagVarieties Matrix MvPolynomial BruhatIntervals.TypeA SchubertIntersections
open scoped Matrix

noncomputable section

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n)

/-- The universal pivot correction over the opposite pivot localization. -/
def richardsonPivotSliceData (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :
    RichardsonPivotSlice a z (cellMatrix a (richardsonPivotCoordinate k a z))
      (cellMatrix_isUnit_det a _) :=
  Classical.choice (nonempty_richardsonPivotSlice a z _ _ (cellMatrix_inUpperOrbit_ring a _)
    (richardsonPivotCoordinate_inBigCell k a z))

/-- The upper correction induces the retraction, as a homomorphism out of the
Richardson coordinate ring. -/
def richardsonPivotRetraction (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :
    RichardsonCellRing k a z →ₐ[k] RichardsonPivotRing k a z :=
  (richardsonCellAlgebraPoints a z).symm (richardsonPivotSliceData k a z).point

/-- The correction restricts to the identity on the open Richardson stratum. -/
theorem richardsonPivotRetraction_composition (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :
    (richardsonPivotToCell k a z).comp (richardsonPivotRetraction k a z) =
      AlgHom.id k (RichardsonCellRing k a z) := by
  let C := RichardsonPivotRing k a z
  let B := RichardsonCellRing k a z
  let g : C →ₐ[k] B := richardsonPivotToCell k a z
  let r : B →ₐ[k] C := richardsonPivotRetraction k a z
  let d := richardsonPivotSliceData k a z
  let q := richardsonCellCoordinate k a z
  let e := richardsonCellAlgebraPoints (k := k) (A := B) a z
  let e' := richardsonCellAlgebraPoints (k := k) (A := C) a z
  have hr : (e' r).val = d.point.val := congrArg Subtype.val (e'.apply_symm_apply d.point)
  have hVal : (e (g.comp r)).val = g ∘ d.point.val := by
    funext i
    calc
      (e (g.comp r)).val i = g (r (q i)) :=
        richardsonCellAlgebraPoints_coordinate a z (g.comp r) i
      _ = g ((e' r).val i) :=
        congrArg g (richardsonCellAlgebraPoints_coordinate a z r i).symm
      _ = (g ∘ d.point.val) i := congrArg (fun v : C => g v) (congrFun hr i)
  have hId : (e (AlgHom.id k B)).val = q :=
    funext (richardsonCellAlgebraPoints_coordinate a z (AlgHom.id k B))
  let H := cellMatrix a (richardsonPivotCoordinate k a z)
  have hMap : H.map g.toRingHom = richardsonCellFirst a z q := by
    change (cellMatrix a (richardsonPivotCoordinate k a z)).map g.toRingHom =
      cellMatrix a (q ∘ Sum.inl)
    rw [map_cellMatrix]
    exact congrArg (cellMatrix a) (funext (richardsonPivotToCell_coordinate k a z))
  have hFlag : matrixFlag (H.map g.toRingHom) (isUnit_det_map _ (cellMatrix_isUnit_det a _)) =
      matrixFlag (richardsonCellFirst a z q) (richardsonCellFirst_det_isUnit a z q) :=
    matrixFlag_congr' hMap
  apply e.injective
  apply richardsonCellPoint_firstFlag_injective (A := B) a z
  change matrixFlag (richardsonCellFirst a z (e (g.comp r)).val) _ =
    matrixFlag (richardsonCellFirst a z (e (AlgHom.id k B)).val) _
  rw [hVal, hId]
  exact richardsonPivotSlice_fixed g.toRingHom a z H _ d q (richardsonCellCoordinate_upper k a z)
      hFlag

/-- Restriction along the pivot correction embeds the Richardson coordinate
ring into a localization of the first affine Schubert cell. -/
theorem richardsonPivotRetraction_injective (k : Type*) [CommRing k] (a z : Equiv.Perm (Fin n)) :
    Function.Injective (richardsonPivotRetraction k a z) := by
  apply Function.LeftInverse.injective (g := richardsonPivotToCell k a z)
  exact fun x => DFunLike.congr_fun (richardsonPivotRetraction_composition k a z) x

/-- The open Richardson coordinate ring is a domain over every field
when its lower Bruhat endpoint is below its upper endpoint. -/
theorem richardsonCellRing_isDomain (k : Type*) [Field k] (a z : Equiv.Perm (Fin n))
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    IsDomain (RichardsonCellRing k a z) := by
  let F : Mat k := chartMatrix a z (fun _ => 1)
  have hR : InRichardson a z F := inRichardson_chartMatrix hz (fun _ => isUnit_one)
  obtain ⟨q, hq, -⟩ :=
    exists_richardsonCellPoint_of_frame a z F (Incidence.chartMatrix_det_isUnit hz _) hR
  have hPivot : IsUnit (aeval (q ∘ Sum.inl) (richardsonPivotPolynomial k a z)) :=
    (isUnit_aeval_richardsonPivotPoly_iff (k := k) a z _).mpr
        (richardsonCellFirst_inBigCell a z q hq)
  have hp : richardsonPivotPolynomial k a z ≠ 0 := by
    intro h
    rw [h, map_zero] at hPivot
    exact hPivot.ne_zero rfl
  let : IsDomain (RichardsonPivotRing k a z) := IsLocalization.Away.isDomain _ hp
  exact Function.Injective.isDomain (richardsonPivotRetraction k a z)
    (richardsonPivotRetraction_injective k a z)

end

end Counting
