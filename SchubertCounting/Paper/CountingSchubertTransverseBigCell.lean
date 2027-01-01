module

public import SchubertCounting.Paper.CountingSchubertTransverseNormal
public import SchubertCounting.SchubertIntersections.OppositeCellTransport
public import SchubertCounting.FlagVarieties.Charts.BigCellFunction

/-! # Descending the conormal open set to the reversal big cell of the flag variety -/

@[expose] public section

namespace Counting

open Schubert.Geometry SchubertIntersections FlagVarieties
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}
variable {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Idx" => ι × Fin n × Fin n
local notation "Rev" => (Fin.revPerm : Equiv.Perm (Fin n))
local notation "Cell" => CellIndex Rev

private noncomputable def genericFrame (K : Type*) [CommRing K] (a : ι) :
    Mat (MvPolynomial Idx K) :=
  fun i j => MvPolynomial.X (a, i, j)

private noncomputable def chartMinor (K : Type*) [CommRing K] (a : ι) (j : Fin (n + 1)) :
    MvPolynomial Idx K := (bigCellBlock Rev j.val (genericFrame K a)).det

omit [Fintype ι] in
private theorem aeval_chartMinor (x : Idx → K) (a : ι) (j : Fin (n + 1)) :
    MvPolynomial.aeval x (chartMinor K a j) =
      (bigCellBlock Rev j.val (fun i k => x (a, i, k))).det := by
  rw [chartMinor, AlgHom.map_det]
  change ((bigCellBlock Rev j.val (genericFrame K a)).map
    (MvPolynomial.aeval x).toRingHom).det = _
  rw [bigCellBlock_map]
  have hg : (genericFrame K a).map (MvPolynomial.aeval x).toRingHom =
      Matrix.of (fun i k => x (a, i, k)) := by
    ext i k
    exact MvPolynomial.aeval_X x (a, i, k)
  rw [hg]
  rfl

private theorem exists_frame_in_bigCell [Infinite K] (q : MvPolynomial Idx K) (hq : q ≠ 0) :
    ∃ (G : ι → Mat K) (hG : ∀ a, IsUnit (G a)),
      MvPolynomial.aeval (fun p : Idx => G p.1 p.2.1 p.2.2) q ≠ 0 ∧
        ∀ a, InBigCell Rev (matrixFlag (G a) ((Matrix.isUnit_iff_isUnit_det _).mp (hG a))) := by
  classical
  let d := ∏ a : ι, ∏ j : Fin (n + 1), chartMinor K a j
  have hd : d ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    intro hz
    let G₀ := cellMatrix Rev (fun _ => (0 : K))
    have hc := cellFlag_inBigCell Rev (fun _ => (0 : K))
    have hnz : (bigCellBlock Rev j.val G₀).det ≠ 0 :=
      ((inBigCell_matrixFlag_iff Rev G₀ (cellMatrix_isUnit_det Rev _)).mp hc j).ne_zero
    apply hnz
    have he := congrArg (MvPolynomial.aeval (fun p : Idx => G₀ p.2.1 p.2.2)) hz
    rwa [aeval_chartMinor, map_zero] at he
  obtain ⟨G, hG, h⟩ := exists_invertible_frame_aeval (q * d) (mul_ne_zero hq hd)
  rw [map_mul] at h
  refine ⟨G, hG, (mul_ne_zero_iff.mp h).1, fun a => ?_⟩
  have hminor := (mul_ne_zero_iff.mp h).2
  simp only [d, map_prod] at hminor
  apply (inBigCell_matrixFlag_iff Rev (G a) _).mpr
  intro j
  have hj := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hminor a
    (Finset.mem_univ a)) j (Finset.mem_univ j)
  rw [aeval_chartMinor] at hj
  exact isUnit_iff_ne_zero.mpr hj

private theorem conormalFrameFlag_upper (A B : Mat K) (hA : IsUnit A) (hB : IsUnit B)
    (hupper : B.IsUpperTriangular) :
    conormalFrameFlag (A * B) (hA.mul hB) = conormalFrameFlag A hA :=
  congrArg FlagVarieties.Foundations.RingFlag.toFieldFlag (matrixFlag_mul_of_upper A B
    ((Matrix.isUnit_iff_isUnit_det A).mp hA)
    ((Matrix.isUnit_iff_isUnit_det (A * B)).mp (hA.mul hB))
    ((Matrix.isUnit_iff_isUnit_det B).mp hB) hupper)

private noncomputable def chartFramePolynomial (q : MvPolynomial Idx K) (B : ι → Mat K) :
    MvPolynomial (ι × Cell) K :=
  let P := MvPolynomial (ι × Cell) K
  let M (a : ι) : Mat P :=
    cellMatrix Rev (fun i => MvPolynomial.X (a, i)) * (B a).map (algebraMap K P)
  MvPolynomial.aeval (fun p : Idx => M p.1 p.2.1 p.2.2) q

omit [Fintype ι] in
private theorem chartFramePolynomial_aeval (q : MvPolynomial Idx K) (B : ι → Mat K)
    (x : ι → Cell → K) :
    MvPolynomial.aeval (fun p : ι × Cell => x p.1 p.2) (chartFramePolynomial q B) =
      MvPolynomial.aeval (fun p : Idx => (cellMatrix Rev (x p.1) * B p.1) p.2.1 p.2.2) q := by
  let P := MvPolynomial (ι × Cell) K
  let e : P →ₐ[K] K := MvPolynomial.aeval fun p : ι × Cell => x p.1 p.2
  let M (a : ι) : Mat P :=
    cellMatrix Rev (fun i => MvPolynomial.X (a, i)) * (B a).map (algebraMap K P)
  have hm (a : ι) : (M a).map e = cellMatrix Rev (x a) * B a := by
    have hb : ((B a).map (algebraMap K P)).map e = B a := by
      ext i j
      exact e.commutes (B a i j)
    change (cellMatrix Rev (fun i => MvPolynomial.X (a, i)) *
      (B a).map (algebraMap K P)).map e.toRingHom = _
    rw [Matrix.map_mul, map_cellMatrix, show ((B a).map (algebraMap K P)).map e.toRingHom =
      _ from hb]
    apply congrArg (fun v : Cell → K => cellMatrix Rev v * B a)
    funext i
    exact MvPolynomial.aeval_X _ _
  have hcomp : e.comp (MvPolynomial.aeval (fun p : Idx => M p.1 p.2.1 p.2.2)) =
      MvPolynomial.aeval (fun p : Idx => (cellMatrix Rev (x p.1) * B p.1) p.2.1 p.2.2) :=
    MvPolynomial.algHom_ext fun p => by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      exact congrFun (congrFun (hm p.1) p.2.1) p.2.2
  exact congrArg (fun f : MvPolynomial Idx K →ₐ[K] K => f q) hcomp

/-- On a nonempty principal open subset of the product of reversal big cells,
the Schubert normal maps are surjective for all intersection flags. -/
theorem exists_bigCell_normal_open [PerfectField K] [Infinite K] :
    ∃ q : MvPolynomial (ι × Cell) K, q ≠ 0 ∧
      ∀ x : ι → Cell → K, MvPolynomial.aeval (fun p : ι × Cell => x p.1 p.2) q ≠ 0 →
        ∀ F : CompleteFlag K n, Function.Surjective (schubertNormalMap F (fun a =>
          conormalFrameFlag (cellMatrix Rev (x a))
            ((Matrix.isUnit_iff_isUnit_det _).mpr (cellMatrix_isUnit_det Rev (x a))))) := by
  obtain ⟨q, hq, hopen⟩ := exists_schubert_normal_open (K := K) (ι := ι) (n := n)
  obtain ⟨G, hG, hGeval, hGcell⟩ := exists_frame_in_bigCell q hq
  choose x₀ hx₀ using fun a => exists_cellFlag_revPerm_of_inBigCell (hGcell a)
  let B (a : ι) := (cellMatrix Rev (x₀ a))⁻¹ * G a
  have hB (a : ι) : IsUnit (B a) := (Matrix.isUnit_nonsing_inv_iff.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (cellMatrix_isUnit_det Rev (x₀ a)))).mul (hG a)
  have hupper (a : ι) : (B a).IsUpperTriangular :=
    (matrixFlag_eq_iff _ _ (cellMatrix_isUnit_det Rev (x₀ a))
      ((Matrix.isUnit_iff_isUnit_det _).mp (hG a))).mp (hx₀ a)
  have hfactor (a : ι) : cellMatrix Rev (x₀ a) * B a = G a :=
    Matrix.mul_nonsing_inv_cancel_left _ _ (cellMatrix_isUnit_det Rev (x₀ a))
  refine ⟨chartFramePolynomial q B, ?_, fun x hx F => ?_⟩
  · intro h
    have he := congrArg (MvPolynomial.aeval (fun p : ι × Cell => x₀ p.1 p.2)) h
    rw [chartFramePolynomial_aeval, map_zero] at he
    exact hGeval (by simpa only [hfactor] using he)
  · let U (a : ι) := cellMatrix Rev (x a)
    let G' (a : ι) := U a * B a
    have hU (a : ι) : IsUnit (U a) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (cellMatrix_isUnit_det Rev (x a))
    have hG' (a : ι) : IsUnit (G' a) := (hU a).mul (hB a)
    have hG'eval : MvPolynomial.aeval (fun p : Idx => G' p.1 p.2.1 p.2.2) q ≠ 0 := by
      rwa [chartFramePolynomial_aeval] at hx
    have hflags : (fun a => conormalFrameFlag (G' a) (hG' a)) =
        fun a => conormalFrameFlag (U a) (hU a) :=
      funext fun a => conormalFrameFlag_upper (U a) (B a) (hU a) (hB a) (hupper a)
    exact Eq.mp (congrArg (fun E : ι → CompleteFlag K n =>
      Function.Surjective (schubertNormalMap F E)) hflags) (hopen G' hG' hG'eval F)

end Counting
