module

public import SchubertCounting.Paper.CountingConormalGlobal

/-! # The global conormal scheme in the trace-pairing realization -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties FlagVarieties.Foundations
open Schubert.Geometry MvPolynomial Matrix

noncomputable section

universe u
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] {n : ℕ}

local notation "Idx" => ConormalChartIndex ι n
local notation "P" => MvPolynomial Idx k
local notation "EndPol" => MvPolynomial (ι × Fin n × Fin n) k
local notation "Mat" => Matrix (Fin n) (Fin n)

/-- The point of the ambient product corresponding to flags and endomorphism matrices. -/
def conormalAmbientPoint {A : Type u} [CommRing A] [Algebra k A]
    (E : ι → CoordinateFlag A n) (C : ι → Mat A) :
    affineSchemeOver k A ⟶ conormalAmbientOver k ι n :=
  Pi.lift (fun j => match j with
    | none => affineOverSpecMap k
        (MvPolynomial.aeval fun p : ι × Fin n × Fin n => C p.1 p.2.1 p.2.2)
    | some a => Over.homMk (FlagScheme.ofRingFlag k (E a)) (FlagScheme.ofRingFlag_toSpec (E a)))

/-- A tuple in a pivot represents its flags and standard-basis endomorphisms
in the ambient relative product. -/
theorem conormalAmbientPoint_chart {A : Type u} [CommRing A] [Algebra k A]
    (w : ι → Equiv.Perm (Fin n)) (x : Idx → A) :
    conormalAmbientPoint (k := k) (conormalChartFlag w x) (conormalChartMatrix w x) =
      affineOverSpecMap k (MvPolynomial.aeval x) ≫ conormalAmbientPivot k w := by
  let f : P →ₐ[k] A := MvPolynomial.aeval x
  have hX : f ∘ MvPolynomial.X = x := funext (MvPolynomial.aeval_X x)
  apply Pi.hom_ext
  intro j
  cases j with
  | none =>
    change _ = (affineOverSpecMap k f ≫ conormalAmbientPivot k w) ≫ conormalAmbientProjection k none
    rw [conormalAmbientPoint, Pi.lift_comp_π, Category.assoc, conormalAmbientPivot_none]
    apply Over.OverMorphism.ext
    let g : EndPol →ₐ[k] A :=
      MvPolynomial.aeval fun p : ι × Fin n × Fin n => conormalChartMatrix w x p.1 p.2.1 p.2.2
    change Spec.map (CommRingCat.ofHom g.toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (conormalEndomorphismCoordinates k w).toRingHom)
    rw [← Spec.map_comp]
    have he : g = f.comp (conormalEndomorphismCoordinates k w) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨a, i, j⟩
      change (MvPolynomial.aeval (R := k) (fun p : ι × Fin n × Fin n =>
        conormalChartMatrix w x p.1 p.2.1 p.2.2)) (MvPolynomial.X (a, i, j)) =
          f ((conormalEndomorphismCoordinates k w) (MvPolynomial.X (a, i, j)))
      rw [aeval_X, conormalEndomorphismCoordinates, aeval_X]
      have hMap := conormalChartMatrix_map_ringHom f.toRingHom w MvPolynomial.X a
      change (conormalChartMatrix w MvPolynomial.X a).map f.toRingHom =
        conormalChartMatrix w (f ∘ MvPolynomial.X) a at hMap
      rw [hX] at hMap
      exact (congr_fun (congr_fun hMap i) j).symm
    exact congrArg (fun g : EndPol →ₐ[k] A => Spec.map (CommRingCat.ofHom g.toRingHom)) he
  | some a =>
    rw [conormalAmbientPoint, Pi.lift_comp_π]
    apply Over.OverMorphism.ext
    change FlagScheme.ofRingFlag k (conormalChartFlag w x a) =
      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (conormalAmbientPivot k w).left) ≫
        (conormalAmbientProjection k (Option.some a)).left
    rw [Category.assoc, conormalAmbientPivot_flagProjection_map, hX]

section Field

variable {K : Type u} [Field K] [Algebra k K]
local notation "V" => CoordinateSpace K n
local notation "End" => Module.End K V

/-- The closed conormal scheme realizes the cotangent locus in the trace pairing:
the endomorphisms annihilate the reference flag stabilizers, their sum is zero,
and all ordered length-`n` products vanish. -/
theorem conormalScheme_trace_locus (E : ι → CompleteFlag K n) (C : ι → End) :
    (∃ p : Spec (CommRingCat.of K) ⟶ conormalScheme (ι := ι) (n := n) k,
      p ≫ conormalSchemeι (ι := ι) (n := n) k =
        (conormalAmbientPoint (k := k) (fun a => RingFlag.ofFieldFlag (E a))
          (fun a => LinearMap.toMatrix' (C a))).left) ↔
      (∀ a A, A ∈ flagStabilizer (E a) → LinearMap.trace K V (C a * A) = 0) ∧
        (∑ a, C a) = 0 ∧ ∀ w : List ι, w.length = n → (w.map C).prod = 0 := by
  obtain ⟨w, x, hE, hC⟩ := exists_conormal_chart_coordinates E C
  have hFlag (a : ι) : conormalChartFlag w x a = RingFlag.ofFieldFlag (E a) := by
    let F : RingFlag K V n := conormalChartFlag w x a
    have h : F.toFieldFlag = E a := hE a
    exact (RingFlag.ofFieldFlag_toFieldFlag F).symm.trans (congrArg RingFlag.ofFieldFlag h)
  have hMat (a : ι) : conormalChartMatrix w x a = LinearMap.toMatrix' (C a) := by
    rw [← hC a, Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin]
    rfl
  rw [← funext hFlag, ← funext hMat, conormalAmbientPoint_chart]
  change (∃ p, p ≫ conormalSchemeι (ι := ι) (n := n) k =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) x).toRingHom) ≫
      (conormalAmbientPivot k w).left) ↔ _
  rw [conormalScheme_point_factors_iff]
  rw [frameConormal_iff _ _ (conormalChartFrame_isUnit w x)]
  simp_rw [hE, hC, lowersFlag_iff_trace_annihilator]


/-- Failure of transversality over a tuple of reference flags is equivalent to a
point of the closed conormal scheme with a nonzero endomorphism. -/
theorem schubert_failure_iff_conormal_point (E : ι → CompleteFlag K n) :
    (∃ F : CompleteFlag K n, ¬ Function.Surjective (schubertNormalMap F E)) ↔
      ∃ C : ι → End, (∃ a, C a ≠ 0) ∧
        ∃ p : Spec (CommRingCat.of K) ⟶ conormalScheme (ι := ι) (n := n) k,
          p ≫ conormalSchemeι (ι := ι) (n := n) k =
            (conormalAmbientPoint (k := k) (fun a => RingFlag.ofFieldFlag (E a))
              (fun a => LinearMap.toMatrix' (C a))).left := by
  rw [schubert_failure_iff_conormal_tuple]
  apply exists_congr
  intro C
  rw [conormalScheme_trace_locus (k := k) E C]
  simp only [ConormalTuple, lowersFlag_iff_trace_annihilator]

end Field

end

end Counting

