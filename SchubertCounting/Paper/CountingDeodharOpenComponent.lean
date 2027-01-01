module

public import SchubertCounting.Paper.CountingDeodharWordOpen
public import SchubertCounting.Paper.CountingMarshRietschPositive

/-! # Lemma 2.24: the positive Deodhar component is an open dense torus

For `γ ≤ τ` and a reduced word for `τ`, the scan `scanSubexpr word γ` is the positive
distinguished subexpression for `γ`. Over a field `k` the torus chart
`deodharWordTorusMorphism` is an open immersion with dense image in the open Richardson cell,
and on points over any coefficient algebra it is the ordered shear product
`q ↦ (∏_{j ∈ J°} (I + q_j E_{a_j b_j})) P_γ`. Over a division ring this product is a bijection
from `(Dˣ)^{J°}` onto the Deodhar component of the scan.
-/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory BruhatIntervals BruhatIntervals.TypeA FlagVarieties
open Matrix MarshRietsch

noncomputable section

universe u
variable {n : ℕ} (k : Type u) [Field k] (D : Type*) [DivisionRing D]
local notation "cs" => permutationCoxeterSystem n

/-- An omitted position of the scan is an omission of the scanned subexpression. -/
theorem mem_subexprOmissions_scan {word : List (Fin (n - 1))} {γ : Equiv.Perm (Fin n)}
    {x : Fin word.length} (hx : x ∈ omittedPositions word γ) :
    x ∈ subexprOmissions (scanSubexpr word γ) := by
  have h := (List.mem_filter.mp hx).2
  change (scanSubexpr word γ).choiceAt x = false
  simpa [isSelected] using h

/-- **Lemma 2.24.** Fix `γ ≤ τ` and a reduced word `τ` for `τ`; the scan is the positive
distinguished subexpression `γ` of `τ` for `γ`. Over a field `k`, the torus chart is an open
immersion, hence an isomorphism from the torus `(k^×)^{J°}` onto its image, which is the
principal open set of the product of the word readings and is dense in `R°_{γ,τ}`; on points
over every `k`-algebra it is `q ↦ (∏_{j ∈ J°} (I + q_j E_{a_j b_j})) P_γ E•` with the factors in
increasing order of `j`. Over a division ring `D`, `b_j < a_j` at every omitted position, and
`q ↦ (∏_{j ∈ J°} (I + q_j E_{a_j b_j})) P_γ E•` is a bijection from `(Dˣ)^{J°}` onto the Deodhar
component indexed by `γ`. -/
theorem deodhar_open_component {word : List (Fin (n - 1))} {γ : Equiv.Perm (Fin n)}
    (hred : (cs).IsReduced word) (hγ : (cs).BruhatLE γ ((cs).wordProd word)) :
    IsOpenImmersion (deodharWordTorusMorphism k word γ hred hγ) ∧
      (∃ e : deodharTorusScheme k ((cs).wordProd word) γ ≅
          (deodharWordTorusMorphism k word γ hred hγ).opensRange.toScheme,
        e.hom ≫ (deodharWordTorusMorphism k word γ hred hγ).opensRange.ι =
          deodharWordTorusMorphism k word γ hred hγ) ∧
      (deodharWordTorusMorphism k word γ hred hγ).opensRange =
        PrimeSpectrum.basicOpen (deodharWordOpenElement k word γ) ∧
      DenseRange (deodharWordTorusMorphism k word γ hred hγ) ∧
      (∀ {A : Type u} [CommRing A] [Algebra k A]
          (f : DeodharTorusRing k ((cs).wordProd word) γ →ₐ[k] A),
        let H := richardsonPointFrame ((cs).wordProd word) γ
          (f.comp (deodharWordTorusComorphism (k := k) word γ hred hγ))
        let q : ℕ → A := deodharTorusParams ((cs).wordProd word) γ f
        let F : Matrix (Fin n) (Fin n) A :=
          shearProd ((shearRoots word γ).map Prod.swap) q * permBlock γ
        let hF : IsUnit F.det :=
          Eq.mp (congrArg (fun M : Matrix (Fin n) (Fin n) A => IsUnit M.det)
            (deodharWordMatrix_eq_orderedShears hred hγ q)) (deodharWordMatrix_det_isUnit hred hγ q)
        matrixFlag H (richardsonPointFrame_det_isUnit ((cs).wordProd word) γ
          (f.comp (deodharWordTorusComorphism (k := k) word γ hred hγ))) = matrixFlag F hF) ∧
      ((scanSubexpr word γ).prefixProd cs word.length = γ ∧
        IsDistinguished cs (scanSubexpr word γ) ∧ IsPositive cs (scanSubexpr word γ)) ∧
      (∀ j ∈ subexprOmissions (scanSubexpr word γ),
        (scanSubexpr word γ).prefixProd cs j.val (letterLeft word[j.val]) <
          (scanSubexpr word γ).prefixProd cs j.val (letterRight word[j.val])) ∧
      Set.BijOn (fun q : subexprOmissions (scanSubexpr word γ) → Dˣ =>
          (Quotient.mk _ (shearProd ((shearRoots word γ).map Prod.swap) (fun r =>
            if h : r < (omittedPositions word γ).length then
              (q ⟨(omittedPositions word γ)[r], mem_subexprOmissions_scan (List.getElem_mem h)⟩ : D)
            else 0) * permBlock γ) : MatrixFlag n D))
        Set.univ (deodharComponentFlags (scanSubexpr word γ)) := by
  obtain ⟨hz, hd, hpos, -⟩ := scanSubexpr_eq hred hγ
  obtain ⟨hlt, hbij⟩ := deodhar_open_bijOn (D := D) hred (scanSubexpr word γ) hd hpos
  refine ⟨inferInstance, ⟨deodharWordTorusIsoOpen k word γ hred hγ,
    Scheme.Hom.isoOpensRange_hom_ι _⟩, deodharWordTorusMorphism_opensRange k word γ hred hγ,
    deodharWordTorusMorphism_denseRange k word γ hred hγ,
    fun f => deodharWordTorusMorphism_orderedFlag k word γ hred hγ f, ⟨hz, hd, hpos⟩, hlt,
    hbij.congr ?_⟩
  intro q _
  have h1 := marshRietschPrefix_positive (scanSubexpr word γ) hpos hd q (fun _ => 0)
    word.length le_rfl
  rw [List.take_of_length_le (by simp)] at h1
  have h2 := marshRietschPrefix_scan_eq hred hγ q (fun _ => 0)
  simp only
  rw [← h1, h2]

end

end Counting
