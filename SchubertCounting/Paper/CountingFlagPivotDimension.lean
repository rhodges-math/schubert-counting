import SchubertCounting.Paper.CountingConormalChartIdeal
import SchubertCounting.FlagVarieties.Charts.Cover
import SchubertCounting.FlagVarieties.Charts.BigCellBaseChange
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! # Dimension of the complete flag scheme from its pivot charts -/

open FlagVarieties Schubert AlgebraicGeometry CategoryTheory Topology
open scoped Matrix

namespace Counting

noncomputable section

universe u

section Ring

variable (k : Type u) [CommRing k] {n : ℕ}

/-- The existing flag big-cell ring is the polynomial algebra on its strictly
lower pivot entries. -/
def bigCellPivotPolynomialEquiv (w : Equiv.Perm (Fin n)) :
    bigCellRing k w ≃ₐ[k] MvPolynomial (FlagChartIndex n) k := by
  let Q := bigCellRing k w
  let P := MvPolynomial (FlagChartIndex n) k
  let W := bigCellUniversalMatrix k w
  let y : ConormalChartIndex Unit n → P := Sum.elim (fun p => MvPolynomial.X p.2) (fun _ => 0)
  let U := conormalChartUnipotent y ()
  let G := conormalChartFrame (fun _ => w) y ()
  have hU := conormalChartUnipotent_lower y ()
  let hP := inBigCell_matrixFlag_perm_mul w hU
  let a : Q →ₐ[k] P := bigCellPoint k hP
  let b : P →ₐ[k] Q := MvPolynomial.aeval fun p : FlagChartIndex n => W (w p.val.1) p.val.2
  have ha : W.map a = G :=
    (map_bigCellPoint w hP).trans (bigCellMatrix_eq_of_perm_mul hP hU rfl)
  have hvar (i j : Fin n) (hij : j < i) :
      G (w i) j = MvPolynomial.X ⟨(i, j), hij⟩ := by
    rw [show G = conormalChartFrame (fun _ => w) y () from rfl, conormalChartFrame_apply]
    simp only [conormalChartUnipotent, Matrix.of_apply, y, hij, dite_eq_left, Sum.elim_inl]
  have hleft : a.comp b = AlgHom.id k P := by
    apply MvPolynomial.algHom_ext
    intro p
    obtain ⟨⟨i, j⟩, hij⟩ := p
    change a (MvPolynomial.aeval (fun p : FlagChartIndex n => W (w p.val.1) p.val.2) _) = _
    rw [MvPolynomial.aeval_X]
    change (W.map a) (w i) j = _
    rw [ha, hvar i j hij]
    rfl
  have hb : G.map b = W := by
    obtain ⟨V, hV, hW⟩ := bigCellMatrix_eq_perm_mul (inBigCell_bigCellUniversalFlag k w)
    ext r j
    obtain ⟨i, rfl⟩ := w.surjective r
    have hw : W (w i) j = V i j := by
      change bigCellMatrix (inBigCell_bigCellUniversalFlag k w) (w i) j = _
      rw [hW]
      simp [PEquiv.toMatrix_toPEquiv_mul]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · rw [Matrix.map_apply, hvar i j hlt]
      exact MvPolynomial.aeval_X _ _
    · rw [Matrix.map_apply, hw, hV.2]
      have hg : G (w j) j = 1 := (conormalChartFrame_apply (fun _ => w) y () j j).trans (hU.2 j)
      rw [hg, map_one]
    · rw [Matrix.map_apply, hw, hV.1 (OrderDual.toDual_lt_toDual.mpr hgt)]
      have hg : G (w i) j = 0 := (conormalChartFrame_apply (fun _ => w) y () i j).trans
        (hU.1 (OrderDual.toDual_lt_toDual.mpr hgt))
      rw [hg, map_zero]
  have hright : b.comp a = AlgHom.id k Q := by
    apply bigCellRing_algHom_ext
    rw [← map_map_algHom W a b, ha, hb]
    rfl
  exact AlgEquiv.ofAlgHom a b hleft hright

end Ring

variable (k : Type u) [Field k]

/-- The Krull dimension of the complete flag scheme is the number of strict
lower entries in its pivot charts, hence the length of the reversing permutation. -/
theorem flagScheme_dimension (n : ℕ) :
    topologicalKrullDim (FlagScheme k n) =
      (FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) : ℕ) := by
  have hdim (w : Equiv.Perm (Fin n)) : topologicalKrullDim (bigCellChartScheme k w) =
      (FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) : ℕ) := by
    change topologicalKrullDim (PrimeSpectrum (bigCellRing k w)) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      ringKrullDim_eq_of_ringEquiv (bigCellPivotPolynomialEquiv k w).toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, card_flagChartIndex]
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun w => bigCellChart k w)
    (fun w => (bigCellChart k w).isOpenEmbedding) (exists_mem_bigCell k)]
  simp only [hdim, iSup_const]

end

end Counting
