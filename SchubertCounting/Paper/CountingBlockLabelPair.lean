module

public import SchubertCounting.Paper.CountingBlockLabelProduct

/-! # Descending a two-block chart product to its labels -/

@[expose] public section

namespace Counting

/-- A chart product compatible with equality of parameter values induces a
product of label sets and multiplies their fiber cardinalities. -/
theorem exists_labelPairEquiv_of_chartProduct {A B C X Y Z : Type*}
    (chart : X ≃ Y × Z) (label : X → A) (low : Y → B) (high : Z → C)
    (hLabel : Function.Surjective label) (hLow : Function.Surjective low)
    (hHigh : Function.Surjective high)
    (hCompat : ∀ x y, label x = label y ↔
      low (chart x).1 = low (chart y).1 ∧ high (chart x).2 = high (chart y).2) :
    ∃ e : A ≃ B × C,
      (∀ x, e (label x) = (low (chart x).1, high (chart x).2)) ∧
      ∀ a, Nat.card {x // label x = a} =
        Nat.card {y // low y = (e a).1} * Nat.card {z // high z = (e a).2} := by
  classical
  let f (a : A) := (low (chart (hLabel a).choose).1, high (chart (hLabel a).choose).2)
  have hF (x : X) : f (label x) = (low (chart x).1, high (chart x).2) := by
    obtain ⟨hl, hh⟩ := (hCompat (hLabel (label x)).choose x).mp (hLabel (label x)).choose_spec
    exact Prod.ext hl hh
  have hInj : Function.Injective f := by
    intro a b he
    have hx := (hCompat (hLabel a).choose (hLabel b).choose).mpr
      ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    exact ((hLabel a).choose_spec.symm.trans hx).trans (hLabel b).choose_spec
  have hSurj : Function.Surjective f := by
    rintro ⟨b, c⟩
    obtain ⟨y, hy⟩ := hLow b
    obtain ⟨z, hz⟩ := hHigh c
    refine ⟨label (chart.symm (y, z)), ?_⟩
    rw [hF, chart.apply_symm_apply]
    exact Prod.ext hy hz
  let e : A ≃ B × C := Equiv.ofBijective f ⟨hInj, hSurj⟩
  have hE (x : X) : e (label x) = (low (chart x).1, high (chart x).2) := hF x
  refine ⟨e, hE, fun a => ?_⟩
  have hFiber (x : X) : label x = a ↔
      low (chart x).1 = (e a).1 ∧ high (chart x).2 = (e a).2 := by
    constructor
    · intro h
      have he := (hE x).symm.trans (congrArg e h)
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · rintro ⟨hl, hh⟩
      apply e.injective
      rw [hE]
      exact Prod.ext hl hh
  let φ : {x // label x = a} ≃ {y // low y = (e a).1} × {z // high z = (e a).2} :=
    (chart.subtypeEquiv (p := fun x => label x = a)
      (q := fun p => low p.1 = (e a).1 ∧ high p.2 = (e a).2) hFiber).trans
      (Equiv.subtypeProdEquivProd (α := Y) (β := Z)
        (p := fun y => low y = (e a).1) (q := fun z => high z = (e a).2))
  exact (Nat.card_congr φ).trans (Nat.card_prod _ _)

end Counting
