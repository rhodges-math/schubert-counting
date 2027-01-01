module

public import SchubertCounting.Paper.CountingBlockLabelWeights
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Passing a product of chart solutions to its labels and valuation fibers -/

@[expose] public section

namespace Counting

/-- A product of solution sets descends to the product of label sets when every
label occurs and equality of labels agrees with equality of the component labels.
The same equivalence identifies every label fiber with the product of its fibers. -/
theorem exists_labelProductEquiv_of_chartProduct {A B X Y : Type*} (k : ℕ)
    (chart : X ≃ (Fin k → Y)) (label : X → A) (baseLabel : Y → B)
    (hLabel : Function.Surjective label) (hBase : Function.Surjective baseLabel)
    (hCompat : ∀ x y : X, label x = label y ↔ ∀ i, baseLabel (chart x i) = baseLabel (chart y i)) :
    ∃ e : A ≃ (Fin k → B),
      (∀ x, e (label x) = fun i => baseLabel (chart x i)) ∧
      ∀ a, Nat.card {x // label x = a} = ∏ i, Nat.card {y // baseLabel y = e a i} := by
  classical
  let f (a : A) (i : Fin k) := baseLabel (chart (hLabel a).choose i)
  have hF (x : X) : f (label x) = fun i => baseLabel (chart x i) :=
    funext ((hCompat (hLabel (label x)).choose x).mp (hLabel (label x)).choose_spec)
  have hInj : Function.Injective f := by
    intro a b he
    have hx := (hCompat (hLabel a).choose (hLabel b).choose).mpr (fun i => congrFun he i)
    exact ((hLabel a).choose_spec.symm.trans hx).trans (hLabel b).choose_spec
  have hSurj : Function.Surjective f := by
    intro b
    choose y hy using fun i => hBase (b i)
    refine ⟨label (chart.symm y), ?_⟩
    rw [hF, chart.apply_symm_apply]
    exact funext hy
  let e : A ≃ (Fin k → B) := Equiv.ofBijective f ⟨hInj, hSurj⟩
  have hE (x : X) : e (label x) = fun i => baseLabel (chart x i) := hF x
  refine ⟨e, hE, ?_⟩
  intro a
  have hFiber (x : X) : label x = a ↔ ∀ i, baseLabel (chart x i) = e a i := by
    constructor
    · intro h i
      simpa only [h] using (congrFun (hE x) i).symm
    · intro h
      apply e.injective
      rw [hE]
      exact funext h
  let φ : {x : X // label x = a} ≃ (∀ i, {y : Y // baseLabel y = e a i}) :=
    (chart.subtypeEquiv hFiber).trans Equiv.subtypePiEquivPi
  exact (Nat.card_congr φ).trans Nat.card_pi

end Counting
