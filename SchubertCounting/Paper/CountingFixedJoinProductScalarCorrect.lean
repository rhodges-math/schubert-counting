module

public import SchubertCounting.Paper.CountingFixedJoinProductScalarRun

/-! # The exact typed signed scalar orders for a full shared square -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open Matrix SkewFields

variable {E D S ι κ : Type} [Field E] [DivisionRing D] [Field S] [Algebra E D] [DecidableEq E]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h : ℕ}

variable (M : ProductScalarModel E D S ι κ s hX hY h)

local notation "G" => MNSeries (CostGroup ι 0) D
local notation "base" => ((JoinPoint.base, JoinPoint.base) : JoinPoint ι × JoinPoint κ)
local notation "budget" => (2 * hX * s)

/-- The common-square test returns failure exactly when its constant intrinsic
square is singular. -/
theorem scalarOrders_of_not_full (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (width : ℕ) (costX : ι → ℤ) (costY : κ → ℤ) (v : Fin s → E) (rs : List (Fin s → E))
    (hn : ¬ IsUnit (M.square (constantLaurentCoeffs C))) :
    productScalarOrders C M.TX M.TY M.eX M.eY width costX costY v rs = none := by
  unfold productScalarOrders
  rw [ite_eq_right (fun h => hn ((M.constantTest C (Nat.le_succ s)).mp h))]

/-- Every requested scalar order agrees with the Laurent order in the active
pencil over its passive division ring, including infinite orders. -/
theorem scalarOrders_correct (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (width : ℕ) (costX : ι → ℤ) (costY : κ → ℤ)
    (hCostX : ∀ i, |costX i| < (2 : ℤ) ^ width) (hCostY : ∀ j, |costY j| < (2 : ℤ) ^ width)
    (v : Fin s → E) (rs : List (Fin s → E))
    (hBase : productBaseFull C M.TX M.TY M.eX M.eY = true)
    (J : (Matrix (Fin s) (Fin s) (Laur G))ˣ)
    (hJ : J.val = M.square (OrderPrice.valuedCoefficients C (Sum.elim costX costY))) :
    productScalarOrders C M.TX M.TY M.eX M.eY width costX costY v rs =
      some (rs.map (fun u => ordL (genericScalarOutput J
        (mapL (algebraMap E D) ∘ MNSeries.C ∘ u) (mapL (algebraMap E D) ∘ MNSeries.C ∘ v)))) := by
  let F (u : Fin s → E) := ordL (genericScalarOutput J
    (mapL (algebraMap E D) ∘ MNSeries.C ∘ u) (mapL (algebraMap E D) ∘ MNSeries.C ∘ v))
  let row (u : Fin s → E) : Option (WithTop ℤ) :=
    if productBaseFull (productOrderBorder C u v) M.TX M.TY M.eX M.eY then
      (productOrderRun M.TX M.TY M.eX M.eY budget width costX costY
        (productOrderInitial C M.TX M.TY M.eX M.eY u v budget)).map fun state => ↑state.order
    else some ⊤
  have hFull := (M.constantTest C (Nat.le_succ s)).mp hBase
  obtain ⟨J₀, hJ₀⟩ := hFull
  have hRow (u : Fin s → E) : row u = some (F u) := by
    let W := OrderPrice.valuedCoefficients C (Sum.elim costX costY)
    let u₀ : Fin s → Laur E := MNSeries.C ∘ u
    let v₀ : Fin s → Laur E := MNSeries.C ∘ v
    let f := genericScalarOutput J (mapL (algebraMap E D) ∘ u₀) (mapL (algebraMap E D) ∘ v₀)
    have hRun := M.run_correct C u v width costX costY hCostX hCostY (hJ₀ ▸ J₀.isUnit)
    have hTest := M.borderTest C u v J₀ hJ₀
    by_cases hBorder : productBaseFull (productOrderBorder C u v) M.TX M.TY M.eX M.eY = true
    · have hO : M.output (constantLaurentCoeffs C) u₀ v₀ base ≠ 0 := hTest.mp hBorder
      have hP : M.output W u₀ v₀ base ≠ 0 := fun hz => hO (hRun.2.1.mp hz)
      have hf : f ≠ 0 := fun hz => hP ((M.base_zero_iff W u₀ v₀ J hJ).mpr hz)
      have hInitial := M.initial_represents C u v (hJ₀ ▸ J₀.isUnit)
      have hStart := M.initial_order C u v (hJ₀ ▸ J₀.isUnit) hO
      obtain ⟨d, out, hReturned, hOrder, hRep⟩ := hRun.2.2 0 _ hStart hInitial
      have hOrd : d = ordZ f := hOrder.unique (M.hasOrder W u₀ v₀ J hJ hf)
      dsimp only [row]
      rw [ite_eq_left hBorder, hReturned]
      change some (out.order : WithTop ℤ) = some (ordL f)
      rw [hRep.1, hOrd, ordL_of_ne hf]
    · have hO : M.output (constantLaurentCoeffs C) u₀ v₀ base = 0 := by
        by_contra hn
        exact hBorder (hTest.mpr hn)
      have hP : M.output W u₀ v₀ base = 0 := hRun.2.1.mpr hO
      have hf : f = 0 := (M.base_zero_iff W u₀ v₀ J hJ).mp hP
      dsimp only [row]
      rw [ite_eq_right hBorder]
      change some ⊤ = some (ordL f)
      simp [ordL, hf]
  simp only [productScalarOrders, hBase, ite_true]
  change rs.mapM row = some (rs.map F)
  induction rs with
  | nil => rfl
  | cons u us ih => simp [List.mapM_cons, hRow, ih]

end Counting.FixedJoin.ProductScalarModel
