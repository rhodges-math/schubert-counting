module

public import SchubertCounting.Paper.CountingFixedJoinProductScalarModel

/-! # Constructing the signed scalar model from a split fixed-tuple certificate -/

@[expose] public section

namespace Counting.FixedJoin.ProductScalarModel

open Matrix SkewFields

variable {E D K : Type} [Field E] [DivisionRing D] [Field K] [Algebra E D]
  {g r s hX hY h : ℕ}

/-- The fixed active split tuple gives both the division-ring certificate and the
independent generic split certificate needed by the signed digit update. -/
def ofFixedSplit (ρ : D →+* Matrix (Fin h) (Fin h) K)
    (ψ : E →+* K) (hConst : ∀ a, ρ ((algebraMap E D) a) = Matrix.scalar (Fin h) (ψ a))
    (Y : Fin r → D) (hh : 0 < h)
    (TX : Fin g → Matrix (Fin hX) (Fin hX) E) (TY : Fin r → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (hs : 0 < s)
    (hPassive : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) (7 * hX * s + 1))
    (hSplit : SplitPreservesFullness ρ (optLetter fun l => (TX l).map ψ) (s + 1))
    (hFixed : PreservesFullness (RingHom.id E) (optLetter TY) (4 * hX * s + 1)) :
    ProductScalarModel E D K (Fin g) (Fin r) s hX hY h := by
  let X := fun l => (optLetter TX l).map (algebraMap E D)
  let XS := optLetter (fun l => (TX l).map ψ)
  have hEntry (l : Option (Fin g)) (a b : Fin hX) :
      ρ (X l a b) = Matrix.scalar (Fin h) (XS l a b) := by
    cases l with
    | none =>
      change ρ ((algebraMap E D) ((1 : Matrix _ _ E) a b)) =
        Matrix.scalar (Fin h) ((1 : Matrix _ _ K) a b)
      rw [hConst]
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
    | some l => exact hConst _
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hActive : PreservesFullness (RingHom.id D) X (s + 1) :=
    preservesFullness_of_split ρ X XS hEntry hSplit
  exact
    { split := ρ
      constMap := ψ
      split_const := hConst
      Y := Y
      split_pos := hh
      TX := TX
      TY := TY
      eX := eX
      eY := eY
      states_pos := hs
      passive := hPassive
      active := hActive
      activeSplit := splitPreservesFullness_of_fixed ρ X XS rfl hEntry hActive
      fixed := hFixed }

end Counting.FixedJoin.ProductScalarModel
