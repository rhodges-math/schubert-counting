module

public import SchubertCounting.Paper.CountingPrimeTestDefs
public import SchubertCounting.Paper.CountingPrimeReadData

/-!
# Soundness of the test at one prime

At a retained prime, the output of `primeTest` has the properties
`PrimeSound` of part (i): the order is `δ_{p₀}` returned by the lattice optimizer, which is the
maximum `d` of `vol R - vol V` over the lattice pairs with `A_f V ⊆ R` and the order of `det H_ℓ(θ)`
divided by `ℓ`; `primeData_read` then reads `Δ mod p` and the numerators, and the values at `θ = 0`
lie in `𝔽_p`, vanish off the prescribed columns (checked by the reading), and are `1` on the anchors
(the anchor identities, `scaledNum_anchor`).
-/

@[expose] public section

namespace Counting

open Complexity LinearProgramming Polynomial

/-- The properties of the lattice optimizer in polynomial time for a function `f`. -/
def OptSpec (f : List Bool → List Bool) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r s m W : ℕ) (B : Fin m → Fin s → Fin s → AcycDesc p r)
    (a : Fin r → ℤ) (b : Fin m → ℤ), (∀ i, Fits W (a i)) → (∀ t, Fits W (b t)) →
    ((descData B a b 0).HasFull → ∃ d, (descData B a b 0).IsMaxValue d ∧
        (descData B a b 0).MinFormula d ∧ f (optimizerEnc W B a b) = true :: intEnc d) ∧
    (¬ (descData B a b 0).HasFull → f (optimizerEnc W B a b) = [false])

/-- The properties of the leading-data test in polynomial time for a function `f`. -/
def LeadSpec (f : List Bool → List Bool) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r s m t W : ℕ) (B : Fin m → Fin s → Fin s → AcycDesc p r)
    (a : Fin r → ℤ) (b : Fin m → ℤ) (g : Fin s → ℤ) (E : Fin t → Fin s → AcycDesc p r)
    (e0 : Fin t → ℤ), (∀ i, Fits W (a i)) → (∀ i, Fits W (b i)) → (∀ i, Fits W (g i)) →
    (∀ i, Fits W (e0 i)) →
    ((f (leadingTestEnc W B a b g E e0)).headD false = true →
      ∃ (q : (ZMod p)[X]) (hq : q.Monic) (_ : Fact (Irreducible q)) (ℓ : ℕ)
        (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) (AdjoinRoot q)) (χn χd : (AdjoinRoot q)[X])
        (Cn Cd : Fin t × Fin ℓ → Fin s × Fin ℓ → (AdjoinRoot q)[X]),
        f (leadingTestEnc W B a b g E e0) = true :: leadEnc hq ℓ Z χn χd Cn Cd ∧
        (descData B a b g).LeadSound (descObs E) e0 ℓ Z χn χd Cn Cd) ∧
    (∀ (d : ℤ) (Vs Rs : Set (Fin s → Laur (SkewD (ZMod p) r)))
      (GV GR GR' : Matrix (Fin s) (Fin s) (Laur (SkewD (ZMod p) r))),
      (descData B a b g).IsLeastMaxPair d Vs Rs → (descData B a b g).IsMaxValue d →
      latOf GV = Vs → latOf GR = Rs → GR * GR' = 1 → GR' * GR = 1 →
      ∀ (ordE : Fin t → Fin s → WithTop ℤ) (invH0 : Bool),
        (∀ i j, ordE i j = ordL (((descData B a b g).obsMat (descObs E) e0 * GV) i j)) →
        (invH0 = true ↔ IsUnit (redMat (GR' * (descData B a b g).pencilSum * GV))) →
        (f (leadingTestEnc W B a b g E e0)).headD false = OptData.leadingTest ordE invH0)

variable {n : ℕ}

/-- The rank of an allowed position is below their number. -/
theorem allowedRank_lt {z : Equiv.Perm (Fin n)} (f : AllowedPos z) :
    allowedRank f < Fintype.card (AllowedPos z) :=
  ((Fintype.orderIsoFinOfCardEq (AllowedPos z) rfl).symm f).isLt

/-- The rank determines the allowed position. -/
theorem allowedRank_inj {z : Equiv.Perm (Fin n)} {f f' : AllowedPos z}
    (h : allowedRank f = allowedRank f') : f = f' :=
  (Fintype.orderIsoFinOfCardEq (AllowedPos z) rfl).symm.injective (Fin.ext h)

/-- The prescribed column of a position is the column of its anchor. -/
theorem allowedRank_eq_iff {a a' z : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)}
    (hL : L.IsLabel z) (e : LowerPos n) (f : AllowedPos z) :
    allowedRank f = allowedRank (labelCol hL e) ↔ anchorRows z L f = L.anchor e := by
  refine ⟨fun h => by rw [allowedRank_inj h, anchorRows_labelCol], fun h => ?_⟩
  rw [anchorRows_injective hL.card_anchor (h.trans (anchorRows_labelCol hL e).symm)]

variable {a a' z : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)} (hL : L.IsLabel z)
  {p : ℕ} [Fact p.Prime] {Lin fO fL R : List Bool → List Bool} {y : List Bool}

end Counting
