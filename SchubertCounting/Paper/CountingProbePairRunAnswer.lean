module

public import SchubertCounting.Paper.CountingProbePairRunDigits
public import SchubertCounting.Paper.CountingProbePairRunScale

/-!
# The answers of the run (proof of Theorem 6.12)

Let `h` be a positive multiple of `h_0`. By Lemma 8.29, for every `α` the matrices
`A_α(𝖷, 𝖸)` and `A_α(S_X, S_Y)` are simultaneously invertible, with blockwise equal minimum entry
orders. The algorithm tests `A_0(S_X, S_Y)` for invertibility over `K`; by Lemma 8.29 at `α = 0`
and the automorphism `𝖷_i ↦ π^{α_i} 𝖷_i`, `𝖸_j ↦ π^{α_{m_F+j}} 𝖸_j`, this decides whether
`A_a(𝖷, 𝖸)` is invertible. If it is, a block vanishing at `α = 0` vanishes at `α = a`, so its
minimum entry order is `+∞`; for each other block, the order stored at the end of the run is
the minimum entry order of that block of `A_a(S_X, S_Y)⁻¹`, hence of `A_a(𝖷, 𝖸)⁻¹`.

* `BlocksAgree`: the conclusion of Lemma 8.29 at `(𝖷, 𝖸)` and `(S_X, S_Y)` for exponents `α`.
* `isUnit_answer`: the invertibility test at `α = 0` over `K`.
* `zeroBlock_answer`: a block vanishing at `α = 0` has minimum entry order `+∞` at `a`.
* `runBlock_answer`: the order stored by every run is the minimum entry order at `a`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve ScalarBlocks

noncomputable section

variable {K : Type} [Field K] {mF mG t p q h : ℕ}

/-- **The conclusion of Lemma 8.29** comparing `A_α(𝖷, 𝖸)` (`scalarOrdinarySquare C α h h`) and
`A_α(S_X, S_Y)`: they are simultaneously invertible, and then every block of their inverses has
the same minimum entry order. -/
def BlocksAgree (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (h : ℕ) (SX : Fin mF → Matrix (Fin p) (Fin p) K)
    (SY : Fin mG → Matrix (Fin q) (Fin q) K) : Prop :=
  (IsUnit (scalarOrdinarySquare C α h h) ↔ IsUnit (pairPencil C α SX SY)) ∧
    (IsUnit (scalarOrdinarySquare C α h h) → ∀ r c : Fin t,
      blockMinOrder (Ring.inverse (scalarOrdinarySquare C α h h)) r c =
        blockMinOrder (Ring.inverse (pairPencil C α SX SY)) r c)

/-- **The invertibility test at `α = 0`**: `A_a(𝖷, 𝖸)` is invertible exactly when `A_0(S_X, S_Y)`
is invertible over `K`. -/
theorem isUnit_answer (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix (Fin p) (Fin p) K) (SY : Fin mG → Matrix (Fin q) (Fin q) K)
    (hL : BlocksAgree C 0 h SX SY) (a : Fin mF ⊕ Fin mG → ℤ) :
    IsUnit (scalarOrdinarySquare C a h h) ↔ IsUnit (pairMat0 C SX SY) :=
  (isUnit_scalarOrdinarySquare_cost C a 0).trans (hL.1.trans (isUnit_pairPencil_zero C SX SY))

/-- **A block vanishing at `α = 0` has minimum entry order `+∞`** at the exponents `a`: by
Lemma 8.29 at `α = 0`, the block of `A_0(𝖷, 𝖸)⁻¹` vanishes, and zero blocks do not depend on the
exponents. -/
theorem zeroBlock_answer (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix (Fin p) (Fin p) K) (SY : Fin mG → Matrix (Fin q) (Fin q) K)
    (hL : BlocksAgree C 0 h SX SY) (a : Fin mF ⊕ Fin mG → ℤ)
    (hU : IsUnit (pairMat0 C SX SY)) {r c : Fin t}
    (hz : pqBlock (Ring.inverse (pairMat0 C SX SY)) r c = 0) :
    blockMinOrder (Ring.inverse (scalarOrdinarySquare C a h h)) r c = ⊤ := by
  have hU0 : IsUnit (scalarOrdinarySquare C 0 h h) :=
    hL.1.mpr ((isUnit_pairPencil_zero C SX SY).mpr hU)
  have hUa : IsUnit (scalarOrdinarySquare C a h h) := (isUnit_answer C SX SY hL a).mpr hU
  obtain ⟨A, hA⟩ := hUa
  obtain ⟨A0, hA0⟩ := hU0
  have h0 : blockMinOrder (Ring.inverse (scalarOrdinarySquare C 0 h h)) r c = ⊤ := by
    rw [hL.2 (hA0 ▸ A0.isUnit) r c, ← minOrd_pqBlock, pqBlock_zero C SX SY hU, hz]
    exact minOrd_eq_top.mpr (Matrix.map_zero _ (map_zero _))
  rw [← hA0, Ring.inverse_unit] at h0
  rw [← hA, Ring.inverse_unit]
  exact (blockMinOrder_top_iff_cost C a 0 A A0 hA hA0 r c).mpr h0

variable [DecidableEq K] {nX nY : ℕ}

local notation "PX" => Fin ((mF + 2) * nX)
local notation "PY" => Fin ((mG + 2) * nY)

/-- **The order stored by the run is the answer** (proof of Theorem 6.12). Let Lemma 8.29 hold at
`α = 0` and at `α = a`, let Proposition 8.35 hold for both lists, `b > 0`, every `|a_i| < 2^j`,
and let `A_0(S_X, S_Y)` be invertible with a nonzero `(r, c)` block `B` of its inverse over `K`.
Then a run from the initial table of `B` exists, and every run ends with the stored order
`min_{i,j} ord_π([A_a(𝖷, 𝖸)⁻¹_{r,c}]_{ij})`. -/
theorem runBlock_answer (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix PX PX K) (SY : Fin mG → Matrix PY PY K) (eX : Fin nX) (eY : Fin nY)
    (b : ℕ) (hL0 : BlocksAgree C 0 h SX SY) {a : Fin mF ⊕ Fin mG → ℤ}
    (hLa : BlocksAgree C a h SX SY) (hY : YUpdates C SX SY eY b) (hX : XUpdates C SX SY eX b)
    (hb : 0 < b) {j : ℕ} (ha : ∀ l, |a l| < (2 : ℤ) ^ j) (hU : IsUnit (pairMat0 C SX SY))
    {r c : Fin t} (hne : pqBlock (Ring.inverse (pairMat0 C SX SY)) r c ≠ 0) :
    (∃ T', RunRel SX SY eX eY b j a
      (initTable (pqBlock (Ring.inverse (pairMat0 C SX SY)) r c) (6 * b)) T') ∧
    ∀ T', RunRel SX SY eX eY b j a
      (initTable (pqBlock (Ring.inverse (pairMat0 C SX SY)) r c) (6 * b)) T' →
      blockMinOrder (Ring.inverse (scalarOrdinarySquare C a h h)) r c = (T'.ord : WithTop ℤ) := by
  have hP0 : IsUnit (pairPencil C 0 SX SY) := (isUnit_pairPencil_zero C SX SY).mpr hU
  have hT0 : IsTable (6 * b) (initTable (pqBlock (Ring.inverse (pairMat0 C SX SY)) r c) (6 * b))
      (runBlock C 0 SX SY r c) := by
    rw [runBlock, pqBlock_zero C SX SY hU]
    exact isTable_init hne _
  obtain ⟨-, hex, hall⟩ := runRel_correct C SX SY eX eY b hY hX hb hP0 hT0 a ha
  refine ⟨hex, fun T' hT' => ?_⟩
  have hUa : IsUnit (scalarOrdinarySquare C a h h) := (isUnit_answer C SX SY hL0 a).mpr hU
  rw [hLa.2 hUa r c, ← minOrd_pqBlock]
  exact (hall T' hT').2.1

end

end Counting.ProbePair
