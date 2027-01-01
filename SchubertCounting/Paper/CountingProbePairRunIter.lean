module

public import SchubertCounting.Paper.CountingProbePairRunDouble
public import SchubertCounting.Paper.CountingProbePairUpdateStep

/-!
# One iteration of the proof of Theorem 6.12

For bits `ε_0, …, ε_m`, one iteration replaces each exponent `α_i` by `2α_i + ε_i - ε_0` in three
steps, with the same `ε_0` in both updates:

1. substitute `π²` for `π` in the stored table (`PTable.double`, `6b → 12b` coefficients);
2. update the exponents of `𝖸` by Proposition 8.35 with `k = 12b` (`yStepWith`, `→ 9b`);
3. update the exponents of `𝖷` by Proposition 8.35 with `k = 9b` (`xStepWith`, `→ 6b`).

The conclusion of Proposition 8.35 for either list is recorded as `YUpdates`, `XUpdates`: if
`A_α(S_X, S_Y)` is invertible and `T` is a table of the `(r, c)` block of its inverse with
`k > 3b` coefficients, then `A_{α'}(S_X, S_Y)` is invertible, the coefficient systems of the
update are consistent, and every solution gives a table of the `(r, c)` block of
`A_{α'}(S_X, S_Y)⁻¹` with `k - 3b` coefficients.

* `yExp`, `xExp`: the exponents after an update of `𝖸`, of `𝖷`.
* `iterExp`: the exponents `2α + ε - ε_0` after one iteration.
* `IterStep`: `T'` is obtained from `T` by one iteration, with some solutions of the systems.
* `iter_correct`: the iteration invariant: a table with `6b` coefficients of a block of
  `A_α(S_X, S_Y)⁻¹` becomes a table with `6b` coefficients of the same block of
  `A_{α'}(S_X, S_Y)⁻¹`, `α' = 2α + ε - ε_0`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve ScalarBlocks

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {mF mG nX nY t : ℕ}

/-- The exponents after an update of the exponents of `𝖸` with bits `ε`:
`α_{m_F+j} + ε_j - ε_0`, the others unchanged. -/
def yExp (α : Fin mF ⊕ Fin mG → ℤ) (ε : Option (Fin mG) → Bool) : Fin mF ⊕ Fin mG → ℤ :=
  Sum.elim (fun i => α (.inl i))
    (fun j => α (.inr j) + ((ε (some j)).toNat : ℤ) - ((ε none).toNat : ℤ))

/-- The exponents after an update of the exponents of `𝖷` with bits `ε`:
`α_i + ε_i - ε_0`, the others unchanged. -/
def xExp (α : Fin mF ⊕ Fin mG → ℤ) (ε : Option (Fin mF) → Bool) : Fin mF ⊕ Fin mG → ℤ :=
  Sum.elim (fun i => α (.inl i) + ((ε (some i)).toNat : ℤ) - ((ε none).toNat : ℤ))
    (fun j => α (.inr j))

/-- **The exponents after one iteration**: `2α_i + ε_i - ε_0`. -/
def iterExp (α : Fin mF ⊕ Fin mG → ℤ) (εX : Option (Fin mF) → Bool)
    (εY : Option (Fin mG) → Bool) : Fin mF ⊕ Fin mG → ℤ :=
  xExp (yExp (fun l => 2 * α l) εY) εX

local notation "PX" => Fin ((mF + 2) * nX)
local notation "PY" => Fin ((mG + 2) * nY)

/-- The `(r, c)` block of `A_α(S_X, S_Y)⁻¹`. -/
abbrev runBlock (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix PX PX K) (SY : Fin mG → Matrix PY PY K)
    (r c : Fin t) : Matrix (PX × PY) (PX × PY) (Laur K) :=
  pqBlock (Ring.inverse (pairPencil C α SX SY)) r c

/-- **Proposition 8.35 for the exponents of `𝖸`**, as used in the proof of Theorem 6.12. -/
def YUpdates (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix PX PX K) (SY : Fin mG → Matrix PY PY K) (eY : Fin nY) (b : ℕ) :
    Prop :=
  ∀ (α : Fin mF ⊕ Fin mG → ℤ) (ε : Option (Fin mG) → Bool) (r c : Fin t) (k : ℕ)
    (T : PTable K (PX × PY)), IsUnit (pairPencil C α SX SY) → 3 * b < k →
    IsTable k T (runBlock C α SX SY r c) →
    IsUnit (pairPencil C (yExp α ε) SX SY) ∧ (∃ sol, YSolves SY eY b ε T sol) ∧
      ∀ sol, YSolves SY eY b ε T sol →
        IsTable (k - 3 * b) (yStepWith b eY ε T sol) (runBlock C (yExp α ε) SX SY r c)

/-- **Proposition 8.35 for the exponents of `𝖷`**, as used in the proof of Theorem 6.12. -/
def XUpdates (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix PX PX K) (SY : Fin mG → Matrix PY PY K) (eX : Fin nX) (b : ℕ) :
    Prop :=
  ∀ (α : Fin mF ⊕ Fin mG → ℤ) (ε : Option (Fin mF) → Bool) (r c : Fin t) (k : ℕ)
    (T : PTable K (PX × PY)), IsUnit (pairPencil C α SX SY) → 3 * b < k →
    IsTable k T (runBlock C α SX SY r c) →
    IsUnit (pairPencil C (xExp α ε) SX SY) ∧ (∃ sol, XSolves SX eX b ε T sol) ∧
      ∀ sol, XSolves SX eX b ε T sol →
        IsTable (k - 3 * b) (xStepWith b eX ε T sol) (runBlock C (xExp α ε) SX SY r c)

/-- **One iteration** with bits `εX`, `εY`: `T'` is obtained from `T` by substituting `π²` for
`π`, updating the exponents of `𝖸`, then those of `𝖷`, with some solutions of the coefficient
systems. -/
def IterStep (SX : Fin mF → Matrix PX PX K) (SY : Fin mG → Matrix PY PY K) (eX : Fin nX)
    (eY : Fin nY) (b : ℕ) (εX : Option (Fin mF) → Bool) (εY : Option (Fin mG) → Bool)
    (T T' : PTable K (PX × PY)) : Prop :=
  ∃ solY solX, YSolves SY eY b εY T.double solY ∧
    XSolves SX eX b εX (yStepWith b eY εY T.double solY) solX ∧
    T' = xStepWith b eX εX (yStepWith b eY εY T.double solY) solX

/-- **The iteration invariant** (proof of Theorem 6.12). Let `b > 0`, let `A_α(S_X, S_Y)` be
invertible and let `T` be a table of its `(r, c)` block with `6b` coefficients. For bits with a
common `ε_0`, `A_{α'}(S_X, S_Y)` is invertible for `α' = 2α + ε - ε_0`, an iteration from `T`
exists, and every iteration from `T` gives a table of the `(r, c)` block of `A_{α'}(S_X, S_Y)⁻¹`
with `6b` coefficients. -/
theorem iter_correct (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix PX PX K) (SY : Fin mG → Matrix PY PY K) (eX : Fin nX) (eY : Fin nY)
    (b : ℕ) (hY : YUpdates C SX SY eY b) (hX : XUpdates C SX SY eX b) (hb : 0 < b)
    {α : Fin mF ⊕ Fin mG → ℤ} (hP : IsUnit (pairPencil C α SX SY)) {r c : Fin t}
    {T : PTable K (PX × PY)} (hT : IsTable (6 * b) T (runBlock C α SX SY r c))
    (εX : Option (Fin mF) → Bool) (εY : Option (Fin mG) → Bool) :
    IsUnit (pairPencil C (iterExp α εX εY) SX SY) ∧
      (∃ T', IterStep SX SY eX eY b εX εY T T') ∧
      ∀ T', IterStep SX SY eX eY b εX εY T T' →
        IsTable (6 * b) T' (runBlock C (iterExp α εX εY) SX SY r c) := by
  have hP2 : IsUnit (pairPencil C (fun l => 2 * α l) SX SY) := by
    rw [pairPencil_double]
    exact isUnit_map_double hP
  have hT2 : IsTable (2 * (6 * b)) T.double (runBlock C (fun l => 2 * α l) SX SY r c) := by
    rw [runBlock, pqBlock_double C α SX SY hP]
    exact isTable_double hT
  obtain ⟨hPY, ⟨solY, hsolY⟩, hTY⟩ := hY _ εY r c _ _ hP2 (by omega) hT2
  have hTY' : ∀ sol, YSolves SY eY b εY T.double sol →
      IsTable (9 * b) (yStepWith b eY εY T.double sol)
        (runBlock C (yExp (fun l => 2 * α l) εY) SX SY r c) := fun sol hs => by
    have := hTY sol hs
    rwa [show 2 * (6 * b) - 3 * b = 9 * b by omega] at this
  obtain ⟨hPX, ⟨solX, hsolX⟩, -⟩ := hX _ εX r c _ _ hPY (by omega) (hTY' solY hsolY)
  refine ⟨hPX, ⟨_, solY, solX, hsolY, hsolX, rfl⟩, ?_⟩
  rintro T' ⟨sY, sX, hsY, hsX, rfl⟩
  have := (hX _ εX r c _ _ hPY (by omega) (hTY' sY hsY)).2.2 sX hsX
  rwa [show 9 * b - 3 * b = 6 * b by omega] at this

end

end Counting.ProbePair
