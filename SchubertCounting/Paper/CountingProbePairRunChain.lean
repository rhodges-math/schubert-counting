module

public import SchubertCounting.Paper.CountingProbePairCodeAgree
public import SchubertCounting.Paper.CountingProbePairCodeAgreeInit
public import SchubertCounting.Paper.CountingProbePairCodeBlocksSpec
public import SchubertCounting.Paper.CountingProbePairRunDigits

/-!
# The run on windows is the run on tables (proof of Theorem 6.12)

The algorithm runs `W + 1` iterations on windows of `6b` coefficients (`tblRun`), with the bits
of the initial iteration at round `0` and those of digit `t` at round `t + 1`. When the starting
table is a table of a block of `A_0(S_X, S_Y)⁻¹` and Proposition 8.35 holds for both lists, the
coefficient systems of every iteration are consistent, so by `tblIter_iterStep` every round is an
iteration on tables. Hence `tblRun` returns the order stored by a run `RunRel` of tables.

* `iter_solvable`: the coefficient systems of an iteration from a table are consistent.
* `tblRun_runRel`: the order returned by `tblRun` is that of a run of tables.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve ScalarBlocks LinearProgramming

variable {K : Type} [Field K] [DecidableEq K] {mF mG nX nY t : ℕ}

local notation "PX" => Fin ((mF + 2) * nX)
local notation "PY" => Fin ((mG + 2) * nY)

/-- **The coefficient systems of an iteration are consistent**: from a table with `6b`
coefficients of a block of `A_α(S_X, S_Y)⁻¹`, the systems of the update of `𝖸` for `T.double`
have a solution, and for each of their solutions the system of the update of `𝖷` has one. -/
theorem iter_solvable (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix PX PX K) (SY : Fin mG → Matrix PY PY K) (eX : Fin nX) (eY : Fin nY)
    (b : ℕ) (hY : YUpdates C SX SY eY b) (hX : XUpdates C SX SY eX b) (hb : 0 < b)
    {α : Fin mF ⊕ Fin mG → ℤ} (hP : IsUnit (pairPencil C α SX SY)) {r c : Fin t}
    {T : PTable K (PX × PY)} (hT : IsTable (6 * b) T (runBlock C α SX SY r c))
    (εX : Option (Fin mF) → Bool) (εY : Option (Fin mG) → Bool) :
    (∃ solY, YSolves SY eY b εY T.double solY) ∧
      ∀ solY, YSolves SY eY b εY T.double solY →
        ∃ solX, XSolves SX eX b εX (yStepWith b eY εY T.double solY) solX := by
  have hP2 : IsUnit (pairPencil C (fun l => 2 * α l) SX SY) := by
    rw [pairPencil_double]
    exact isUnit_map_double hP
  have hT2 : IsTable (2 * (6 * b)) T.double (runBlock C (fun l => 2 * α l) SX SY r c) := by
    rw [runBlock, pqBlock_double C α SX SY hP]
    exact isTable_double hT
  obtain ⟨hPY, hsY, hTY⟩ := hY _ εY r c _ _ hP2 (by omega) hT2
  refine ⟨hsY, fun solY hsolY => ?_⟩
  exact (hX _ εX r c _ _ hPY (by omega) (hTY solY hsolY)).2.1

/-- The exponents of a run as one vector: `a_i` for `𝖷_i`, `a_{m_F + j}` for `𝖸_j`. -/
def runCosts (aX aY : ℕ → ℤ) : Fin mF ⊕ Fin mG → ℤ :=
  Sum.elim (fun i => aX i.val) (fun j => aY j.val)

/-- **The run on windows is a run on tables.** Let `b > 0`, let Proposition 8.35 hold for both
lists (basis indices `0`), let `A_0(S_X, S_Y)` be invertible and `B ≠ 0` its `(r, c)` inverse
block over `K`, and let every `|a_i| < 2^j`. Then there is a run of tables from the initial
table of `B` whose stored order is the order returned by `tblRun`. -/
theorem tblRun_runRel (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix PX PX K) (SY : Fin mG → Matrix PY PY K) (hXn : 0 < nX)
    (hYn : 0 < nY) (b : ℕ) (hY : YUpdates C SX SY ⟨0, hYn⟩ b)
    (hX : XUpdates C SX SY ⟨0, hXn⟩ b) (hb : 0 < b) (hP : IsUnit (pairPencil C 0 SX SY))
    {r c : Fin t} {B : Matrix (PX × PY) (PX × PY) K}
    (hT : IsTable (6 * b) (initTable B (6 * b)) (runBlock C 0 SX SY r c)) (aX aY : ℕ → ℤ)
    {j : ℕ} (ha : ∀ l, |runCosts (mF := mF) (mG := mG) aX aY l| < (2 : ℤ) ^ j) :
    ∃ T', RunRel SX SY ⟨0, hXn⟩ ⟨0, hYn⟩ b j (runCosts aX aY) (initTable B (6 * b)) T' ∧
      (tblRun nX nY b j SX SY aX aY B).1 = T'.ord := by
  set a := runCosts (mF := mF) (mG := mG) aX aY
  let step := fun t' (st : ℤ × Matrix (Fin ((mF + 2) * nX * ((mG + 2) * nY)) ×
      Fin (6 * b)) (Fin ((mF + 2) * nX * ((mG + 2) * nY))) K) =>
    tblIter b (decide (t' = 0)) (tblStepY nY b _ _ SY (tblFlag mG j t' aY))
      (tblStepX nX b _ SX (tblFlag mF j t' aX)) st
  have hrun : tblRun nX nY b j SX SY aX aY B = loopN step (j + 1) (0, initWindow B (6 * b)) :=
    rfl
  -- the initial iteration
  have hsX0 : (fun i : Fin mF => aX i) = a ∘ Sum.inl := rfl
  have hsY0 : (fun i : Fin mG => aY i) = a ∘ Sum.inr := rfl
  have hεX0 := optBits_tblFlag_zero mF j aX
  have hεY0 := optBits_tblFlag_zero mG j aY
  rw [hsX0] at hεX0
  rw [hsY0] at hεY0
  have hlen0 : (initTable B (6 * b)).coeffs.length = 6 * b := hT.1
  have hsol0 := iter_solvable C SX SY ⟨0, hXn⟩ ⟨0, hYn⟩ b hY hX hb hP hT
    (optBits (tblFlag mF j 0 aX)) (optBits (tblFlag mG j 0 aY))
  obtain ⟨T₁, hI₁, hl₁, he₁⟩ := tblIter_iterStep b true SX SY hXn hYn (tblFlag mF j 0 aX)
    (tblFlag mG j 0 aY) (by rw [tblFlag_zero]; rfl) (by rw [tblFlag_zero]; rfl)
    (initTable B (6 * b)) hlen0 hsol0.1 hsol0.2
  rw [hεX0, hεY0] at hI₁
  obtain ⟨hP1, -, hall₁⟩ := iter_correct C SX SY ⟨0, hXn⟩ ⟨0, hYn⟩ b hY hX hb hP hT
    (runSignBits (a ∘ Sum.inl)) (runSignBits (a ∘ Sum.inr))
  rw [iterExp_sign a ha] at hP1 hall₁
  have hT₁ := hall₁ T₁ hI₁
  have h1 : loopN step 1 (0, initWindow B (6 * b)) = (T₁.ord, tblWin T₁ (6 * b)) := by
    rw [loopN_succ, loopN_zero, tblRun_start]
    exact he₁
  -- the digit iterations
  have hloop : ∀ n ≤ j, ∃ T', DigitRun SX SY ⟨0, hXn⟩ ⟨0, hYn⟩ b j a n T₁ T' ∧
      IsTable (6 * b) T' (runBlock C (fun l => signedOrderPrefix j n (a l)) SX SY r c) ∧
      IsUnit (pairPencil C (fun l => signedOrderPrefix j n (a l)) SX SY) ∧
      loopN step (n + 1) (0, initWindow B (6 * b)) = (T'.ord, tblWin T' (6 * b)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨T₁, rfl, hT₁, hP1, h1⟩
    | succ n ih =>
      intro hn
      obtain ⟨Tn, hDn, hTn, hPn, hen⟩ := ih (by omega)
      have hεX := optBits_tblFlag_succ mF j n aX
      have hεY := optBits_tblFlag_succ mG j n aY
      rw [hsX0] at hεX
      rw [hsY0] at hεY
      have hsol := iter_solvable C SX SY ⟨0, hXn⟩ ⟨0, hYn⟩ b hY hX hb hPn hTn
        (optBits (tblFlag mF j (n + 1) aX)) (optBits (tblFlag mG j (n + 1) aY))
      obtain ⟨T', hI', -, he'⟩ := tblIter_iterStep b false SX SY hXn hYn
        (tblFlag mF j (n + 1) aX) (tblFlag mG j (n + 1) aY) (by rw [tblFlag_zero]; rfl)
        (by rw [tblFlag_zero]; rfl) Tn hTn.1 hsol.1 hsol.2
      rw [hεX, hεY] at hI'
      obtain ⟨hPn1, -, hallN⟩ := iter_correct C SX SY ⟨0, hXn⟩ ⟨0, hYn⟩ b hY hX hb hPn hTn
        (runDigitBits j n (a ∘ Sum.inl)) (runDigitBits j n (a ∘ Sum.inr))
      have hd := iterExp_digit (j := j) (t := n) (by omega) a
      rw [hd] at hPn1 hallN
      refine ⟨T', ⟨Tn, hDn, hI'⟩, hallN T' hI', hPn1, ?_⟩
      rw [loopN_succ, hen]
      exact he'
  obtain ⟨T', hD, -, -, he⟩ := hloop j le_rfl
  refine ⟨T', ⟨T₁, hI₁, hD⟩, ?_⟩
  rw [hrun, he]

end Counting.ProbePair
