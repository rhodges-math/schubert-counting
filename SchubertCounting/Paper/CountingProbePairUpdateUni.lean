module

public import SchubertCounting.Paper.CountingProbePairUpdateXPair
public import SchubertCounting.Paper.CountingProbePairBlocksClosed

/-! # Proposition 8.35 at the tuples of Construction 7.36

Let `T_X = UX.tuple` and `T_Y = UY.tuple` be the tuples of Construction 7.36 for the inputs of
(8.27), with probe tuples `S_X = probeX UX eX`, `S_Y = probeY UY eY`, `b = budget UX = ps`, and
let `h` be a positive multiple of `h_0 = h_X h_Y`. The algebra `E ∋ Y_j` of Proposition 5.31
(`realYAlgebra`) satisfies the hypotheses of §7.3 at `T_X` (`squareFit_realY`), and `K` satisfies
them at `T_Y` with size bound `2b` (`squareFit_field`), so Proposition 8.35 holds with no further
hypotheses.

* `two_list_update_uni`: Proposition 8.35 for both lists.
* `yUpdates_uni`, `xUpdates_uni`: the same in the form used in the proof of Theorem 6.12.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve CentralMultivar BitStep

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F L M F' L' M' : Type} [Field F]
  [Field L] [Field M] [Field F'] [Field L'] [Field M'] [Algebra K F] [Algebra K M] [Algebra F L]
  [Algebra F M] [Algebra L M] [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M]
  [IsScalarTower K F M] [Algebra K F'] [Algebra K M'] [Algebra F' L'] [Algebra F' M']
  [Algebra L' M'] [Fintype F'] [Finite L'] [Finite M'] [IsScalarTower F' L' M']
  [IsScalarTower K F' M'] {s mF mG h t : ℕ}

omit [DecidableEq K] in
/-- The two fits of §7.3 at the tuples of Construction 7.36, for `h` a positive multiple of
`h_0`: `E` of Proposition 5.31 at `T_X` and `K` at `T_Y` with size bound `2b`. -/
theorem pair_fits_uni (UX : UniSquareData K F L M s mF)
    (UY : UniSquareData K F' L' M' (2 * budget UX) mG) (hh : 0 < h) (hdiv : pairH0 UX UY ∣ h)
    (eX : Fin UX.size) (hs : 0 < s) :
    ∃ R : YAlgebra K mF mG h, SquareFit R.E UX.tuple s h ∧
      SquareFit K UY.tuple (2 * budget UX) h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hX : UX.size ∣ m + 1 := (Dvd.intro _ rfl).trans hdiv
  have hY : UY.size ∣ m + 1 := (Dvd.intro_left _ rfl).trans hdiv
  have hb : 0 < 2 * budget UX :=
    Nat.mul_pos two_pos (Nat.mul_pos (probe_size_pos (Fin.pos eX)) hs)
  exact ⟨realYAlgebra K mF mG m, squareFit_realY UX hs mF mG m hX,
    squareFit_field UY hb hh hY⟩

/-- **Proposition 8.35** (`prop:two-list-update`) at the tuples of Construction 7.36. Let
`T_X = UX.tuple`, `T_Y = UY.tuple` be the tuples of Construction 7.36 with inputs `K, s, m_F + 1`
and `K, 2ps, m_G + 1`, `S_X = probeX UX eX`, `S_Y = probeY UY eY`, `b = budget UX = ps`, let `h`
be a positive multiple of `h_0 = h_X h_Y` (8.27), `1 ≤ t ≤ s` and `k > 3b`. Suppose
`A_α(S_X, S_Y)` is invertible and `T` is a table with `k` coefficients of `A_α(S_X, S_Y)⁻¹_{r,c}`
(so this block is nonzero with minimum entry order `d = T.ord`, and `T` holds (8.36)). For the
exponents of `𝖸` (first part) or of `𝖷` (second part), with `α'_i = α_i + ε_i - ε_0`:
`A_{α'}(S_X, S_Y)` is invertible, the coefficient systems formed from `T` are consistent, and
every solution gives a table with `k - 3b` coefficients of `A_{α'}(S_X, S_Y)⁻¹_{r,c}` (so this
block is nonzero), whose minimum entry order `d'` satisfies `|d' - d - ε_0| ≤ b`. -/
theorem two_list_update_uni (UX : UniSquareData K F L M s mF)
    (UY : UniSquareData K F' L' M' (2 * budget UX) mG) (hh : 0 < h) (hdiv : pairH0 UX UY ∣ h)
    (eX : Fin UX.size) (eY : Fin UY.size) (ht : 1 ≤ t) (hts : t ≤ s)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α : Fin mF ⊕ Fin mG → ℤ)
    (r c : Fin t) {k : ℕ} (hk : 3 * budget UX < k)
    {T : PTable K (Fin (probeSize mF UX.size) × Fin (probeSize mG UY.size))}
    (hU : IsUnit (pairPencil C α (probeX UX eX) (probeY UY eY)))
    (hT : IsTable k T (pqBlock (Ring.inverse (pairPencil C α (probeX UX eX) (probeY UY eY))) r c)) :
    (∀ ε : Option (Fin mG) → Bool,
      IsUnit (pairPencil C (yExp α ε) (probeX UX eX) (probeY UY eY)) ∧
      (∃ sol, YSolves (probeY UY eY) eY (budget UX) ε T sol) ∧
      ∀ sol, YSolves (probeY UY eY) eY (budget UX) ε T sol →
        IsTable (k - 3 * budget UX) (yStepWith (budget UX) eY ε T sol)
          (pqBlock (Ring.inverse (pairPencil C (yExp α ε) (probeX UX eX) (probeY UY eY))) r c) ∧
        |(yStepWith (budget UX) eY ε T sol).ord - T.ord - (ε none).toNat| ≤ budget UX) ∧
    ∀ ε : Option (Fin mF) → Bool,
      IsUnit (pairPencil C (xExp α ε) (probeX UX eX) (probeY UY eY)) ∧
      (∃ sol, XSolves (probeX UX eX) eX (budget UX) ε T sol) ∧
      ∀ sol, XSolves (probeX UX eX) eX (budget UX) ε T sol →
        IsTable (k - 3 * budget UX) (xStepWith (budget UX) eX ε T sol)
          (pqBlock (Ring.inverse (pairPencil C (xExp α ε) (probeX UX eX) (probeY UY eY))) r c) ∧
        |(xStepWith (budget UX) eX ε T sol).ord - T.ord - (ε none).toNat| ≤ budget UX := by
  obtain ⟨R, hFX, hFY⟩ := pair_fits_uni UX UY hh hdiv eX (ht.trans hts)
  exact two_list_update R hh eX eY hFX hFY ht hts C α r c hk hU hT

private theorem t_le_tp {n : ℕ} (e : Fin n) (ht : 1 ≤ t) (hts : t ≤ s) :
    1 ≤ t * probeSize mF n ∧ t * probeSize mF n ≤ probeSize mF n * s ∧
      t ≤ probeSize mF n * s := by
  have hp : 1 ≤ probeSize mF n := probe_size_pos (Fin.pos e)
  have htp : t * probeSize mF n ≤ probeSize mF n * s := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hts
  exact ⟨Nat.mul_le_mul ht hp, htp, le_trans (by simpa using Nat.mul_le_mul_left t hp) htp⟩

/-- **Proposition 8.35 for the exponents of `𝖸`** at the tuples of Construction 7.36, in the
form `YUpdates` used in the proof of Theorem 6.12, with `b = budget UX`, for every positive
multiple `h` of `h_0` and `1 ≤ t ≤ s`. -/
theorem yUpdates_uni (UX : UniSquareData K F L M s mF)
    (UY : UniSquareData K F' L' M' (2 * budget UX) mG) (hh : 0 < h) (hdiv : pairH0 UX UY ∣ h)
    (eX : Fin UX.size) (eY : Fin UY.size) (ht : 1 ≤ t) (hts : t ≤ s)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) :
    YUpdates C (probeX UX eX) (probeY UY eY) eY (budget UX) := by
  obtain ⟨-, -, hFY⟩ := pair_fits_uni UX UY hh hdiv eX (ht.trans hts)
  obtain ⟨h1, h2, -⟩ := t_le_tp (mF := mF) eX ht hts
  exact yUpdates_of eY hFY hh h1 (h2.trans (by unfold budget; omega)) C (probeX UX eX) h2

/-- **Proposition 8.35 for the exponents of `𝖷`** at the tuples of Construction 7.36, in the
form `XUpdates` used in the proof of Theorem 6.12, with `b = budget UX`, for every positive
multiple `h` of `h_0` and `1 ≤ t ≤ s`. -/
theorem xUpdates_uni (UX : UniSquareData K F L M s mF)
    (UY : UniSquareData K F' L' M' (2 * budget UX) mG) (hh : 0 < h) (hdiv : pairH0 UX UY ∣ h)
    (eX : Fin UX.size) (eY : Fin UY.size) (ht : 1 ≤ t) (hts : t ≤ s)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) :
    XUpdates C (probeX UX eX) (probeY UY eY) eX (budget UX) := by
  obtain ⟨R, hFX, hFY⟩ := pair_fits_uni UX UY hh hdiv eX (ht.trans hts)
  exact xUpdates_of R hh eX eY hFX hFY ht hts C (t_le_tp (mF := mF) eX ht hts).2.2

end

end Counting.ProbePair
