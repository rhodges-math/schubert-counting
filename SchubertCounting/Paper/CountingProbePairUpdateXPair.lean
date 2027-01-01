module

public import SchubertCounting.Paper.CountingProbePairUpdateXOrd
public import SchubertCounting.Paper.CountingProbePairUpdateXCore
public import SchubertCounting.Paper.CountingProbePairUpdateYPair

/-! # Proposition 8.35 for the exponents of `𝖷`

With `S_Y` fixed, `B = π^d A_α(·, S_Y)` is a pencil of size `qt` in the variables of `𝖷`; the
`(r, c)` block of `A_α(S_X, S_Y)⁻¹` is the array `xArray` of `A_α(·, S_Y)(S_X)⁻¹`
(`pqBlock_pairPencil_x`), and (8.3) gives `B_ε = π^{d+ε_0} A_{α'}(·, S_Y)`
(`bitPencil_fixedY`). The orders and invertibility come from `E` (`x_orders`), the two
witnesses (8.22) at `S_Y` from Lemma 8.31 (`x_witness_col`, `x_witness_row`), and `x_core`
gives the coefficients of (8.37); `isTable_finish` reads off `d'`.

* `two_list_update_x`: Proposition 8.35 for the exponents of `𝖷`.
* `xUpdates_of`: the same in the form `XUpdates` used in the proof of Theorem 6.12.
* `two_list_update`: Proposition 8.35 for both lists with `b = ps`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve CentralMultivar

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {mF mG h nX nY t s : ℕ}

local notation "PX" => (mF + 2) * nX
local notation "QY" => (mG + 2) * nY

omit [DecidableEq K] in
private theorem size_bound (ht : t ≤ s) (hn : 0 < nX) :
    t * nX + t * PX + t ≤ 2 * (probeSize mF nX * s) := by
  have h1 : nX + 1 ≤ PX := by
    have : 2 * nX ≤ (mF + 2) * nX := Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : t * (nX + PX + 1) ≤ t * (2 * PX) := Nat.mul_le_mul_left _ (by omega)
  have h3 : t * (2 * PX) ≤ s * (2 * PX) := Nat.mul_le_mul_right _ ht
  calc t * nX + t * PX + t = t * (nX + PX + 1) := by ring
    _ ≤ s * (2 * PX) := h2.trans h3
    _ = 2 * (probeSize mF nX * s) := by unfold probeSize; ring

omit [DecidableEq K] in
private theorem laurCoeffMat_piScale'' {ι κ : Type*} (j : ℤ) (X : Matrix ι κ (Laur K)) (n : ℤ) :
    laurCoeffMat (piScale j X) n = laurCoeffMat X (n - j) :=
  Matrix.ext fun _ _ => coeffL_piPow_mul j _ n

/-- **Proposition 8.35 for the exponents of `𝖷`.** Let `E ∋ 𝖸` be the division algebra of
Lemma 8.29 (`R`, with `K` finite), let `T_X` satisfy the hypotheses of §7.3 over `E` with size
bound `s ≥ t ≥ 1` and `T_Y` those over `K` with size bound `2ps`, at the generic size `h > 0`,
let `S_X`, `S_Y` be their probe tuples, `b ≥ t` and `k > 3b`. If `A_α(S_X, S_Y)` is invertible
and `T` is a table with `k` coefficients of `A_α(S_X, S_Y)⁻¹_{r,c}` (of minimum entry order
`d = T.ord`; (8.36)), then for the exponents `α'_i = α_i + ε_i - ε_0` of `𝖷`:
`A_{α'}(S_X, S_Y)` is invertible, the coefficient system (8.24) formed from `T` is consistent,
and every solution gives a table with `k - 3b` coefficients of `A_{α'}(S_X, S_Y)⁻¹_{r,c}` (so this
block is nonzero), whose minimum entry order `d'` satisfies `|d' - d - ε_0| ≤ t ≤ b`. -/
theorem two_list_update_x (R : YAlgebra K mF mG h) (hh : 0 < h)
    {TX : Fin mF → Matrix (Fin nX) (Fin nX) K} (eX : Fin nX)
    {TY : Fin mG → Matrix (Fin nY) (Fin nY) K} (eY : Fin nY) (hFX : SquareFit R.E TX s h)
    (hFY : SquareFit K TY (2 * (probeSize mF nX * s)) h) (ht : 1 ≤ t) (hts : t ≤ s)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α : Fin mF ⊕ Fin mG → ℤ)
    (ε : Option (Fin mF) → Bool) (r c : Fin t) {b k : ℕ} (hb : t ≤ b) (hk : 3 * b < k)
    {T : PTable K (Fin PX × Fin QY)}
    (hU : IsUnit (pairPencil C α (probeTuple TX eX) (probeTuple TY eY)))
    (hT : IsTable k T (pqBlock (Ring.inverse (pairPencil C α (probeTuple TX eX)
      (probeTuple TY eY))) r c)) :
    IsUnit (pairPencil C (xExp α ε) (probeTuple TX eX) (probeTuple TY eY)) ∧
      (∃ sol, XSolves (probeTuple TX eX) eX b ε T sol) ∧
      ∀ sol, XSolves (probeTuple TX eX) eX b ε T sol →
        IsTable (k - 3 * b) (xStepWith b eX ε T sol)
          (pqBlock (Ring.inverse (pairPencil C (xExp α ε) (probeTuple TX eX)
            (probeTuple TY eY))) r c) ∧
        |(xStepWith b eX ε T sol).ord - T.ord - (ε none).toNat| ≤ t := by
  set SX := probeTuple TX eX
  set SY := probeTuple TY eY
  set d := T.ord
  set α' := xExp α ε
  have hYa : ∀ j, α' (.inr j) = α (.inr j) := fun _ => rfl
  have hXa : ∀ i, α' (.inl i) + (ε none).toNat = α (.inl i) + (ε (some i)).toNat := fun i => by
    simp only [α', xExp, Sum.elim_inl]
    omega
  obtain ⟨hGM, hU', d', hd', hdd⟩ := x_orders R hh eX eY hFX hFY ht hts C α α' ε hYa hXa r c hU
    hT.2.1
  have hPX := hFX.outputPreservation (ht.trans hts) hh
  have hBitX := hFX.bitBound hh ht hts
  have hn : 0 < nX := Nat.pos_of_ne_zero fun h0 => by subst h0; exact eX.elim0
  have hPY := hFY.outputPreservation (by have := size_bound (mF := mF) hts hn; omega) hh
  have hdt := size_bound (mF := mF) hts hn
  set ρ : Fin QY → Fin (t * QY) := fun u => finProdFinEquiv (r, u)
  set γ : Fin QY → Fin (t * QY) := fun v => finProdFinEquiv (c, v)
  set B := fun l => piScale d (fixedYPencil C α SY l)
  -- invertibility of `B(T_X)`
  have hBT : IsUnit (tensMat B (optLetter TX)) := by
    rw [tensMat_fixedY_piScale, isUnit_submatrix_iff, tensMat_piScale]
    refine (isUnit_piPow_diag d).mul ?_
    have hM := (probe_orders (e := eX) hPX ht hts ((isUnit_genEval_piScale d _).mp hGM)).1
    have hL : IsUnit (evalLetters R.Y (fixedXPencil C α TX)) := by
      rw [evalLetters_fixedX, isUnit_submatrix_iff]
      exact hM
    have hgen := isUnit_genEval_of_letters R.letterSplit hL
    exact (probe_isUnit_iff _ TY eY).mpr
      ((hFY.isUnit_generic_iff hh _ (by have := size_bound (mF := mF) hts hn; omega)).mp hgen)
  -- invertibility of `B_ε(S_X)`
  have hbB : bitPencil ε B = fun l => piScale (d + (ε none).toNat) (fixedYPencil C α' SY l) :=
    bitPencil_fixedY C α α' SY d ε hYa hXa
  have hBε : IsUnit (tensMat (bitPencil ε B) (optLetter SX)) := by
    rw [hbB, tensMat_piScale]
    refine (isUnit_piPow_diag _).mul ?_
    rw [isUnit_fixedY_iff, ← isUnit_submatrix_iff (pairIndex t PX QY)]
    exact hU'
  -- the table and the arrays
  have hX0 : xArray (Ring.inverse (tensMat B (optLetter SX))) ρ γ =
      piScale (-d) (pqBlock (Ring.inverse (pairPencil C α SX SY)) r c) := by
    rw [xArray_piScale, pqBlock_pairPencil_x]
  have hX1 : xArray (Ring.inverse (tensMat (bitPencil ε B) (optLetter SX))) ρ γ =
      piScale (-(d + (ε none).toNat)) (pqBlock (Ring.inverse (pairPencil C α' SX SY)) r c) := by
    rw [hbB, xArray_piScale, pqBlock_pairPencil_x]
  obtain ⟨hint, hcoef⟩ := coeff_of_isTable hT
  have hlen := hT.1
  obtain ⟨hex, hall⟩ := x_core hBT ε hBε ρ γ (by rw [hX0]; exact hint) b
    (x_witness_col R eX eY hPX hBitX ht hts hPY hdt C α α' ε hYa hXa d hGM c b hb)
    (x_witness_row R eX eY hPX hBitX ht hts hPY hdt C α α' ε hYa hXa d hGM r b hb) T
    (fun t' ht' => by rw [hX0]; exact hcoef t' (hlen ▸ ht'))
  refine ⟨hU', hex, fun sol hsol => ?_⟩
  have hfin := isTable_finish (G := xAnswer b eX T sol) (c := d + (ε none).toNat - 2 * b) hd'
    hk (by have := abs_le.mp hdd; omega) (by have := abs_le.mp hdd; omega) fun t' ht' => by
      rw [hall sol hsol t' (hlen ▸ ht'), hX1, piScale_piScale_add, laurCoeffMat_piScale'']
      congr 1
      ring
  have hstep : xStepWith b eX ε T sol =
      finishTable (xAnswer b eX T sol) k b (d + (ε none).toNat - 2 * b) := by
    unfold xStepWith
    rw [hlen]
  rw [hstep, hfin.2]
  exact ⟨hfin.1, hdd⟩

/-- **Proposition 8.35 for the exponents of `𝖷`, in the form used in the proof of Theorem 6.12**
(`XUpdates`), under the hypotheses of `two_list_update_x`. -/
theorem xUpdates_of (R : YAlgebra K mF mG h) (hh : 0 < h)
    {TX : Fin mF → Matrix (Fin nX) (Fin nX) K} (eX : Fin nX)
    {TY : Fin mG → Matrix (Fin nY) (Fin nY) K} (eY : Fin nY) (hFX : SquareFit R.E TX s h)
    (hFY : SquareFit K TY (2 * (probeSize mF nX * s)) h) (ht : 1 ≤ t) (hts : t ≤ s)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) {b : ℕ} (hb : t ≤ b) :
    XUpdates C (probeTuple TX eX) (probeTuple TY eY) eX b :=
  fun α ε r c _ _ hU hk hT =>
    let H := two_list_update_x R hh eX eY hFX hFY ht hts C α ε r c hb hk hU hT
    ⟨H.1, H.2.1, fun sol hsol => (H.2.2 sol hsol).1⟩

/-- **Proposition 8.35** (`prop:two-list-update`). Let `E ∋ 𝖸` be the division algebra of
Lemma 8.29 (`R`, with `K` finite), let `T_X` satisfy the hypotheses of §7.3 over `E` with size
bound `s ≥ t ≥ 1` and `T_Y` those over `K` with size bound `2ps`, at the generic size `h > 0`, and
let `S_X`, `S_Y` be their probe tuples, `b = ps` and `k > 3b`. Suppose `A_α(S_X, S_Y)` is
invertible and `T` is a table with `k` coefficients of `A_α(S_X, S_Y)⁻¹_{r,c}` (so this block is
nonzero with minimum entry order `d = T.ord`, and `T` holds (8.36)). For the exponents of `𝖸`
(first part) or of `𝖷` (second part), with `α'_i = α_i + ε_i - ε_0`: `A_{α'}(S_X, S_Y)` is
invertible, the coefficient systems formed from `T` are consistent, and every solution gives a
table with `k - 3b` coefficients of `A_{α'}(S_X, S_Y)⁻¹_{r,c}` (so this block is nonzero), whose
minimum entry order `d'` satisfies `|d' - d - ε_0| ≤ b`. -/
theorem two_list_update (R : YAlgebra K mF mG h) (hh : 0 < h)
    {TX : Fin mF → Matrix (Fin nX) (Fin nX) K} (eX : Fin nX)
    {TY : Fin mG → Matrix (Fin nY) (Fin nY) K} (eY : Fin nY) (hFX : SquareFit R.E TX s h)
    (hFY : SquareFit K TY (2 * (probeSize mF nX * s)) h) (ht : 1 ≤ t) (hts : t ≤ s)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α : Fin mF ⊕ Fin mG → ℤ)
    (r c : Fin t) {k : ℕ} (hk : 3 * (probeSize mF nX * s) < k) {T : PTable K (Fin PX × Fin QY)}
    (hU : IsUnit (pairPencil C α (probeTuple TX eX) (probeTuple TY eY)))
    (hT : IsTable k T (pqBlock (Ring.inverse (pairPencil C α (probeTuple TX eX)
      (probeTuple TY eY))) r c)) :
    (∀ ε : Option (Fin mG) → Bool,
      IsUnit (pairPencil C (yExp α ε) (probeTuple TX eX) (probeTuple TY eY)) ∧
      (∃ sol, YSolves (probeTuple TY eY) eY (probeSize mF nX * s) ε T sol) ∧
      ∀ sol, YSolves (probeTuple TY eY) eY (probeSize mF nX * s) ε T sol →
        IsTable (k - 3 * (probeSize mF nX * s)) (yStepWith (probeSize mF nX * s) eY ε T sol)
          (pqBlock (Ring.inverse (pairPencil C (yExp α ε) (probeTuple TX eX)
            (probeTuple TY eY))) r c) ∧
        |(yStepWith (probeSize mF nX * s) eY ε T sol).ord - T.ord - (ε none).toNat| ≤
          probeSize mF nX * s) ∧
    ∀ ε : Option (Fin mF) → Bool,
      IsUnit (pairPencil C (xExp α ε) (probeTuple TX eX) (probeTuple TY eY)) ∧
      (∃ sol, XSolves (probeTuple TX eX) eX (probeSize mF nX * s) ε T sol) ∧
      ∀ sol, XSolves (probeTuple TX eX) eX (probeSize mF nX * s) ε T sol →
        IsTable (k - 3 * (probeSize mF nX * s)) (xStepWith (probeSize mF nX * s) eX ε T sol)
          (pqBlock (Ring.inverse (pairPencil C (xExp α ε) (probeTuple TX eX)
            (probeTuple TY eY))) r c) ∧
        |(xStepWith (probeSize mF nX * s) eX ε T sol).ord - T.ord - (ε none).toNat| ≤
          probeSize mF nX * s := by
  have hn : 0 < nX := Nat.pos_of_ne_zero fun h0 => by subst h0; exact eX.elim0
  have hp : 1 ≤ PX := Nat.mul_pos (by omega) hn
  have htp : t * PX ≤ PX * s := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hts
  have htb : t ≤ PX * s := le_trans (by simpa using Nat.mul_le_mul_left t hp) htp
  refine ⟨fun ε => ?_, fun ε => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := two_list_update_y eY hFY hh (Nat.mul_le_mul ht hp)
      (by unfold probeSize; omega) C α (probeTuple TX eX) ε r c htp hk hU hT
    refine ⟨h1, h2, fun sol hsol => ⟨(h3 sol hsol).1, ?_⟩⟩
    exact (h3 sol hsol).2.trans (by exact_mod_cast htp)
  · obtain ⟨h1, h2, h3⟩ := two_list_update_x R hh eX eY hFX hFY ht hts C α ε r c htb hk hU hT
    refine ⟨h1, h2, fun sol hsol => ⟨(h3 sol hsol).1, ?_⟩⟩
    exact (h3 sol hsol).2.trans (by exact_mod_cast htb)

end

end Counting.ProbePair
