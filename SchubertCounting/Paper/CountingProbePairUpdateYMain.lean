module

public import SchubertCounting.Paper.CountingProbePairUpdateYOrd

/-! # Proposition 8.35 for the second list, for any pencil

Let `A` be a pencil of size `1 ≤ a ≤ s` over `K(π)` with `A(𝖦)` invertible, let `T` satisfy the
conclusions of Propositions 7.48 and Lemma 8.3, and let `S = S_T` be its probe tuple. If `T_b`
is a table with `k > 3b` coefficients (`b ≥ a`) of the array of `A(S)⁻¹` in rows `ρ i` and
columns `γ j`, of minimum entry order `d`, and the bit change of `π^d A` is `π^{d+ε_0} A'`, then
`A'(𝖦)` is invertible, the coefficient systems of `yStepWith` are consistent, and every family
of solutions gives a table with `k - 3b` coefficients of the array of `A'(S)⁻¹`, whose minimum
entry order `d'` satisfies `|d' - d - ε_0| ≤ a`.

In Proposition 8.35, `A = A_α(S_X, ·)` of size `pt`, `A' = A_{α'}(S_X, ·)`, and the array is the
block `A_α(S_X, S_Y)⁻¹_{r,c}`. The proof applies Proposition 8.23 to `B = π^d A`: by (8.36) the
array of `B(S)⁻¹` is integral with the stored coefficients (`coeff_of_isTable`), `y_core`
gives the coefficients of (8.37), and `isTable_finish` reads off `d'` (`b ≤ e ≤ 3b < k`).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {m n a p s H : ℕ}
  {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}

omit [DecidableEq K] in
private theorem laurCoeffMat_piScale' {ι κ : Type*} (j : ℤ) (X : Matrix ι κ (Laur K)) (t : ℤ) :
    laurCoeffMat (piScale j X) t = laurCoeffMat X (t - j) :=
  Matrix.ext fun _ _ => coeffL_piPow_mul j _ t

/-- **Proposition 8.35 for the exponents of `𝖸`, for any pencil.** See the module
documentation. -/
theorem y_update (hP : OutputPreservation K T s H) (hBit : BitBound K m H a) (ha : 1 ≤ a)
    (has : a ≤ s) {A A' : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K)}
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) (ρ γ : Fin p → Fin a) {b k : ℕ}
    (hb : a ≤ b) (hk : 3 * b < k) {Tb : PTable K (Fin p × Fin ((m + 2) * n))}
    (hT : IsTable k Tb (yArray (Ring.inverse (tensMat A (optLetter (probeTuple T e)))) ρ γ))
    (hA' : bitPencil ε (fun l => piScale Tb.ord (A l)) =
      fun l => piScale (Tb.ord + (ε none).toNat) (A' l)) :
    IsUnit (genEval A' H) ∧ (∃ sol, YSolves (probeTuple T e) e b ε Tb sol) ∧
      ∀ sol, YSolves (probeTuple T e) e b ε Tb sol →
        IsTable (k - 3 * b) (yStepWith b e ε Tb sol)
          (yArray (Ring.inverse (tensMat A' (optLetter (probeTuple T e)))) ρ γ) ∧
        |(yStepWith b e ε Tb sol).ord - Tb.ord - (ε none).toNat| ≤ a := by
  set S := probeTuple T e
  set d := Tb.ord
  set M := yArray (Ring.inverse (tensMat A (optLetter S))) ρ γ
  set M' := yArray (Ring.inverse (tensMat A' (optLetter S))) ρ γ
  have hB : IsUnit (genEval (fun l => piScale d (A l)) H) := (isUnit_genEval_piScale d A).mpr hA
  have hBε := (hBit _ ε hB).1
  rw [hA'] at hBε
  have hA'u : IsUnit (genEval A' H) := (isUnit_genEval_piScale _ A').mp hBε
  obtain ⟨hint, hcoef⟩ := coeff_of_isTable hT
  have hMB : yArray (Ring.inverse (tensMat (fun l => piScale d (A l)) (optLetter S))) ρ γ =
      piScale (-d) M := yArray_piScale A S d ρ γ
  have hMB' : yArray (Ring.inverse (tensMat (bitPencil ε (fun l => piScale d (A l)))
      (optLetter S))) ρ γ = piScale (-(d + (ε none).toNat)) M' := by
    rw [hA']
    exact yArray_piScale A' S _ ρ γ
  have hlen := hT.1
  obtain ⟨hex, hall⟩ := y_core hP hBit ha has hB ε ρ γ (by rw [hMB]; exact hint) b hb Tb
    (fun t ht => by rw [hMB]; exact hcoef t (hlen ▸ ht))
  -- orders
  have hMne : M ≠ 0 := fun h => by
    have h2 := hT.2.1
    rw [h, minOrd_eq_top.mpr rfl] at h2
    exact WithTop.top_ne_coe h2
  obtain ⟨-, hord⟩ := yArray_orders (e := e) hP hBit ha has hB ε ρ γ
  obtain ⟨u, v, hu, hv, huv⟩ := hord (by
    rw [hMB]
    intro h
    refine hMne (Matrix.ext fun x y => ?_)
    have := congrFun (congrFun h x) y
    simp only [piScale, Matrix.of_apply, Matrix.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (piPow_ne_zero' _))
  rw [hMB, minOrd_piScale, hT.2.1, ← WithTop.coe_add, WithTop.coe_inj] at hu
  rw [hMB', minOrd_piScale] at hv
  obtain ⟨d', hd'⟩ : ∃ d' : ℤ, minOrd M' = d' := by
    have hne : minOrd M' ≠ ⊤ := fun h => by
      rw [h, WithTop.top_add] at hv
      exact WithTop.top_ne_coe hv
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hne
    exact ⟨z, hz.symm⟩
  rw [hd', ← WithTop.coe_add, WithTop.coe_inj] at hv
  refine ⟨hA'u, hex, fun sol hsol => ?_⟩
  have hfin := isTable_finish (G := yAnswer b e Tb sol) (c := d + (ε none).toNat - 2 * b) hd'
    hk (by have := abs_le.mp huv; omega) (by have := abs_le.mp huv; omega) fun t ht => by
      rw [hall sol hsol t (hlen ▸ ht), hMB', piScale_piScale_add, laurCoeffMat_piScale']
      congr 1
      ring
  have hstep : yStepWith b e ε Tb sol =
      finishTable (yAnswer b e Tb sol) k b (d + (ε none).toNat - 2 * b) := by
    unfold yStepWith
    rw [hlen]
  rw [hstep, hfin.2]
  refine ⟨hfin.1, ?_⟩
  have := abs_le.mp huv
  exact abs_le.mpr ⟨by omega, by omega⟩

end

end Counting.ProbePair
