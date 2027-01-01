module

public import SchubertCounting.Paper.CountingLinearizeDef

/-! # The update equations of `Lin(Σ)` determine the auxiliary unknowns

Fix values `g` of the original unknowns `g_ab`. The equations of the updates of
Construction 6.4 determine the values of the auxiliary unknowns, in the order in which they are
introduced: each update replaces the value in its position `r_tgt` by `r_tgt - xᵢ r_src` or
`r_tgt + r_src yⱼ`.

* `step`, `arr U g t`: one update acting on an array of values, and the array after the first
  `t` updates.
* `run U g`: the values of all unknowns determined by `g`.
* `run_hold`: the value of the symbol in position `p` after `t` updates is `arr U g t p`.
* `UpdEqs`, `eq_run_of_updEqs`: every solution of the update equations is `run U g` for its
  values `g` of the `g_ab`.
-/

@[expose] public section

namespace Counting.Linearize

noncomputable section

variable {n mF mG : ℕ} {𝔄 : Type*} [Ring 𝔄] (x : Fin mF → 𝔄) (y : Fin mG → 𝔄)

/-- One update acting on an array of values: the value at `tgt` becomes
`r_tgt - xᵢ r_src` or `r_tgt + r_src yⱼ`. -/
def step (A : LowerPos n → 𝔄) (u : Upd n mF mG) : LowerPos n → 𝔄 :=
  Function.update A u.tgt (A u.tgt - letterTerm x y u.letter (A u.src))

/-- The array of values after the first `t` updates, starting from the values `g` of the
`g_ab`. -/
def arr (U : List (Upd n mF mG)) (g : LowerPos n → 𝔄) (t : ℕ) : LowerPos n → 𝔄 :=
  (U.take t).foldl (step x y) g

/-- **The values of all unknowns determined by `g`**: `g_ab` itself, and for the `k`th update
the value it writes. -/
def run (U : List (Upd n mF mG)) (g : LowerPos n → 𝔄) : Unk U → 𝔄
  | .inl p => g p
  | .inr k => arr x y U g (k + 1) (U[k.val]'k.2).tgt

/-- The update equations of `Lin(Σ)`, solved for the new unknowns. -/
def UpdEqs (U : List (Upd n mF mG)) (v : Unk U → 𝔄) : Prop :=
  ∀ k : Fin U.length, v (.inr k) = v (hold U k (U[k.val]'k.2).tgt) -
    letterTerm x y (U[k.val]'k.2).letter (v (hold U k (U[k.val]'k.2).src))

variable {x y}

/-- No update has been performed at the start. -/
theorem arr_zero (U : List (Upd n mF mG)) (g : LowerPos n → 𝔄) : arr x y U g 0 = g := by
  simp [arr]

/-- The `t`th update acts on the array after the preceding ones. -/
theorem arr_succ (U : List (Upd n mF mG)) (g : LowerPos n → 𝔄) {t : ℕ} (h : t < U.length) :
    arr x y U g (t + 1) = step x y (arr x y U g t) (U[t]'h) := by
  rw [arr, List.take_succ_eq_append_getElem h, List.foldl_append]
  rfl

/-- After all updates, the array is the result of all of them. -/
theorem arr_length (U : List (Upd n mF mG)) (g : LowerPos n → 𝔄) :
    arr x y U g U.length = U.foldl (step x y) g := by
  rw [arr, List.take_length]

/-- The symbol in position `p` after `t + 1` updates. -/
theorem hold_succ (U : List (Upd n mF mG)) {t : ℕ} (h : t < U.length) (p : LowerPos n) :
    hold U (t + 1) p = if (U[t]'h).tgt = p then .inr ⟨t, h⟩ else hold U t p := by
  rw [hold, dite_eq_left h]

/-- The update `k` writes its own unknown into its position. -/
theorem hold_succ_self (U : List (Upd n mF mG)) (k : Fin U.length) :
    hold U (k + 1) (U[k.val]'k.2).tgt = .inr k := by
  rw [hold_succ U k.2, ite_eq_left rfl]

/-- **The symbol in position `p` after `t` updates has the value `arr U g t p`.** -/
theorem run_hold (U : List (Upd n mF mG)) (g : LowerPos n → 𝔄) {t : ℕ} (ht : t ≤ U.length)
    (p : LowerPos n) : run x y U g (hold U t p) = arr x y U g t p := by
  induction t generalizing p with
  | zero => rw [arr_zero]; rfl
  | succ t ih =>
    have h : t < U.length := ht
    rw [hold_succ U h]
    by_cases hp : (U[t]'h).tgt = p
    · rw [ite_eq_left hp, ← hp]
      rfl
    · rw [ite_eq_right hp, ih h.le, arr_succ U g h, step, Function.update_of_ne (Ne.symm hp)]

/-- The value written by the update `k`. -/
theorem run_upd (U : List (Upd n mF mG)) (g : LowerPos n → 𝔄) (k : Fin U.length) :
    run x y U g (.inr k) = run x y U g (hold U k (U[k.val]'k.2).tgt) -
      letterTerm x y (U[k.val]'k.2).letter (run x y U g (hold U k (U[k.val]'k.2).src)) := by
  rw [run_hold U g k.2.le, run_hold U g k.2.le]
  change arr x y U g (k + 1) _ = _
  rw [arr_succ U g k.2, step, Function.update_self]

/-- **The update equations determine the auxiliary unknowns**: a solution of them is
`run U g` for its values `g` of the original unknowns. -/
theorem eq_run_of_updEqs (U : List (Upd n mF mG)) (v : Unk U → 𝔄) (hv : UpdEqs x y U v) :
    v = run x y U (fun p => v (.inl p)) := by
  have hh : ∀ t, t ≤ U.length → ∀ p, v (hold U t p) = arr x y U (fun p => v (.inl p)) t p := by
    intro t
    induction t with
    | zero => intro _ p; rw [arr_zero]; rfl
    | succ t ih =>
      intro ht p
      have h : t < U.length := ht
      rw [hold_succ U h]
      by_cases hp : (U[t]'h).tgt = p
      · rw [ite_eq_left hp, arr_succ U _ h, step, ← hp, Function.update_self, hv ⟨t, h⟩,
          ih h.le, ih h.le]
      · rw [ite_eq_right hp, ih h.le, arr_succ U _ h, step, Function.update_of_ne (Ne.symm hp)]
  funext u
  rcases u with p | k
  · rfl
  · have hk := hh _ k.2 (U[k.val]'k.2).tgt
    rw [hold_succ_self] at hk
    rw [hk]
    rfl

/-- The value of the symbol in position `p` after all updates. -/
theorem run_hold_length (U : List (Upd n mF mG)) (g : LowerPos n → 𝔄) (p : LowerPos n) :
    run x y U g (hold U U.length p) = U.foldl (step x y) g p := by
  rw [run_hold U g le_rfl, arr_length]

end

end Counting.Linearize
