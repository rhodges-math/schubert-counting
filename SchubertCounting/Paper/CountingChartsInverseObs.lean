module

public import SchubertCounting.Paper.CountingChartsInverseCommute

/-!
# Observations of the shorter flag (recovery of the chart parameters)

Converses of the observation steps in the recovery of the chart parameters, used to show that the
chart is onto the flags with invertible prefix squares and observations:

* if the square of `[A | U]` on the rows `R, ρ` is invertible, `A` vanishes in row `ρ` and the
  block `U ρ` is invertible, the square of `A` on `R` is invertible (`isUnit_of_snocCol_square`);
* an invertible prefix square of the product after an insertion, read with the data `liftObs`,
  comes from an invertible prefix square before it (`isUnit_prefixSquare_of_liftObs`);
* on a lower representative `X P_y`, an observation at a record of row `ρ` is the entry of `X`
  (`observation_lower`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- **Removing an adjoined row.** If the square of `[A | U]` on the rows `R, ρ` is invertible,
`A` vanishes in row `ρ` and `U ρ` is invertible, then the square of `A` on `R` is invertible. -/
theorem isUnit_of_snocCol_square {l : ℕ} (A : Matrix (Fin n) (Fin l) Q) (U : Fin n → Q)
    (R : Fin l → Fin n) (ρ : Fin n) (hA : ∀ t, A ρ t = 0) (hU : IsUnit (U ρ))
    (h : IsUnit ((snocCol A U).submatrix (snocRow R ρ) id)) : IsUnit (A.submatrix R id) := by
  set S := (snocCol A U).submatrix (snocRow R ρ) id
  obtain ⟨u, hu⟩ := h
  set W : Matrix (Fin (l + 1)) (Fin (l + 1)) Q := ↑u⁻¹
  have hWS : W * S = 1 := by rw [← hu]; exact u.inv_mul
  have hSW : S * W = 1 := by rw [← hu]; exact u.mul_inv
  have hSc : ∀ a b : Fin l, S a.castSucc b.castSucc = A (R a) b := fun a b => by simp [S]
  have hSl : ∀ b : Fin l, S (Fin.last l) b.castSucc = 0 := fun b => by
    simp only [S, Matrix.submatrix_apply, id, snocRow_last, snocCol_castSucc]; exact hA b
  have hScl : ∀ a : Fin l, S a.castSucc (Fin.last l) = U (R a) := fun a => by simp [S]
  have hSll : S (Fin.last l) (Fin.last l) = U ρ := by simp [S]
  set W₁ : Matrix (Fin l) (Fin l) Q := Matrix.of fun a b => W a.castSucc b.castSucc
  have hlast : ∀ b : Fin l, W (Fin.last l) b.castSucc = 0 := by
    intro b
    have := congrFun (congrFun hSW (Fin.last l)) b.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_ne
      (Fin.castSucc_lt_last b).ne'] at this
    simp only [hSl, zero_mul, Finset.sum_const_zero, zero_add, hSll] at this
    exact hU.mul_right_eq_zero.1 this
  refine ⟨⟨A.submatrix R id, W₁, ?_, ?_⟩, rfl⟩
  · ext a b
    have := congrFun (congrFun hSW a.castSucc) b.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hScl, hlast, mul_zero, add_zero] at this
    simpa [Matrix.mul_apply, W₁, Matrix.of_apply, hSc, Matrix.one_apply,
      Fin.castSucc_inj] using this
  · ext a b
    have := congrFun (congrFun hWS a.castSucc) b.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hSl, mul_zero, add_zero] at this
    simpa [Matrix.mul_apply, W₁, Matrix.of_apply, hSc, Matrix.one_apply,
      Fin.castSucc_inj] using this

/-- The prefix after an insertion, when the prefix length reaches into its block: the old prefix
with one more column `U`, invertible in the new row, times an invertible square. -/
theorem exists_prefixCols_lift (G : Matrix (Fin n) (Fin n) Q) (m : ℕ) (hm : m + 1 < n)
    (hG : FixesOutside m G) (c : ℕ) (hc : c ≤ m + 1) (cs : List Bool) (hlen : cs.length = c)
    (q : ℕ → Q) (hq : ∀ j, IsUnit (q j)) (l : ℕ) (hl : l ≤ n) (hOl : l ≤ m + 1)
    (hil : m + 1 - c < l) (hln : l + 1 ≤ n) :
    ∃ (U : Fin n → Q) (T : Matrix (Fin (l + 1)) (Fin (l + 1)) Q), IsUnit T ∧
      (∀ t, prefixCols G l hl ⟨m + 1, hm⟩ t = 0) ∧ IsUnit (U ⟨m + 1, hm⟩) ∧
      prefixCols (G * factorProd (descBlock ⟨m + 1, hm⟩ c hc) cs q) (l + 1) hln =
        snocCol (prefixCols G l hl) U * T := by
  set d := m + 1 - l with hd_def
  have hd : d ≤ c := by omega
  have hsplit := descBlock_append (⟨m + 1, hm⟩ : Fin n) c d hc hd
  have htl : (cs.take d).length = (descBlock (⟨m + 1, hm⟩ : Fin n) d (hd.trans hc)).length := by
    simp [length_descBlock, hlen]; omega
  have hpos : (⟨(⟨m + 1, hm⟩ : Fin n).val - d, by simp; omega⟩ : Fin n) = ⟨l, by omega⟩ :=
    Fin.ext (by simp [d]; omega)
  rw [hsplit, ← List.take_append_drop d cs, factorProd_append _ _ _ _ htl, ← Matrix.mul_assoc]
  set Hi := factorProd (descBlock (⟨m + 1, hm⟩ : Fin n) d (hd.trans hc)) (cs.take d) q
  set Lo := factorProd (descBlock (⟨(⟨m + 1, hm⟩ : Fin n).val - d, by simp; omega⟩ : Fin n)
    (c - d) (by simp; omega)) (cs.drop d) fun j => q (j + (cs.take d).count false)
  have hwLo : ∀ i ∈ descBlock (⟨(⟨m + 1, hm⟩ : Fin n).val - d, by simp; omega⟩ : Fin n)
      (c - d) (by simp; omega), i.val < l := fun i hi => by
    have := mem_descBlock hi; simp at this; omega
  have hLo : FixesOutside l Lo := fixesOutside_factorProd _ _ _ hwLo _
  have hHi : FixesBelow l Hi := fixesBelow_factorProd _ _ _
    (fun i hi => by have := (mem_descBlock hi).1; simp at this; omega) _
  set U : Fin n → Q := fun r => (G * Hi) r ⟨l, by omega⟩
  refine ⟨U, topBlock l hln Lo, isUnit_topBlock_factorProd hln _ (cs.drop d) hwLo _,
    fun t => ?_, ?_, ?_⟩
  · simp only [prefixCols, Matrix.submatrix_apply, id]
    rw [hG _ _ (Or.inl (by simp)), Matrix.one_apply_ne (Fin.ne_of_val_ne (by simp; omega))]
  · simp only [U]
    rw [mul_apply_of_fixesOutside hG _ _ _ (by simp)]
    have := factorProd_descBlock_corner d (⟨m + 1, hm⟩ : Fin n) (hd.trans hc) (cs.take d)
      (by simp [hlen]; omega) q
    rw [hpos] at this
    have h2 : Hi ⟨m + 1, hm⟩ ⟨l, by omega⟩ = prodOmit (cs.take d) q := this
    rw [h2]
    exact isUnit_prodOmit _ hq
  · rw [prefixCols_mul_fixesOutside hln _ hLo]
    congr 1
    ext r t
    induction t using Fin.lastCases with
    | last => simp only [prefixCols, Matrix.submatrix_apply, id, snocCol_last, U]; rfl
    | cast t =>
      simp only [prefixCols, Matrix.submatrix_apply, id, snocCol_castSucc]
      refine mul_apply_of_col (fun k => hHi _ _ (Or.inr ?_)) r
      simp

/-- **An invertible square after an insertion comes from one before it.** Let `G` be the
identity beyond `m` and `L` the factors of the insertion block of `m + 1` with invertible
parameters. If the prefix square of `G L` with the data `liftObs O` is invertible, `O.l ≤ m + 1`,
then the prefix square of `G` with the data `O` is invertible. -/
theorem isUnit_prefixSquare_of_liftObs (G : Matrix (Fin n) (Fin n) Q) (m : ℕ) (hm : m + 1 < n)
    (hG : FixesOutside m G) (c : ℕ) (hc : c ≤ m + 1) (cs : List Bool) (hlen : cs.length = c)
    (q : ℕ → Q) (hq : ∀ j, IsUnit (q j)) (O : ObsData n) (hOl : O.l ≤ m + 1)
    (hsq : IsUnit (prefixSquare (G * factorProd (descBlock ⟨m + 1, hm⟩ c hc) cs q)
        (liftObs ⟨m + 1, hm⟩ (m + 1 - c) O).l (liftObs ⟨m + 1, hm⟩ (m + 1 - c) O).hl
        (liftObs ⟨m + 1, hm⟩ (m + 1 - c) O).R)) :
    IsUnit (prefixSquare G O.l O.hl O.R) := by
  obtain ⟨l, hl, R, ρ, col⟩ := O
  simp only at hOl ⊢
  by_cases h : m + 1 - c < l ∧ l + 1 ≤ n
  · rw [liftObs_of_lt _ _ _ h] at hsq
    simp only at hsq
    obtain ⟨U, T, hT, hA, hU, hpre⟩ :=
      exists_prefixCols_lift G m hm hG c hc cs hlen q hq l hl hOl h.1 h.2
    change IsUnit ((prefixCols (G * factorProd (descBlock ⟨m + 1, hm⟩ c hc) cs q) (l + 1)
      h.2).submatrix (snocRow R ⟨m + 1, hm⟩) id) at hsq
    rw [hpre] at hsq
    obtain ⟨t, rfl⟩ := hT
    set S' := (snocCol (prefixCols G l hl) U).submatrix (snocRow R ⟨m + 1, hm⟩) id
    have hsm : (snocCol (prefixCols G l hl) U *
        (t : Matrix (Fin (l + 1)) (Fin (l + 1)) Q)).submatrix (snocRow R ⟨m + 1, hm⟩) id =
        S' * (t : Matrix (Fin (l + 1)) (Fin (l + 1)) Q) := by
      ext a b
      simp [S', Matrix.mul_apply]
    rw [hsm] at hsq
    have hS' : S' = S' * (t : Matrix (Fin (l + 1)) (Fin (l + 1)) Q) *
        ((t⁻¹ : (Matrix (Fin (l + 1)) (Fin (l + 1)) Q)ˣ) :
          Matrix (Fin (l + 1)) (Fin (l + 1)) Q) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    have hfin : IsUnit S' := by rw [hS']; exact hsq.mul t⁻¹.isUnit
    exact isUnit_of_snocCol_square _ U R _ hA hU hfin
  · rw [liftObs_of_not_lt _ _ _ h] at hsq
    have hil : l ≤ m + 1 - c := by
      by_contra h'
      exact h ⟨by omega, by omega⟩
    have hpre : prefixCols (G * factorProd (descBlock ⟨m + 1, hm⟩ c hc) cs q) l hl =
        prefixCols G l hl := by
      ext r t
      simp only [prefixCols, Matrix.submatrix_apply, id]
      refine mul_apply_of_col (fun k => fixesBelow_factorProd (m + 1 - c) _ _
        (fun i hi => (mem_descBlock hi).1) q _ _ (Or.inr ?_)) r
      simp; omega
    change IsUnit ((prefixCols (G * factorProd (descBlock ⟨m + 1, hm⟩ c hc) cs q) l
      hl).submatrix R id) at hsq
    rw [hpre] at hsq
    exact hsq

end Counting
