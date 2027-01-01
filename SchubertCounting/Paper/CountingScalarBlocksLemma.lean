module

public import SchubertCounting.Paper.CountingScalarBlocks

/-!
# Lemma 8.29 and the independence of the multiple of `H₀` (Theorem 6.12)

For a positive multiple `h` of `H₀` with `A(Z)` invertible, the normalized determinant order
`h⁻² ord_π det A(π^a Z)` is an integer, and every nonzero block of `A(π^a Z)⁻¹` has an invertible
initial matrix, the coefficient of `π^d` for its minimum entry order `d`. Since the procedure of
Theorem 6.12 does not depend on `h`, replacing `H₀` by a positive multiple changes neither the
invertibility of `A(Z)` nor the minima.

* `exists_costWords`: integer exponents are given by words.
* `scalarBlocks_initial`: **Lemma 8.29**.
-/

@[expose] public section

namespace Counting.ScalarBlocks

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields FixedJoin

noncomputable section

/-- Two stored answers that fit the word width are equal only for equal orders. -/
theorem rowCode_inj {U : ℕ} {o o' : WithTop ℤ} (ho : ∀ d : ℤ, o = ↑d → Fits U d)
    (ho' : ∀ d : ℤ, o' = ↑d → Fits U d)
    (he : productScalarRowCode U (some o) = productScalarRowCode U (some o')) : o = o' := by
  have hf := (rowCode_flag U o).symm.trans (he ▸ rowCode_flag U o')
  cases o using WithTop.recTopCoe with
  | top =>
    by_contra hne
    exact (hf.mpr (Ne.symm hne)) rfl
  | coe d =>
    cases o' using WithTop.recTopCoe with
    | top => exact absurd rfl (hf.mp WithTop.coe_ne_top)
    | coe d' =>
      have h1 := rowCode_word U (ho d rfl)
      rw [he, rowCode_word U (ho' d' rfl)] at h1
      rw [h1]

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- **Integer exponents are given by words**: for every `a` there are a width `W` and words
`CX`, `CY` from which `a` is read. -/
theorem exists_costWords (z : List Bool) (a : Fin (G z) ⊕ Fin (R z) → ℤ) :
    ∃ (W : ℕ) (CX CY : List Bool), Sum.elim (fun i : Fin (G z) => wordInt (blockOf W CX i.val))
      (fun j : Fin (R z) => wordInt (blockOf W CY j.val)) = a := by
  let M := Finset.univ.sup fun l => (a l).natAbs
  have hfit (l : Fin (G z) ⊕ Fin (R z)) : Fits (M + 2) (a l) := by
    refine fits_of_abs_le_two_pow (E := M) ?_ le_rfl
    have h1 : (a l).natAbs ≤ M := Finset.le_sup (f := fun l => (a l).natAbs) (Finset.mem_univ l)
    have h2 : M ≤ 2 ^ M := (Nat.lt_two_pow_self).le
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  let fX : ℕ → ℤ := fun i => if hi : i < G z then a (.inl ⟨i, hi⟩) else 0
  let fY : ℕ → ℤ := fun j => if hj : j < R z then a (.inr ⟨j, hj⟩) else 0
  refine ⟨M + 2, vecStr (M + 2) fX (G z), vecStr (M + 2) fY (R z), funext fun l => ?_⟩
  rcases l with i | j
  · simp only [Sum.elim_inl]
    rw [blockOf_vecStr i.isLt]
    simp only [fX, i.isLt, dite_true]
    exact wordInt_word (hfit _)
  · simp only [Sum.elim_inr]
    rw [blockOf_vecStr j.isLt]
    simp only [fY, j.isLt, dite_true]
    exact wordInt_word (hfit _)

/-- **Lemma 8.29.** Let `H₀ ∣ h`, `h > 0`, and let `A(Z)` be invertible. For all integer
exponents `a`, the normalized determinant order `h⁻² ord_π det A(π^a Z)` is an integer, and every
block of `A(π^a Z)⁻¹` has an exact profile at its minimum entry order: it is zero with order
`+∞`, or its initial matrix at the order is invertible and its lower coefficients vanish. -/
theorem scalarBlocks_initial (z : List Bool) (hv : B.Valid z) {s h : ℕ}
    (hNPos : 0 < N z) (hsN : s ≤ N z) (hh : 0 < h) (hH : productScalarH0 B hG hR hN z ∣ h)
    (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin s) (Fin s) (B.code.K z))
    (a : Fin (G z) ⊕ Fin (R z) → ℤ) (hZ : IsUnit (scalarOrdinarySquare C 0 h h)) :
    let O := scalarOrdinarySquare C a h h
    let K := TensorGenField (B.code.K z) (Fin (G z)) (Fin (R z)) h h
    (∃ d : ℤ, normalizedDetOrder (h * h) (ordL (detL O)) = ((d : ℚ) : WithTop ℚ)) ∧
    ∀ (A : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h) (Laur K))ˣ),
      A.val = O → ∀ r c : Fin s,
        ExactScalarProfile (invBlock (A⁻¹).val r c) (blockMinOrder (A⁻¹).val r c) := by
  intro O K
  obtain ⟨W, CX, CY, hc⟩ := exists_costWords z a
  have hO : IsUnit O := (isUnit_scalarOrdinarySquare_cost_iff C a).mpr hZ
  refine ⟨?_, fun A hA r c => ?_⟩
  · obtain ⟨-, hdet, -⟩ := productScalarRawS_correct B hG hR hN z hv hNPos hsN hh hH C W CX CY
      0 []
    rw [hc] at hdet
    rw [← detOrder_eq_ordL_detL]
    change normalizedDetOrder (h * h) (detOrder O) = _ at hdet
    rw [hdet]
    cases ht : detOrder (twoGroupCostedPencil C a) using WithTop.recTopCoe with
    | top =>
      rw [ht, WithTop.map_top] at hdet
      have h0 : detOrder O = ⊤ := by
        cases hd : detOrder O using WithTop.recTopCoe with
        | top => rfl
        | coe e =>
          rw [hd] at hdet
          exact absurd hdet (by simp [normalizedDetOrder])
      exact absurd hO (detOrder_eq_top_iff.mp h0)
    | coe d => exact ⟨d, rfl⟩
  · obtain ⟨-, -, hprof⟩ := productScalarRawS_correct B hG hR hN z hv hNPos hsN hh hH C W CX CY
      (Pi.single c 1) [Pi.single r 1]
    rw [hc] at hprof
    have hp := ((hprof A hA).2 (Pi.single r 1)).1
    simp only [comp_single, scalarTensorOutput_single] at hp
    exact hp

end

end Counting.ScalarBlocks
