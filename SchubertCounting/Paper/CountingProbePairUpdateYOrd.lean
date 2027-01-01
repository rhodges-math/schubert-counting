module

public import SchubertCounting.Paper.CountingProbePairUpdateScale
public import SchubertCounting.Paper.CountingBitStep3BoundLemma

/-! # Orders in the update of the second list (proof of Proposition 8.35)

For a pencil `B` with `B(𝖦)` invertible, the blocks of the array of `B(S)⁻¹` in rows `ρ i` and
columns `γ j` are the outputs for `η_r = e_{ρ i}^T`, `η_c = e_{γ j}` (8.2). By Proposition 7.48
their minimum entry orders are those of the generic outputs, and by Lemma 8.3 the bit change
moves each of these by at most the size `a` and keeps the vanishing ones. Taking the minimum
over the blocks gives `yArray_orders`.

* `withTop_shift`: two elements of `WithTop ℤ` that bound each other up to `a` are both `⊤` or
  both finite within distance `a`.
* `yArray_orders`: the arrays of `B(S)⁻¹` and `B_ε(S)⁻¹` vanish together, and otherwise have
  minimum entry orders within `a` of each other.
* `genEval_piScale`: `(π^j B)(𝖦) = π^j B(𝖦)`.
* `SquareFit.bitBound`: the hypotheses of §7.3 give the conclusion of Lemma 8.3.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve

noncomputable section

variable {K : Type} [Field K] {m n a p q s H : ℕ}

/-- Two elements of `WithTop ℤ` that bound each other up to `a` are both `⊤`, or both finite
and within distance `a`. -/
theorem withTop_shift {x y : WithTop ℤ} {a : ℕ}
    (hxy : ∀ n : ℤ, (n : WithTop ℤ) ≤ x → ((n - a : ℤ) : WithTop ℤ) ≤ y)
    (hyx : ∀ n : ℤ, (n : WithTop ℤ) ≤ y → ((n - a : ℤ) : WithTop ℤ) ≤ x) :
    (x = ⊤ ↔ y = ⊤) ∧ (x ≠ ⊤ → ∃ u v : ℤ, x = u ∧ y = v ∧ |v - u| ≤ a) := by
  induction x using WithTop.recTopCoe with
  | top =>
    induction y using WithTop.recTopCoe with
    | top => exact ⟨Iff.rfl, fun h => absurd rfl h⟩
    | coe v =>
      have h1 := hxy (v + a + 1) le_top
      rw [WithTop.coe_le_coe] at h1
      omega
  | coe u =>
    induction y using WithTop.recTopCoe with
    | top =>
      have h1 := hyx (u + a + 1) le_top
      rw [WithTop.coe_le_coe] at h1
      omega
    | coe v =>
      have h1 := hxy u le_rfl
      have h2 := hyx v le_rfl
      rw [WithTop.coe_le_coe] at h1 h2
      refine ⟨⟨fun h => absurd h WithTop.coe_ne_top, fun h => absurd h WithTop.coe_ne_top⟩,
        fun _ => ⟨u, v, rfl, rfl, abs_le.mpr ⟨by omega, by omega⟩⟩⟩

private theorem le_minOrd_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι κ (Laur K)}
    {n : WithTop ℤ} : n ≤ minOrd M ↔ ∀ x y, n ≤ ordL (M x y) := by
  unfold minOrd
  rw [Finset.le_inf_iff]
  exact ⟨fun h x y => h (x, y) (Finset.mem_univ _), fun h xy _ => h xy.1 xy.2⟩

private theorem le_minOrd_yArray {M : Matrix (Fin a × Fin q) (Fin a × Fin q) (Laur K)}
    {ρ γ : Fin p → Fin a} {n : WithTop ℤ} :
    n ≤ minOrd (yArray M ρ γ) ↔
      ∀ i j, n ≤ minOrd (Matrix.of fun u v => yArray M ρ γ (i, u) (j, v)) := by
  simp only [le_minOrd_iff, Matrix.of_apply]
  exact ⟨fun h i j u v => h (i, u) (j, v), fun h x y => h x.1 y.1 x.2 y.2⟩

private theorem genOut_shift (hBit : BitBound K m H a)
    {B : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K)} (hA : IsUnit (genEval B H))
    (ε : Option (Fin m) → Bool) (ηr ηc : Fin a → Laur K) (n : ℤ) :
    ((n : WithTop ℤ) ≤ minOrd (genOut B H ηr ηc) →
      ((n - a : ℤ) : WithTop ℤ) ≤ minOrd (genOut (bitPencil ε B) H ηr ηc)) ∧
    ((n : WithTop ℤ) ≤ minOrd (genOut (bitPencil ε B) H ηr ηc) →
      ((n - a : ℤ) : WithTop ℤ) ≤ minOrd (genOut B H ηr ηc)) := by
  obtain ⟨-, hb⟩ := hBit B ε hA
  obtain ⟨hz, hd⟩ := hb ηr ηc
  by_cases h0 : genOut B H ηr ηc = 0
  · have h0' := hz.mpr h0
    rw [h0, h0', minOrd_eq_top.mpr rfl]
    exact ⟨fun _ => le_top, fun _ => le_top⟩
  · obtain ⟨d, d', hd1, hd2, hdd⟩ := hd h0
    rw [hd1, hd2, WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_le_coe,
      WithTop.coe_le_coe]
    have := abs_le.mp hdd
    omega

variable {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}

/-- **The orders of the arrays before and after the bit change** (Proposition 7.48 and
Lemma 8.3 for each block). If `B(𝖦)` is invertible, the arrays of `B(S)⁻¹` and `B_ε(S)⁻¹` in
rows `ρ i`, columns `γ j` vanish together, and otherwise their minimum entry orders differ by at
most `a`. -/
theorem yArray_orders (hP : OutputPreservation K T s H) (hBit : BitBound K m H a)
    (ha : 1 ≤ a) (has : a ≤ s) {B : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K)}
    (hA : IsUnit (genEval B H)) (ε : Option (Fin m) → Bool) (ρ γ : Fin p → Fin a) :
    (yArray (Ring.inverse (tensMat B (optLetter (probeTuple T e)))) ρ γ = 0 ↔
      yArray (Ring.inverse (tensMat (bitPencil ε B) (optLetter (probeTuple T e)))) ρ γ = 0) ∧
    (yArray (Ring.inverse (tensMat B (optLetter (probeTuple T e)))) ρ γ ≠ 0 →
      ∃ u v : ℤ, minOrd (yArray (Ring.inverse (tensMat B (optLetter (probeTuple T e)))) ρ γ) = u ∧
        minOrd (yArray (Ring.inverse (tensMat (bitPencil ε B) (optLetter (probeTuple T e))))
          ρ γ) = v ∧ |v - u| ≤ a) := by
  have hA' := (hBit B ε hA).1
  obtain ⟨-, -, hO⟩ := probe_orders (e := e) hP ha has hA
  obtain ⟨-, -, hO'⟩ := probe_orders (e := e) hP ha has hA'
  have hblk (B' : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K)) (i j : Fin p) :
      Matrix.of (fun u v => yArray (Ring.inverse (tensMat B' (optLetter (probeTuple T e)))) ρ γ
        (i, u) (j, v)) = tupOut B' (probeTuple T e) (Pi.single (ρ i) 1) (Pi.single (γ j) 1) :=
    (tupOut_single_yArray _ ρ γ i j).symm
  obtain ⟨h1, h2⟩ := withTop_shift (a := a)
    (x := minOrd (yArray (Ring.inverse (tensMat B (optLetter (probeTuple T e)))) ρ γ))
    (y := minOrd (yArray (Ring.inverse (tensMat (bitPencil ε B) (optLetter (probeTuple T e))))
      ρ γ))
    (fun n hn => le_minOrd_yArray.mpr fun i j => by
      have := le_minOrd_yArray.mp hn i j
      rw [hblk, ← (hO _ _).2.1] at this
      rw [hblk, ← (hO' _ _).2.1]
      exact (genOut_shift hBit hA ε _ _ n).1 this)
    (fun n hn => le_minOrd_yArray.mpr fun i j => by
      have := le_minOrd_yArray.mp hn i j
      rw [hblk, ← (hO' _ _).2.1] at this
      rw [hblk, ← (hO _ _).2.1]
      exact (genOut_shift hBit hA ε _ _ n).2 this)
  rw [minOrd_eq_top, minOrd_eq_top] at h1
  refine ⟨h1, fun hne => h2 fun h => hne (minOrd_eq_top.mp h)⟩

/-- **`(π^j B)(𝖦) = π^j B(𝖦)`.** -/
theorem genEval_piScale {D : Type} [DivisionRing D] (j : ℤ)
    (B : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) :
    genEval (fun l => piScale j (B l)) H = diagonal (fun _ => piPow j) * genEval B H := by
  refine Matrix.ext fun x y => ?_
  simp only [diagonal_mul, genEval, letterTensorLaur, divisionPencilTensor, piScale,
    Matrix.of_apply, map_mul, mapL_piPow, Finset.mul_sum, mul_assoc]

/-- `(π^j B)(𝖦)` is invertible iff `B(𝖦)` is. -/
theorem isUnit_genEval_piScale {D : Type} [DivisionRing D] (j : ℤ)
    (B : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) :
    IsUnit (genEval (fun l => piScale j (B l)) H) ↔ IsUnit (genEval B H) := by
  rw [genEval_piScale]
  refine ⟨fun h => ?_, fun h => (isUnit_piPow_diag j).mul h⟩
  have h2 := (isUnit_piPow_diag (-j)).mul h
  rw [← Matrix.mul_assoc, diagonal_mul_diagonal] at h2
  simpa only [piPow_mul, neg_add_cancel, piPow_zero, diagonal_one, Matrix.one_mul] using h2

/-- **Lemma 8.3 from the hypotheses of §7.3**: `T` satisfies the conclusion of Lemma 8.3 for
pencils of size `1 ≤ a ≤ s` over `𝔅(π)` at the generic size `H > 0`. -/
theorem SquareFit.bitBound {D : Type} [DivisionRing D] [Algebra K D]
    (hF : SquareFit D T s H) (hH : 0 < H) (ha : 1 ≤ a) (has : a ≤ s) : BitBound D m H a := by
  obtain ⟨D₀, _, e₀, hc, hT⟩ := hF
  exact bitBound_at hc hT (ha.trans has) hH ha has

end

end Counting.ProbePair
