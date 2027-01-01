module

public import SchubertCounting.Paper.CountingRankRoundCyclic

/-!
# The cyclic algebra is a division ring (rounding the rank)

In a nonzero sum the minimum of `h ord_z(v_j) + j` over nonzero terms occurs at a unique index.
These minima add under multiplication. This proves that there are no zero divisors.

* `cycWt_diag`: vanishing and the weight `h ord_z + (row - column)` are constant on each cyclic
  diagonal of a member `X` of the cyclic algebra;
* `mulVec_ne_zero_of_cycS`: **a nonzero `X` has trivial kernel**: for a vector `x`, the entry of
  `X x` on the row where the minimal diagonal of `X` meets the minimal coordinate of `x` has a
  nonzero coefficient at the sum of the minimal orders;
* `isUnit_of_cycS`, `inv_mem_cycS`, and the division ring structure on `cycS ρ`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Fin.NatCast

variable {D : Type*} [DivisionRing D] (ρ : D →+* D) {m : ℕ}

omit [DivisionRing D] in
/-- Indices whose difference is a multiple of `h` coincide. -/
theorem fin_eq_of_sub_eq_mul {q q' : Fin (m + 1)} {k : ℤ} (h : (q' : ℤ) - q = (m + 1) * k) :
    q = q' := by
  have h1 : (q : ℤ) < m + 1 := by exact_mod_cast q.isLt
  have h2 : (q' : ℤ) < m + 1 := by exact_mod_cast q'.isLt
  have h3 : (0 : ℤ) ≤ q := by positivity
  have h4 : (0 : ℤ) ≤ q' := by positivity
  have hk : k = 0 := by
    rcases lt_trichotomy k 0 with hk | hk | hk
    · nlinarith
    · exact hk
    · nlinarith
  subst hk
  exact Fin.ext (by omega)

/-- Shifting `c` times along a cyclic diagonal. -/
theorem cycWt_shift_nat {X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)} (hX : X ∈ cycS ρ)
    (p q : Fin (m + 1)) (c : ℕ) :
    (X (p + (c : Fin (m + 1))) (q + (c : Fin (m + 1))) = 0 ↔ X p q = 0) ∧
      (X p q ≠ 0 → cycWt X (p + (c : Fin (m + 1))) (q + (c : Fin (m + 1))) = cycWt X p q) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h := cycWt_shift ρ hX (p + c) (q + c)
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc]
    exact ⟨h.1.trans ih.1, fun hpq => (h.2 fun h0 => hpq (ih.1.mp h0)).trans (ih.2 hpq)⟩

/-- **Vanishing and the weight are constant on cyclic diagonals.** -/
theorem cycWt_diag {X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)} (hX : X ∈ cycS ρ)
    {p q p' q' : Fin (m + 1)} (h : p' - q' = p - q) :
    (X p' q' = 0 ↔ X p q = 0) ∧ (X p q ≠ 0 → cycWt X p' q' = cycWt X p q) := by
  have hc := cycWt_shift_nat ρ hX p q (p' - p).val
  rw [Fin.cast_val_eq_self, add_sub_cancel] at hc
  have hq : q + (p' - p) = q' := by
    rw [sub_eq_iff_eq_add.mp h]
    abel
  rwa [hq] at hc

/-- **A nonzero member of the cyclic algebra has trivial kernel.** -/
theorem mulVec_ne_zero_of_cycS {X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)}
    (hX : X ∈ cycS ρ) (hX0 : X ≠ 0) {x : Fin (m + 1) → Laur D} (hx : x ≠ 0) : X *ᵥ x ≠ 0 := by
  classical
  have hSX : (Finset.univ.filter fun pq : Fin (m + 1) × Fin (m + 1) =>
      X pq.1 pq.2 ≠ 0).Nonempty := by
    by_contra h
    apply hX0
    refine Matrix.ext fun p q => ?_
    by_contra hpq
    exact h ⟨(p, q), by simpa using hpq⟩
  obtain ⟨⟨p₀, q₀⟩, h₀, hmin₀⟩ := Finset.exists_min_image _ (fun pq => cycWt X pq.1 pq.2) hSX
  have hSx : (Finset.univ.filter fun q => x q ≠ 0).Nonempty := by
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hx
    exact ⟨q, by simpa using hq⟩
  obtain ⟨q₁, h₁, hmin₁⟩ :=
    Finset.exists_min_image _ (fun q => (m + 1 : ℤ) * ordZ (x q) + q) hSx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ h₁ hmin₀ hmin₁
  have hdiag := cycWt_diag ρ hX (p := p₀) (q := q₀) (p' := p₀ + (q₁ - q₀)) (q' := q₁)
    (by abel)
  have hp1 : X (p₀ + (q₁ - q₀)) q₁ ≠ 0 := fun h => h₀ (hdiag.1.mp h)
  have hwp := hdiag.2 h₀
  intro hzero
  have hc := congrArg (fun v => coeffL (v (p₀ + (q₁ - q₀)))
    (ordZ (X (p₀ + (q₁ - q₀)) q₁) + ordZ (x q₁))) hzero
  simp only [Matrix.mulVec, dotProduct, coeffL_sum, Pi.zero_apply, coeffL_zero] at hc
  rw [Finset.sum_eq_single q₁ ?_ (fun h => absurd (Finset.mem_univ _) h),
    (ordZ_mul hp1 h₁).2] at hc
  · exact mul_ne_zero (coeffL_ordZ hp1) (coeffL_ordZ h₁) hc
  · intro q _ hq
    by_cases hXq : X (p₀ + (q₁ - q₀)) q = 0
    · rw [hXq, zero_mul, coeffL_zero]
    by_cases hxq : x q = 0
    · rw [hxq, mul_zero, coeffL_zero]
    refine coeffL_lt_ordZ ?_
    rw [(ordZ_mul hXq hxq).1]
    have hw := hmin₀ (p₀ + (q₁ - q₀), q) hXq
    have hv := hmin₁ q hxq
    have hne : (m + 1 : ℤ) * ordZ (x q₁) + q₁ ≠ (m + 1 : ℤ) * ordZ (x q) + q := fun he =>
      hq (fin_eq_of_sub_eq_mul (k := ordZ (x q) - ordZ (x q₁)) (by linear_combination he))
    have hv' := lt_of_le_of_ne hv hne
    unfold cycWt at hw hwp
    have hm : (0 : ℤ) < m + 1 := by positivity
    by_contra hle
    push Not at hle
    nlinarith

/-- **Nonzero members of the cyclic algebra are invertible.** -/
theorem isUnit_of_cycS {X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)} (hX : X ∈ cycS ρ)
    (hX0 : X ≠ 0) : IsUnit X :=
  (isUnit_iff_mulVec_eq_zero X).mpr fun v hv => by
    by_contra h
    exact mulVec_ne_zero_of_cycS ρ hX hX0 h hv

/-- **The cyclic algebra is closed under inverses.** -/
theorem inv_mem_cycS {U V : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)} (hU : U ∈ cycS ρ)
    (hVU : V * U = 1) (hUV : U * V = 1) : V ∈ cycS ρ := by
  have h : cycZ D m * U = U.map (cycMap ρ) * cycZ D m := hU
  show cycZ D m * V = V.map (cycMap ρ) * cycZ D m
  have h1 : V.map (cycMap ρ) * U.map (cycMap ρ) = 1 := by
    rw [← Matrix.map_mul, hVU, Matrix.map_one _ (map_zero _) (map_one _)]
  calc cycZ D m * V = V.map (cycMap ρ) * U.map (cycMap ρ) * cycZ D m * V := by
        rw [h1, one_mul]
    _ = V.map (cycMap ρ) * (cycZ D m * U * V) := by
        rw [mul_assoc _ _ (cycZ D m), ← h]
        simp only [mul_assoc]
    _ = _ := by rw [mul_assoc, hUV, mul_one]

/-- **The cyclic division algebra.** -/
noncomputable instance cycS.instDivisionRing : DivisionRing (cycS ρ (m := m)) :=
  DivisionRing.ofIsUnitOrEqZero fun X => by
    by_cases h : X = 0
    · exact Or.inr h
    · left
      have hX0 : (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)) ≠ 0 := fun h' =>
        h (Subtype.ext (by rw [h']; rfl))
      obtain ⟨u, hu⟩ := isUnit_of_cycS ρ X.2 hX0
      have hVU : (↑u⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)) *
          (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)) = 1 := by
        rw [← hu, Units.inv_mul]
      have hUV : (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)) *
          (↑u⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)) = 1 := by
        rw [← hu, Units.mul_inv]
      have hmem := inv_mem_cycS ρ X.2 hVU hUV
      exact ⟨⟨X, ⟨_, hmem⟩, Subtype.ext hUV, Subtype.ext hVU⟩, rfl⟩

end Counting
