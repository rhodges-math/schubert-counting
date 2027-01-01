module

public import SchubertCounting.Paper.CountingDigitsLatticeSum
public import SchubertCounting.Paper.CountingOptimizer

/-!
# Strictly normalized bases and the echelon lifts

For a division ring `D`, a lattice `W ⊆ D((π))^s` has a lower triangular basis `L° D_0` with `L°`
lower unitriangular and `D_0 = diag(π^{d_i})`; it is **strictly normalized** if `L°_{ij}` has only
terms of order less than `d_i - d_j` for `i > j` (`IsStrictBasis`).

* `exists_strictBasis_of_isWin`: if `π^l𝒪^s ⊆ W ⊆ π^{-l}𝒪^s`, the strictly normalized basis
  exists; `-l ≤ d_i ≤ l`, and every lifted column has coordinates in the degrees `-l, …, l`, so
  each strictly lower entry of `L°` has at most `2l` possible degrees. This is the lift of the
  reduced echelon basis in the window: the column with pivot `(i, d_i)` has only the term
  `π^{d_i}` in coordinate `i` and degrees `< d_k` in every later coordinate `k`, and further
  coefficients are zero; the pivots are the least orders `d_i` (`exists_norm_lead`),
  and the elimination of the terms at or above each cutoff is `exists_reduce`;
* `IsStrictBasis.coeff_lt`: a vector of `W` vanishing before `i` has coordinate `i` in
  `π^{d_i}𝒪`, so the lattice determines each `d_i` (`IsStrictBasis.dd_eq`);
* `IsStrictBasis.unique`: the strictly normalized basis is unique;
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- The part of a series in the degrees `lo ≤ t < hi`, a Laurent polynomial. -/
noncomputable def laurPart (lo hi : ℤ) (x : Laur D) : Laur D :=
  ∑ t ∈ Finset.Ico lo hi, MNSeries.C (coeffL x t) * piPow t

/-- The coefficients of `laurPart`. -/
theorem coeffL_laurPart (lo hi : ℤ) (x : Laur D) (a : ℤ) :
    coeffL (laurPart lo hi x) a = if lo ≤ a ∧ a < hi then coeffL x a else 0 := by
  simp only [laurPart, coeffL_sum, coeffL_C_mul, coeffL_piPow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_Ico]

/-- The order of `π^j` is `j`. -/
theorem ordZ_piPow (j : ℤ) : ordZ (piPow j : Laur D) = j :=
  ordZ_eq (fun t ht => by rw [coeffL_piPow, ite_eq_right (ne_of_lt ht)])
    (by rw [coeffL_piPow, ite_eq_left rfl]; exact one_ne_zero)

/-- `π^j (π^{-j} x) = x`. -/
theorem piPow_mul_piPow_neg (j : ℤ) (x : Laur D) : piPow j * (piPow (-j) * x) = x := by
  rw [← mul_assoc, piPow_mul, add_neg_cancel, piPow_zero, one_mul]

/-- **The normalized least order at `i`**: a vector of `V` vanishing before `i` whose
coordinate `i` is `π^{d}`, where every vector of `V` vanishing before `i` has coordinate `i` in
`π^{d}𝒪`; and `-l ≤ d ≤ l`. -/
theorem exists_norm_lead {l : ℕ} {V : Set (Fin s → Laur D)} (hV : IsRClosed V)
    (hW : IsWin l V) (i : Fin s) :
    ∃ h ∈ V, (∀ j < i, h j = 0) ∧ ∃ d : ℤ, h i = piPow d ∧ -(l : ℤ) ≤ d ∧ d ≤ l ∧
      ∀ x ∈ V, (∀ j < i, x j = 0) → ∀ t < d, coeffL (x i) t = 0 := by
  obtain ⟨g, hg, hg0, hgi, hmin⟩ := exists_least_lead hW i
  set d := ordZ (g i)
  have hu := (isIntL_mul_inv_of_le hgi (x := piPow d)
    (fun _ => by rw [ordZ_piPow])).2
  refine ⟨rMul g ((g i)⁻¹ * piPow d), hV.2.2 g hg _ hu, fun j hj => ?_, d, ?_, ?_, ?_, ?_⟩
  · rw [rMul, hg0 j hj, zero_mul]
  · rw [rMul, ← mul_assoc, mul_inv_cancel₀ hgi, one_mul]
  · by_contra hlt
    exact coeffL_ordZ hgi (mem_piLat.1 (hW.2 hg) i _ (not_le.1 hlt))
  · have := hmin _ (hW.1 (single_mem_piLat i l)) (fun j hj => Pi.single_eq_of_ne (ne_of_lt hj) _)
      (by rw [Pi.single_eq_same]; exact piPow_ne_zero' _)
    rwa [Pi.single_eq_same, ordZ_piPow] at this
  · intro x hx hx0 t ht
    by_cases hxi : x i = 0
    · rw [hxi]; rfl
    · exact coeffL_lt_ordZ (lt_of_lt_of_le ht (hmin x hx hx0 hxi))

/-- **Elimination at and above the cutoffs**: given columns `y_k ∈ V`
vanishing before `k` with `y_k k = π^{d_k}`, every `x ∈ V` can be changed by integral right
multiples of the columns `y_k`, `k ≥ s - n`, so that its coordinates `k ≥ s - n` have no terms in
the degrees `d_k ≤ t < hi`, without changing its coordinates before `s - n`. -/
theorem exists_reduce {V : Set (Fin s → Laur D)} (hV : IsRClosed V) (y : Fin s → Fin s → Laur D)
    (dd : Fin s → ℤ) (hi : ℤ) (hyV : ∀ k, y k ∈ V) (hy0 : ∀ k m, m < k → y k m = 0)
    (hyk : ∀ k, y k k = piPow (dd k)) :
    ∀ n, n ≤ s → ∀ x ∈ V, ∃ x' ∈ V, (∀ m : Fin s, m.val < s - n → x' m = x m) ∧
      ∀ m : Fin s, s - n ≤ m.val → ∀ t, dd m ≤ t → t < hi → coeffL (x' m) t = 0 := by
  intro n
  induction n with
  | zero => exact fun _ x hx => ⟨x, hx, fun _ _ => rfl, fun m hm => absurd m.2 (by omega)⟩
  | succ n ih =>
    intro hn x hx
    set k : Fin s := ⟨s - (n + 1), by omega⟩
    set c : Laur D := piPow (-dd k) * laurPart (dd k) hi (x k)
    have hc : IsIntL c := fun t ht => by
      rw [coeffL_piPow_mul, coeffL_laurPart, ite_eq_right (by omega)]
    obtain ⟨x', hx', h1, h2⟩ := ih (by omega) _ (hV.sub_rMul hx (hyV k) hc)
    refine ⟨x', hx', fun m hm => ?_, fun m hm t ht1 ht2 => ?_⟩
    · rw [h1 m (by omega), Pi.sub_apply, rMul, hy0 k m (Fin.lt_def.2 hm), zero_mul, sub_zero]
    · rcases lt_or_eq_of_le hm with hm' | hm'
      · exact h2 m (by omega) t ht1 ht2
      · have hmk : m = k := Fin.ext hm'.symm
        subst hmk
        rw [h1 _ (by simp [k]; omega), Pi.sub_apply, rMul, hyk, piPow_mul_piPow_neg,
          coeffL_sub, coeffL_laurPart, ite_eq_left ⟨ht1, ht2⟩, sub_self]

/-- **The echelon lifts**: a right `𝒪`-closed `V` with `π^l𝒪^s ⊆ V ⊆ π^{-l}𝒪^s` has a
strictly normalized basis `L° D_0`, with `-l ≤ d_i ≤ l`, and every strictly lower entry
`L°_{ij}` has only terms of degree `t` with `-l ≤ t + d_j` (so at most `2l` possible degrees). -/
theorem exists_strictBasis_of_isWin {l : ℕ} {V : Set (Fin s → Laur D)} (hV : IsRClosed V)
    (hW : IsWin l V) :
    ∃ Lc dd, IsStrictBasis V Lc dd ∧ (∀ i, -(l : ℤ) ≤ dd i ∧ dd i ≤ l) ∧
      ∀ i j, j < i → ∀ t, coeffL (Lc i j) t ≠ 0 → -(l : ℤ) ≤ t + dd j := by
  choose h hhV h0 dd hhd hlo hhi hmin using exists_norm_lead hV hW
  choose x' hx'V hx'1 hx'2 using fun j : Fin s =>
    exists_reduce hV h dd ((l : ℤ) + 1) hhV h0 hhd (s - (j.val + 1)) (by omega) (h j) (hhV j)
  -- the lifts: keep only the degrees `-l, …, l`
  set y : Fin s → Fin s → Laur D := fun j m => laurPart (-(l : ℤ)) ((l : ℤ) + 1) (x' j m)
  have hyV : ∀ j, y j ∈ V := fun j => by
    have hz : (fun m => x' j m - y j m) ∈ V := hW.1 <| mem_piLat.2 fun m t ht => by
      rw [coeffL_sub, coeffL_laurPart]
      split_ifs with h'
      · exact sub_self _
      · rw [sub_zero]; exact mem_piLat.1 (hW.2 (hx'V j)) m t (by omega)
    have := hV.sub_rMul (hx'V j) hz isIntL_one
    convert this using 1
    funext m; simp only [rMul, mul_one, Pi.sub_apply, sub_sub_cancel]
  have hlow : ∀ j m, m.val < j.val + 1 → x' j m = h j m := fun j m hm =>
    hx'1 j m (by omega)
  have hy0 : ∀ j m, m < j → y j m = 0 := fun j m hm => by
    refine laur_ext fun a => ?_
    rw [coeffL_laurPart, hlow j m (by rw [Fin.lt_def] at hm; omega), h0 j m hm]
    simp [coeffL_zero]
  have hyj : ∀ j, y j j = piPow (dd j) := fun j => by
    refine laur_ext fun a => ?_
    rw [coeffL_laurPart, hlow j j (by omega), hhd, coeffL_piPow]
    have := hlo j
    have := hhi j
    split_ifs <;> first | rfl | (exfalso; omega)
  have hyi : ∀ j i, j < i → ∀ t, coeffL (y j i) t ≠ 0 → -(l : ℤ) ≤ t ∧ t < dd i := by
    intro j i hji t ht
    rw [coeffL_laurPart] at ht
    split_ifs at ht with h1
    · refine ⟨h1.1, not_le.1 fun h2 => ht (hx'2 j i ?_ t h2 h1.2)⟩
      rw [Fin.lt_def] at hji; omega
    · exact absurd rfl ht
  set Lc : Matrix (Fin s) (Fin s) (Laur D) := fun i j => y j i * piPow (-dd j)
  have hLD : Lc * diagonal (fun i => piPow (dd i)) = Matrix.of fun m j => y j m := by
    refine Matrix.ext fun m j => ?_
    rw [mul_diagonal, Matrix.of_apply]
    change y j m * piPow (-dd j) * piPow (dd j) = y j m
    rw [mul_assoc, piPow_mul, neg_add_cancel, piPow_zero, mul_one]
  refine ⟨Lc, dd, ⟨?_, ?_, ?_, ?_⟩, fun i => ⟨hlo i, hhi i⟩, ?_⟩
  · rw [hLD]
    refine latOf_eq_of_lead hV y hyV hy0 (fun j => by rw [hyj]; exact piPow_ne_zero' _) ?_
    intro j x hx hx0 hxj
    rw [hyj, ordZ_piPow]
    by_contra hlt
    exact coeffL_ordZ hxj (hmin j x hx hx0 _ (not_le.1 hlt))
  · intro i j hij
    simp only [Lc, hy0 j i hij, zero_mul]
  · intro i
    simp only [Lc, hyj, piPow_mul, add_neg_cancel, piPow_zero]
  · intro i j hji t ht
    simp only [Lc]
    rw [coeffL_mul_piPow]
    by_contra hne
    have := (hyi j i hji _ hne).2
    omega
  · intro i j hji t ht
    simp only [Lc] at ht
    rw [coeffL_mul_piPow] at ht
    have := (hyi j i hji _ ht).1
    omega

end Counting
