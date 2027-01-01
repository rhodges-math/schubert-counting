module

public import SchubertCounting.Paper.CountingDigitsWinModel

/-!
# Right `𝒪`-closed sets between two multiples of `𝒪^s` are lattices

For a division ring `D`, a set `V` of columns over `D((π))` that is right `𝒪`-closed and lies
between `π^l𝒪^s` and `π^{-l}𝒪^s` is a lattice. This is a triangular basis argument, used for the
lifts of the reduced echelon bases: for each index `i`, among the vectors of `V` whose coordinates
before `i` vanish, choose one whose `i`-th coordinate has least order (`d_i`; it exists since
`π^l e_i ∈ V` and all orders are at least `-l`). Every vector of `V` is reduced to zero in `s` steps
by subtracting integral right multiples of the chosen vectors, so they generate `V`, and they form a
basis since `V` contains `π^l𝒪^s`.

* `exists_least_lead`: the vector with least order at `i` (the order `d_i`);
* `latOf_eq_of_lead`: columns with least orders at successive indices span `V`;
* `isLattice_of_isWin` (**bounded lattices**): the statement above.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- `π^j ≠ 0`. -/
theorem piPow_ne_zero' (j : ℤ) : (piPow j : Laur D) ≠ 0 := fun h => by
  have := piPow_mul (D := D) j (-j)
  rw [h, zero_mul, add_neg_cancel, piPow_zero] at this
  exact zero_ne_one this

/-- `π^l e_i ∈ π^l𝒪^s`. -/
theorem single_mem_piLat (i : Fin s) (j : ℤ) :
    (Pi.single i (piPow j) : Fin s → Laur D) ∈ piLat s j := by
  refine ⟨Pi.single i 1, fun c => ?_, ?_⟩
  · by_cases h : c = i
    · subst h; rw [Pi.single_eq_same]; exact isIntL_one
    · rw [Pi.single_eq_of_ne h]; exact isIntL_zero
  · funext c
    rw [mulVec_diagonal]
    by_cases h : c = i
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]

/-- **The least order at `i`**: if `V` is right `𝒪`-closed with `π^l𝒪^s ⊆ V ⊆ π^{-l}𝒪^s`, some
`g ∈ V` with vanishing coordinates before `i` has `g_i ≠ 0` of least order among all such vectors of
`V`. -/
theorem exists_least_lead {l : ℕ} {V : Set (Fin s → Laur D)} (hW : IsWin l V) (i : Fin s) :
    ∃ g ∈ V, (∀ j < i, g j = 0) ∧ g i ≠ 0 ∧
      ∀ x ∈ V, (∀ j < i, x j = 0) → x i ≠ 0 → ordZ (g i) ≤ ordZ (x i) := by
  let P : ℤ → Prop := fun z => ∃ x ∈ V, (∀ j < i, x j = 0) ∧ x i ≠ 0 ∧ ordZ (x i) = z
  have hbdd : ∃ b, ∀ z, P z → b ≤ z := by
    refine ⟨-(l : ℤ), ?_⟩
    rintro z ⟨x, hx, -, hxi, rfl⟩
    by_contra hlt
    exact coeffL_ordZ hxi (mem_piLat.1 (hW.2 hx) i _ (not_le.1 hlt))
  have hinh : ∃ z, P z := by
    refine ⟨_, Pi.single i (piPow l), hW.1 (single_mem_piLat i l), fun j hj => ?_, ?_, rfl⟩
    · exact Pi.single_eq_of_ne (ne_of_lt hj) _
    · rw [Pi.single_eq_same]; exact piPow_ne_zero' _
  obtain ⟨z, ⟨g, hg, hg0, hgi, rfl⟩, hmin⟩ := Int.exists_least_of_bdd hbdd hinh
  exact ⟨g, hg, hg0, hgi, fun x hx hx0 hxi => hmin _ ⟨x, hx, hx0, hxi, rfl⟩⟩

/-- A right `𝒪`-closed set is closed under differences of right multiples. -/
theorem IsRClosed.sub_rMul {V : Set (Fin s → Laur D)} (hV : IsRClosed V) {x g : Fin s → Laur D}
    (hx : x ∈ V) (hg : g ∈ V) {c : Laur D} (hc : IsIntL c) : x - rMul g c ∈ V := by
  have h := hV.2.1 x hx _ (hV.2.2 g hg (-c) (isIntL_neg hc))
  convert h using 1
  funext j
  simp only [Pi.sub_apply, Pi.add_apply, rMul, sub_eq_add_neg]
  exact congrArg _ (mul_neg (g j) c).symm

/-- **The triangular basis**: if `V` is right `𝒪`-closed and each column `y_j ∈ V`
vanishes before `j` and has `y_j j ≠ 0` of least order among such vectors of `V`, the columns
span `V`. Successive elimination by integral right multiples of the columns. -/
theorem latOf_eq_of_lead {V : Set (Fin s → Laur D)} (hV : IsRClosed V)
    (y : Fin s → Fin s → Laur D) (hyV : ∀ j, y j ∈ V) (hy0 : ∀ j m, m < j → y j m = 0)
    (hyj : ∀ j, y j j ≠ 0)
    (hmin : ∀ j, ∀ x ∈ V, (∀ m < j, x m = 0) → x j ≠ 0 → ordZ (y j j) ≤ ordZ (x j)) :
    latOf (Matrix.of fun m j => y j m) = V := by
  set G : Matrix (Fin s) (Fin s) (Laur D) := Matrix.of fun m j => y j m
  have hcol : ∀ (c : Fin s) (o : Laur D), G *ᵥ Pi.single c o = rMul (y c) o := fun c o => by
    funext r; rw [mulVec_single_apply]; rfl
  -- reduction: vectors of `V` vanishing before `s - n` lie in `latOf G`
  have hred : ∀ n, n ≤ s → ∀ x ∈ V, (∀ j : Fin s, j.val < s - n → x j = 0) → x ∈ latOf G := by
    intro n
    induction n with
    | zero =>
      intro _ x _ hx
      refine ⟨0, fun _ => isIntL_zero, ?_⟩
      funext j; rw [mulVec_zero]; exact hx j (by have := j.2; omega)
    | succ n ih =>
      intro hn x hx hx0
      set i : Fin s := ⟨s - (n + 1), by omega⟩
      have hle : x i ≠ 0 → ordZ (y i i) ≤ ordZ (x i) :=
        hmin i x hx fun j hj => hx0 j (Fin.lt_def.1 hj)
      have hc := (isIntL_mul_inv_of_le (hyj i) hle).2
      set c := (y i i)⁻¹ * x i
      have hy := hV.sub_rMul hx (hyV i) hc
      obtain ⟨v, hv, hyv⟩ := ih (by omega) _ hy fun j hj => by
        rcases lt_or_eq_of_le (show j.val ≤ s - (n + 1) by omega) with hj' | hj'
        · have hji : j < i := by rw [Fin.lt_def]; exact hj'
          rw [Pi.sub_apply, hx0 j hj', rMul, hy0 i j hji, zero_mul, sub_zero]
        · have hji : j = i := Fin.ext hj'
          subst hji
          rw [Pi.sub_apply, rMul, ← mul_assoc, mul_inv_cancel₀ (hyj _), one_mul, sub_self]
      refine ⟨v + Pi.single i c, fun j => isIntL_add (hv j) ?_, ?_⟩
      · by_cases h : j = i
        · subst h; rw [Pi.single_eq_same]; exact hc
        · rw [Pi.single_eq_of_ne h]; exact isIntL_zero
      · rw [mulVec_add, ← hyv, hcol, sub_add_cancel]
  refine subset_antisymm ?_ fun x hx => hred s le_rfl x hx fun j hj => absurd hj (by omega)
  rw [latOf_eq_rSpan]
  refine rSpan_min hV ?_
  rintro _ ⟨c, rfl⟩
  exact hyV c

/-- **Bounded lattices**: a right `𝒪`-closed set `V` of columns with `π^l𝒪^s ⊆ V ⊆ π^{-l}𝒪^s` is a
lattice. -/
theorem isLattice_of_isWin {l : ℕ} {V : Set (Fin s → Laur D)} (hV : IsRClosed V)
    (hW : IsWin l V) : IsLattice V := by
  choose g hgV hg0 hgi hmin using exists_least_lead hW
  set G : Matrix (Fin s) (Fin s) (Laur D) := Matrix.of fun m j => g j m
  have hGV : latOf G = V := latOf_eq_of_lead hV g hgV hg0 hgi hmin
  refine ⟨G, ?_, hGV⟩
  -- `G` has a right inverse since `π^l e_c ∈ latOf G`
  choose v hv hGv using fun c : Fin s => hGV.symm ▸ hW.1 (single_mem_piLat c l)
  let Wm : Matrix (Fin s) (Fin s) (Laur D) := Matrix.of fun r c => v c r * piPow (-(l : ℤ))
  have h1 : G * Wm = 1 := by
    ext r c
    have e := congrFun (hGv c) r
    simp only [Matrix.mulVec, dotProduct] at e
    simp only [Matrix.mul_apply, Wm, Matrix.of_apply, ← mul_assoc, ← Finset.sum_mul]
    rw [← e]
    by_cases h : r = c
    · subst h; rw [Pi.single_eq_same, piPow_mul, add_neg_cancel, piPow_zero, one_apply_eq]
    · rw [Pi.single_eq_of_ne h, zero_mul, one_apply_ne h]
  exact ⟨⟨G, Wm, h1, mul_eq_one_comm_of_divisionRing h1⟩, rfl⟩

end Counting
